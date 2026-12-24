// UVFS v2: extent-based container with optional authenticated encryption.
// No raw Rust struct layouts are persisted. All integers are little endian.

use crate::header::{Header, HEADER_SIZE};
use crate::encryption::{Crypto, EncryptionAlgorithm, RecordContext, WriteId, random_bytes, RECORD_SIZE};
use zeroize::Zeroizing;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{File, OpenOptions};
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::{Arc, RwLock};
use std::time::{SystemTime, UNIX_EPOCH};
use crate::worker;

pub const BLOCK_SIZE: usize = 4096;
/// Physical size of an authenticated slot; BLOCK_SIZE remains the logical size.
pub const ENCRYPTED_BLOCK_SIZE: usize = RECORD_SIZE;
/// Superblock A starts after the header for both modes.
pub const SUPERBLOCK_A_OFFSET: u64 = HEADER_SIZE as u64;
/// Legacy encrypted-layout constant. Use superblock_b_offset_for for arbitrary modes.
pub const SUPERBLOCK_B_OFFSET: u64 = SUPERBLOCK_A_OFFSET + ENCRYPTED_BLOCK_SIZE as u64;
/// Legacy encrypted-layout constant. Use data_offset_for for arbitrary modes.
pub const DATA_OFFSET: u64 = SUPERBLOCK_B_OFFSET + ENCRYPTED_BLOCK_SIZE as u64;
const B: u64 = BLOCK_SIZE as u64;
const NONE: u64 = u64::MAX;
const PAGE_PAYLOAD: usize = BLOCK_SIZE - 24; // 16-byte header, 8-byte checksum
const BITMAP_MAGIC: [u8; 4] = *b"MAP2";
const INDEX_MAGIC: [u8; 4] = *b"IDX2";
const SUPER_MAGIC: [u8; 4] = *b"SUP2";

fn invalid(s: &str) -> io::Error { io::Error::new(ErrorKind::InvalidData, s) }
fn input(s: &str) -> io::Error { io::Error::new(ErrorKind::InvalidInput, s) }
fn other(s: &str) -> io::Error { io::Error::new(ErrorKind::Other, s) }
fn missing() -> io::Error { io::Error::new(ErrorKind::NotFound, "Entry not found") }
fn exists() -> io::Error { io::Error::new(ErrorKind::AlreadyExists, "Entry already exists") }
fn to_usize(n: u64) -> io::Result<usize> {
    usize::try_from(n).map_err(|_| invalid("Value exceeds addressable memory"))
}
fn div_up(n: u64, d: u64) -> u64 { n / d + if n % d != 0 { 1 } else { 0 } }
fn now() -> u64 { SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_secs() }
pub const fn superblock_b_offset_for(algorithm: EncryptionAlgorithm) -> u64 {
    SUPERBLOCK_A_OFFSET + algorithm.record_size() as u64
}
pub const fn data_offset_for(algorithm: EncryptionAlgorithm) -> u64 {
    superblock_b_offset_for(algorithm) + algorithm.record_size() as u64
}
pub fn block_offset_for(block: u64, algorithm: EncryptionAlgorithm) -> io::Result<u64> {
    block.checked_mul(algorithm.record_size() as u64)
        .and_then(|n| n.checked_add(data_offset_for(algorithm)))
        .ok_or_else(|| input("Container offset overflow"))
}
/// Legacy helper for AES-256-GCM containers only.
pub fn block_offset(block: u64) -> io::Result<u64> {
    block_offset_for(block, EncryptionAlgorithm::Aes256Gcm)
}
fn u64_at(b: &[u8], n: usize) -> u64 { u64::from_le_bytes(b[n..n + 8].try_into().unwrap()) }
fn put_u64(b: &mut [u8], n: usize, value: u64) { b[n..n + 8].copy_from_slice(&value.to_le_bytes()); }
// FNV-1a: accidental metadata corruption detector, NOT authentication.
fn checksum(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325u64, |h, &v| (h ^ u64::from(v)).wrapping_mul(0x100000001b3))
}
fn seal(page: &mut [u8; BLOCK_SIZE]) {
    let hash = checksum(&page[..BLOCK_SIZE - 8]);
    put_u64(page, BLOCK_SIZE - 8, hash);
}
fn verify(page: &[u8; BLOCK_SIZE]) -> bool {
    u64_at(page, BLOCK_SIZE - 8) == checksum(&page[..BLOCK_SIZE - 8])
}

// Random access I/O without a shared seek cursor. On Windows, guard the
// seek_read/seek_write operations to avoid any cross-thread cursor races.
struct Disk {
    file: File,
    crypto: Crypto,
    #[cfg(windows)]
    cursor_lock: std::sync::Mutex<()>,
}
impl Disk {
    fn new(file: File, crypto: Crypto) -> Self {
        Self { file, crypto, #[cfg(windows)] cursor_lock: std::sync::Mutex::new(()) }
    }
    fn read_exact_at(&self, mut offset: u64, mut bytes: &mut [u8]) -> io::Result<()> {
        #[cfg(unix)] use std::os::unix::fs::FileExt;
        #[cfg(windows)] use std::os::windows::fs::FileExt;
        #[cfg(windows)] let _guard = self.cursor_lock.lock().map_err(|_| other("I/O lock poisoned"))?;
        while !bytes.is_empty() {
            #[cfg(unix)] let result = self.file.read_at(bytes, offset);
            #[cfg(windows)] let result = self.file.seek_read(bytes, offset);
            match result {
                Ok(0) => return Err(io::Error::new(ErrorKind::UnexpectedEof, "Truncated container")),
                Ok(n) => {
                    offset = offset.checked_add(n as u64).ok_or_else(|| input("Offset overflow"))?;
                    bytes = &mut bytes[n..];
                }
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }
    fn write_all_at(&self, mut offset: u64, mut bytes: &[u8]) -> io::Result<()> {
        #[cfg(unix)] use std::os::unix::fs::FileExt;
        #[cfg(windows)] use std::os::windows::fs::FileExt;
        #[cfg(windows)] let _guard = self.cursor_lock.lock().map_err(|_| other("I/O lock poisoned"))?;
        while !bytes.is_empty() {
            #[cfg(unix)] let result = self.file.write_at(bytes, offset);
            #[cfg(windows)] let result = self.file.seek_write(bytes, offset);
            match result {
                Ok(0) => return Err(io::Error::new(ErrorKind::WriteZero, "Failed to write container")),
                Ok(n) => {
                    offset = offset.checked_add(n as u64).ok_or_else(|| input("Offset overflow"))?;
                    bytes = &bytes[n..];
                }
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }
    fn algorithm(&self) -> EncryptionAlgorithm { self.crypto.algorithm() }
    fn record_size(&self) -> usize { self.algorithm().record_size() }
    fn block_offset(&self, id: u64) -> io::Result<u64> {
        block_offset_for(id, self.algorithm())
    }
    fn slot_b(&self) -> u64 { superblock_b_offset_for(self.algorithm()) }
    fn data_offset(&self) -> u64 { data_offset_for(self.algorithm()) }
    // Raw positional I/O is private. The selected mode determines how each
    // logical block is serialized; encrypted records never use a plaintext fallback.
    fn read_record(&self, offset: u64, context: RecordContext) -> io::Result<[u8; BLOCK_SIZE]> {
        if !self.algorithm().is_encrypted() {
            let mut plain = [0; BLOCK_SIZE];
            self.read_exact_at(offset, &mut plain)?;
            return Ok(plain);
        }
        let mut record = zero_buffer(self.record_size())?;
        self.read_exact_at(offset, &mut record)?;
        self.crypto.decrypt(offset, context, &record)
    }
    fn write_record(&self, offset: u64, context: RecordContext, bytes: &[u8; BLOCK_SIZE]) -> io::Result<()> {
        if !self.algorithm().is_encrypted() {
            return self.write_all_at(offset, bytes);
        }
        let record = self.crypto.encrypt(offset, context, bytes)?;
        self.write_all_at(offset, &record)
    }
    fn read_block(&self, id: u64, context: RecordContext) -> io::Result<[u8; BLOCK_SIZE]> {
        self.read_record(self.block_offset(id)?, context)
    }
    fn write_block(&self, id: u64, context: RecordContext, bytes: &[u8; BLOCK_SIZE]) -> io::Result<()> {
        self.write_record(self.block_offset(id)?, context, bytes)
    }
    fn write_extent(&self, file: u64, e: &Extent, bytes: &[u8]) -> io::Result<()> {
        if bytes.len() as u64 != e.block_count.checked_mul(B).ok_or_else(|| input("Extent length overflow"))? {
            return Err(input("Invalid extent write length"));
        }
        if !self.algorithm().is_encrypted() {
            return self.write_all_at(self.block_offset(e.physical_start)?, bytes);
        }
        const BATCH_BLOCKS: usize = 256;
        let mut first = 0u64;
        for batch in bytes.chunks(BATCH_BLOCKS * BLOCK_SIZE) {
            let mut records = Vec::new();
            records.try_reserve_exact((batch.len() / BLOCK_SIZE) * self.record_size())
                .map_err(|_| other("Cannot allocate encrypted transfer buffer"))?;
            for (i, chunk) in batch.chunks_exact(BLOCK_SIZE).enumerate() {
                let i = first + i as u64;
                let offset = self.block_offset(e.physical_start + i)?;
                let record = self.crypto.encrypt(offset,
                                                 data_context(file, e, e.logical_start + i), chunk.try_into().unwrap())?;
                records.extend_from_slice(&record);
            }
            self.write_all_at(self.block_offset(e.physical_start + first)?, &records)?;
            first += (batch.len() / BLOCK_SIZE) as u64;
        }
        Ok(())
    }
    fn sync(&self) -> io::Result<()> { self.file.sync_all() }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuperBlock {
    pub block_size: u32,
    pub total_blocks: u64,
    pub free_blocks: u64,
    pub allocation_root: u64,
    pub file_index_root: u64,
    pub next_file_id: u64,
    pub generation: u64,
    /// Random authenticated identity in AES-GCM mode; zero in plaintext mode.
    pub snapshot_id: [u8; 32],
}
impl SuperBlock {
    fn empty() -> Self {
        Self { block_size: BLOCK_SIZE as u32, total_blocks: 0, free_blocks: 0,
            allocation_root: NONE, file_index_root: NONE, next_file_id: 1, generation: 0, snapshot_id: [0; 32] }
    }
    pub fn to_bytes(&self) -> [u8; BLOCK_SIZE] {
        let mut b = [0; BLOCK_SIZE];
        b[..4].copy_from_slice(&SUPER_MAGIC);
        b[4..8].copy_from_slice(&self.block_size.to_le_bytes());
        for (n, v) in [self.total_blocks, self.free_blocks, self.allocation_root,
            self.file_index_root, self.next_file_id, self.generation].into_iter().enumerate() {
            put_u64(&mut b, 8 + n * 8, v);
        }
        b[56..88].copy_from_slice(&self.snapshot_id);
        seal(&mut b);
        b
    }
    pub fn from_bytes(b: &[u8; BLOCK_SIZE]) -> io::Result<Self> {
        if b[..4] != SUPER_MAGIC || !verify(b) { return Err(invalid("Invalid superblock")); }
        let sb = Self { block_size: u32::from_le_bytes(b[4..8].try_into().unwrap()),
            total_blocks: u64_at(b, 8), free_blocks: u64_at(b, 16),
            allocation_root: u64_at(b, 24), file_index_root: u64_at(b, 32),
            next_file_id: u64_at(b, 40), generation: u64_at(b, 48),
            snapshot_id: b[56..88].try_into().unwrap() };
        if sb.block_size != BLOCK_SIZE as u32 || sb.generation == 0 ||
            sb.free_blocks > sb.total_blocks || sb.next_file_id == 0 ||
            sb.allocation_root >= sb.total_blocks || sb.file_index_root >= sb.total_blocks {
            return Err(invalid("Invalid superblock fields"));
        }
        Ok(sb)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FileKind { File = 1, Directory = 2 }
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Extent {
    pub logical_start: u64,
    pub physical_start: u64,
    pub block_count: u64,
    /// Random ID in AES-GCM mode (zero in plaintext mode), retained on splits.
    pub write_id: [u8; 32],
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileMetadata {
    pub id: u64,
    pub parent_id: u64,
    pub name: String,
    pub kind: FileKind,
    pub size: u64,
    pub created_at: u64,
    pub modified_at: u64,
    pub extents: Vec<Extent>,
}
pub struct DataBlock { pub data: [u8; BLOCK_SIZE] }

// One bit per block, low bit first. 1 = allocated, 0 = available in snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bitmap {
    total: u64,
    bytes: Vec<u8>,
}
impl Bitmap {
    pub fn new(total: u64) -> io::Result<Self> {
        let len = to_usize(div_up(total, 8))?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len).map_err(|_| other("Cannot allocate bitmap"))?;
        bytes.resize(len, 0);
        Ok(Self { total, bytes })
    }
    pub fn total_blocks(&self) -> u64 { self.total }
    pub fn as_bytes(&self) -> &[u8] { &self.bytes }
    pub fn is_used(&self, block: u64) -> Option<bool> {
        if block >= self.total { None } else {
            Some(self.bytes[(block / 8) as usize] & (1 << (block % 8)) != 0)
        }
    }
    pub fn set(&mut self, block: u64, used: bool) -> io::Result<()> {
        if block >= self.total { return Err(input("Block outside bitmap")); }
        let bit = 1u8 << (block % 8);
        let byte = &mut self.bytes[(block / 8) as usize];
        if used { *byte |= bit; } else { *byte &= !bit; }
        Ok(())
    }
    pub fn free_blocks(&self) -> u64 {
        self.total - self.bytes.iter().map(|b| u64::from(b.count_ones())).sum::<u64>()
    }
    fn from_bytes(total: u64, bytes: Vec<u8>) -> io::Result<Self> {
        if bytes.len() != to_usize(div_up(total, 8))? { return Err(invalid("Incorrect bitmap length")); }
        if total % 8 != 0 && bytes.last().copied().unwrap_or(0) >> (total % 8) != 0 {
            return Err(invalid("Nonzero bitmap padding"));
        }
        Ok(Self { total, bytes })
    }
    fn claim(&mut self, start: u64, count: u64) -> io::Result<()> {
        let end = start.checked_add(count).ok_or_else(|| invalid("Extent overflow"))?;
        if count == 0 || end > self.total { return Err(invalid("Extent outside bitmap")); }
        let first = start / 8;
        let last = (end - 1) / 8;
        for i in first..=last {
            let lo = if i == first { start % 8 } else { 0 };
            let hi = if i == last { (end - 1) % 8 + 1 } else { 8 };
            let mask = (((1u16 << hi) - 1) ^ ((1u16 << lo) - 1)) as u8;
            let byte = &mut self.bytes[i as usize];
            if *byte & mask != 0 { return Err(invalid("Overlapping block allocations")); }
            *byte |= mask;
        }
        Ok(())
    }
}

// A transaction's allocator excludes both committed generations. It finds
// contiguous free spans; best fit first, then largest fragments, then growth.
struct Allocator {
    algorithm: EncryptionAlgorithm,
    total: u64,
    free: Vec<(u64, u64)>, // (physical start, block count)
}
impl Allocator {
    fn new(current: &Bitmap, previous: Option<&Bitmap>, algorithm: EncryptionAlgorithm) -> Self {
        let total = current.total.max(previous.map_or(0, |p| p.total));
        let mut free = Vec::new();
        let mut start = None;
        let mut i = 0;
        while i < total {
            let byte_index = (i / 8) as usize;
            let mask = current.bytes.get(byte_index).copied().unwrap_or(0)
                | previous.and_then(|p| p.bytes.get(byte_index)).copied().unwrap_or(0);
            let uniform = i % 8 == 0 && (mask == 0 || mask == 255);
            let used = mask & (1 << (i % 8)) != 0;
            if used {
                if let Some(s) = start.take() { free.push((s, i - s)); }
            } else if start.is_none() { start = Some(i); }
            i += if uniform { (total - i).min(8) } else { 1 };
        }
        if let Some(s) = start { free.push((s, total - s)); }
        Self { algorithm, total, free }
    }
    fn allocate(&mut self, mut count: u64, mut logical: u64) -> io::Result<Vec<Extent>> {
        let mut result = Vec::new();
        if count == 0 { return Ok(result); }
        let write_id = if self.algorithm.is_encrypted() { random_bytes()? } else { [0; 32] };
        while count != 0 {
            let best = self.free.iter().enumerate().filter(|(_, s)| s.1 >= count)
                .min_by_key(|(_, s)| s.1).map(|(i, _)| i)
                .or_else(|| self.free.iter().enumerate().max_by_key(|(_, s)| s.1).map(|(i, _)| i));
            let (physical, take) = if let Some(i) = best {
                let (start, available) = self.free[i];
                let take = count.min(available);
                if take == available { self.free.swap_remove(i); }
                else { self.free[i] = (start + take, available - take); }
                (start, take)
            } else {
                let start = self.total;
                self.total = self.total.checked_add(count).ok_or_else(|| input("Block count overflow"))?;
                block_offset_for(self.total, self.algorithm)?; // Check representability of the whole arena.
                (start, count)
            };
            result.push(Extent { logical_start: logical, physical_start: physical, block_count: take, write_id });
            count -= take;
            logical = logical.checked_add(take).ok_or_else(|| input("Logical block overflow"))?;
        }
        Ok(result)
    }
    fn pages(&mut self, count: u64) -> io::Result<Vec<u64>> {
        let mut pages = Vec::new();
        for e in self.allocate(count, 0)? {
            pages.extend(e.physical_start..e.physical_start + e.block_count);
        }
        Ok(pages)
    }
}

type Files = BTreeMap<u64, FileMetadata>;
fn valid_name(s: &str) -> bool {
    !s.is_empty() && s.len() <= 255 && s != "." && s != ".." &&
        !s.contains('/') && !s.contains('\\') && !s.contains('\0')
}
fn encode_files(files: &Files) -> Vec<u8> {
    let mut b = Vec::new();
    b.extend_from_slice(&(files.len() as u64).to_le_bytes());
    for f in files.values() {
        b.extend_from_slice(&f.id.to_le_bytes());
        b.extend_from_slice(&f.parent_id.to_le_bytes());
        b.push(f.kind as u8);
        b.push(f.name.len() as u8);
        b.extend_from_slice(f.name.as_bytes());
        for v in [f.size, f.created_at, f.modified_at, f.extents.len() as u64] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        for e in &f.extents {
            for v in [e.logical_start, e.physical_start, e.block_count] {
                b.extend_from_slice(&v.to_le_bytes());
            }
            b.extend_from_slice(&e.write_id);
        }
    }
    b
}
struct Decoder<'a>(&'a [u8]);
impl<'a> Decoder<'a> {
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if n > self.0.len() { return Err(invalid("Truncated metadata record")); }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn byte(&mut self) -> io::Result<u8> { Ok(self.take(1)?[0]) }
    fn u64(&mut self) -> io::Result<u64> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
}
fn decode_files(bytes: &[u8]) -> io::Result<Files> {
    let mut d = Decoder(bytes);
    let count = d.u64()?;
    if count > (d.0.len() / 51) as u64 { return Err(invalid("Invalid file count")); }
    let mut files = Files::new();
    for _ in 0..count {
        let id = d.u64()?;
        let parent_id = d.u64()?;
        let kind = match d.byte()? { 1 => FileKind::File, 2 => FileKind::Directory,
            _ => return Err(invalid("Invalid file kind")) };
        let len = usize::from(d.byte()?);
        let name = std::str::from_utf8(d.take(len)?).map_err(|_| invalid("Invalid UTF-8 filename"))?.to_owned();
        let size = d.u64()?;
        let created_at = d.u64()?;
        let modified_at = d.u64()?;
        let n = d.u64()?;
        if n > (d.0.len() / 56) as u64 { return Err(invalid("Invalid extent count")); }
        let mut extents = Vec::new();
        extents.try_reserve_exact(to_usize(n)?).map_err(|_| other("Cannot allocate extents"))?;
        for _ in 0..n {
            extents.push(Extent { logical_start: d.u64()?, physical_start: d.u64()?, block_count: d.u64()?,
                write_id: d.take(32)?.try_into().unwrap() });
        }
        let f = FileMetadata { id, parent_id, name, kind, size, created_at, modified_at, extents };
        if files.insert(id, f).is_some() { return Err(invalid("Duplicate file ID")); }
    }
    if !d.0.is_empty() { return Err(invalid("Trailing file metadata")); }
    Ok(files)
}

// Chained pages are used ONLY for sequential metadata streams, not file data.
// Page: type[4], payload_len[4], next[8], payload[4072], checksum[8].
fn write_chain(disk: &Disk, pages: &[u64], magic: [u8; 4], snapshot: WriteId, data: &[u8]) -> io::Result<()> {
    if pages.is_empty() || pages.len() as u64 != div_up(data.len() as u64, PAGE_PAYLOAD as u64) {
        return Err(invalid("Invalid page allocation"));
    }
    for (i, chunk) in data.chunks(PAGE_PAYLOAD).enumerate() {
        let mut b = [0; BLOCK_SIZE];
        b[..4].copy_from_slice(&magic);
        b[4..8].copy_from_slice(&(chunk.len() as u32).to_le_bytes());
        put_u64(&mut b, 8, pages.get(i + 1).copied().unwrap_or(NONE));
        b[16..16 + chunk.len()].copy_from_slice(chunk);
        seal(&mut b);
        disk.write_block(pages[i], RecordContext::Metadata { snapshot, kind: magic }, &b)?;
    }
    Ok(())
}
fn read_chain(disk: &Disk, root: u64, total: u64, magic: [u8; 4], snapshot: WriteId, max_len: Option<u64>)
              -> io::Result<(Vec<u64>, Vec<u8>)> {
    let mut pages = Vec::new();
    let mut visited = BTreeSet::new();
    let mut data = Vec::new();
    let mut id = root;
    while id != NONE {
        if id >= total || !visited.insert(id) { return Err(invalid("Invalid or cyclic metadata chain")); }
        let b = disk.read_block(id, RecordContext::Metadata { snapshot, kind: magic })?;
        if b[..4] != magic || !verify(&b) { return Err(invalid("Corrupted metadata page")); }
        let used = u32::from_le_bytes(b[4..8].try_into().unwrap()) as usize;
        let next = u64_at(&b, 8);
        if used == 0 || used > PAGE_PAYLOAD || (next != NONE && used != PAGE_PAYLOAD) {
            return Err(invalid("Invalid metadata page length"));
        }
        if let Some(max) = max_len {
            if (data.len() as u64).checked_add(used as u64).map_or(true, |n| n > max) {
                return Err(invalid("Oversized metadata stream"));
            }
        }
        data.try_reserve(used).map_err(|_| other("Cannot allocate metadata"))?;
        data.extend_from_slice(&b[16..16 + used]);
        pages.push(id);
        id = next;
    }
    if pages.is_empty() { return Err(invalid("Missing metadata chain")); }
    Ok((pages, data))
}

fn validate_and_build_bitmap(files: &Files, total: u64, next_id: u64, index: &[u64], maps: &[u64])
                             -> io::Result<Bitmap> {
    let mut bitmap = Bitmap::new(total)?;
    for id in index.iter().chain(maps) { bitmap.claim(*id, 1)?; }
    let mut names = BTreeSet::new();
    for (&id, f) in files {
        if id == 0 || id != f.id || id >= next_id || !valid_name(&f.name)
            || !names.insert((f.parent_id, f.name.as_str())) {
            return Err(invalid("Invalid or duplicate metadata entry"));
        }
        if f.parent_id != 0 &&
            (f.parent_id >= id || files.get(&f.parent_id).map(|p| p.kind) != Some(FileKind::Directory)) {
            return Err(invalid("Invalid parent directory"));
        }
        if f.kind == FileKind::Directory && (f.size != 0 || !f.extents.is_empty()) {
            return Err(invalid("Directory has file data"));
        }
        let mut last = 0;
        for e in &f.extents {
            let end = e.logical_start.checked_add(e.block_count).ok_or_else(|| invalid("Logical overflow"))?;
            if e.block_count == 0 || e.logical_start < last || end > div_up(f.size, B) {
                return Err(invalid("Invalid logical extent"));
            }
            bitmap.claim(e.physical_start, e.block_count)?;
            last = end;
        }
    }
    Ok(bitmap)
}
struct Snapshot { sb: SuperBlock, bitmap: Bitmap, files: Files }
struct State { current: Snapshot, previous: Option<Bitmap>, poisoned: bool }
struct Core { disk: Disk, state: RwLock<State> }
fn load_snapshot(disk: &Disk, offset: u64) -> io::Result<Snapshot> {
    let b = disk.read_record(offset, RecordContext::Superblock)?;
    let sb = SuperBlock::from_bytes(&b)?;
    if disk.block_offset(sb.total_blocks)? > disk.file.metadata()?.len() { return Err(invalid("Truncated block arena")); }
    let (map_pages, bytes) = read_chain(disk, sb.allocation_root, sb.total_blocks, BITMAP_MAGIC, sb.snapshot_id,
                                        Some(div_up(sb.total_blocks, 8)))?;
    let bitmap = Bitmap::from_bytes(sb.total_blocks, bytes)?;
    let (index_pages, data) = read_chain(disk, sb.file_index_root, sb.total_blocks, INDEX_MAGIC, sb.snapshot_id, None)?;
    let data = Zeroizing::new(data);
    let files = decode_files(&data)?;
    let actual = validate_and_build_bitmap(&files, sb.total_blocks, sb.next_file_id, &index_pages, &map_pages)?;
    if bitmap != actual || bitmap.free_blocks() != sb.free_blocks { return Err(invalid("Allocation bitmap mismatch")); }
    Ok(Snapshot { sb, bitmap, files })
}
fn ensure_ready(state: &State) -> io::Result<()> {
    if state.poisoned { Err(other("Commit failed; close and reopen container")) } else { Ok(()) }
}
fn commit(core: &Core, state: &mut State, files: Files, next_id: u64, mut allocator: Allocator) -> io::Result<()> {
    // All new data blocks have already been written. Only publish a root
    // after all new metadata and allocation pages are durable.
    let result: io::Result<Snapshot> = (|| {
        let data = Zeroizing::new(encode_files(&files));
        let index_pages = allocator.pages(div_up(data.len() as u64, PAGE_PAYLOAD as u64))?;
        let mut map_pages = Vec::new();
        loop {
            let needed = div_up(div_up(allocator.total, 8), PAGE_PAYLOAD as u64);
            let have = map_pages.len() as u64;
            if have == needed { break; }
            map_pages.extend(allocator.pages(needed - have)?);
        }
        let bitmap = validate_and_build_bitmap(&files, allocator.total, next_id, &index_pages, &map_pages)?;
        let sb = SuperBlock {
            block_size: BLOCK_SIZE as u32, total_blocks: allocator.total, free_blocks: bitmap.free_blocks(),
            allocation_root: map_pages[0], file_index_root: index_pages[0], next_file_id: next_id,
            generation: state.current.sb.generation.checked_add(1).ok_or_else(|| other("Generation overflow"))?,
            snapshot_id: if core.disk.algorithm().is_encrypted() { random_bytes()? } else { [0; 32] },
        };
        write_chain(&core.disk, &index_pages, INDEX_MAGIC, sb.snapshot_id, &data)?;
        write_chain(&core.disk, &map_pages, BITMAP_MAGIC, sb.snapshot_id, bitmap.as_bytes())?;
        // Never shrink: a previous generation may refer to higher blocks.
        let end = core.disk.block_offset(sb.total_blocks)?;
        if core.disk.file.metadata()?.len() < end { core.disk.file.set_len(end)?; }
        core.disk.sync()?;
        let slot = if sb.generation % 2 == 1 { SUPERBLOCK_A_OFFSET } else { core.disk.slot_b() };
        core.disk.write_record(slot, RecordContext::Superblock, &sb.to_bytes())?;
        core.disk.sync()?;
        Ok(Snapshot { sb, bitmap, files })
    })();
    match result {
        Ok(new) => {
            let old = std::mem::replace(&mut state.current, new);
            state.previous = if old.sb.generation == 0 { None } else { Some(old.bitmap) };
            Ok(())
        }
        Err(e) => {
            // A failed superblock flush has an ambiguous commit result.
            state.poisoned = true;
            Err(e)
        }
    }
}

fn path_components(path: &str) -> io::Result<Vec<&str>> {
    let path = path.strip_prefix('/').unwrap_or(path);
    if path.is_empty() { return Ok(Vec::new()); }
    let parts: Vec<_> = path.split('/').collect();
    if !parts.iter().all(|p| valid_name(p)) { return Err(input("Invalid container path")); }
    Ok(parts)
}
fn child(files: &Files, parent: u64, name: &str) -> Option<u64> {
    files.values().find(|f| f.parent_id == parent && f.name == name).map(|f| f.id)
}
fn resolve_parts(files: &Files, parts: &[&str]) -> io::Result<u64> {
    let mut parent = 0;
    for &part in parts {
        if parent != 0 && files.get(&parent).map(|f| f.kind) != Some(FileKind::Directory) {
            return Err(input("Path component is not a directory"));
        }
        parent = child(files, parent, part).ok_or_else(missing)?;
    }
    Ok(parent)
}
fn parent_and_name(files: &Files, path: &str) -> io::Result<(u64, String)> {
    let parts = path_components(path)?;
    let (name, parents) = parts.split_last().ok_or_else(|| input("Cannot create root"))?;
    let parent = resolve_parts(files, parents)?;
    if parent != 0 && files.get(&parent).map(|f| f.kind) != Some(FileKind::Directory) {
        return Err(input("Parent is not a directory"));
    }
    Ok((parent, (*name).to_owned()))
}
/// A container entry addressed by numeric ID or a case-sensitive UTF-8 path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FileTarget {
    Id(u64),
    Path(String),
}

impl From<u64> for FileTarget {
    fn from(id: u64) -> Self { Self::Id(id) }
}
impl From<&str> for FileTarget {
    fn from(path: &str) -> Self { Self::Path(path.to_owned()) }
}
impl From<String> for FileTarget {
    fn from(path: String) -> Self { Self::Path(path) }
}
impl From<&String> for FileTarget {
    fn from(path: &String) -> Self { Self::Path(path.clone()) }
}
impl From<&FileTarget> for FileTarget {
    fn from(target: &FileTarget) -> Self { target.clone() }
}

impl FileTarget {
    fn resolve(&self, files: &Files) -> io::Result<u64> {
        match self {
            Self::Id(id) => Ok(*id),
            Self::Path(path) => resolve_parts(files, &path_components(path)?),
        }
    }
}

fn regular_file(files: &Files, id: u64) -> io::Result<&FileMetadata> {
    let f = files.get(&id).ok_or_else(missing)?;
    if f.kind != FileKind::File { Err(input("Entry is a directory")) } else { Ok(f) }
}
fn find_extent(extents: &[Extent], logical: u64) -> Option<&Extent> {
    let p = extents.partition_point(|e| e.logical_start <= logical);
    let e = extents.get(p.checked_sub(1)?)?;
    (logical - e.logical_start < e.block_count).then_some(e)
}
fn physical_block(extents: &[Extent], logical: u64) -> Option<u64> {
    find_extent(extents, logical).map(|e| e.physical_start + (logical - e.logical_start))
}
fn data_context(file: u64, e: &Extent, logical: u64) -> RecordContext {
    RecordContext::Data { allocation: e.write_id, file, logical }
}
fn read_logical(disk: &Disk, f: &FileMetadata, logical: u64) -> io::Result<[u8; BLOCK_SIZE]> {
    match find_extent(&f.extents, logical) {
        Some(e) => disk.read_block(e.physical_start + (logical - e.logical_start),
                                   data_context(f.id, e, logical)),
        None => Ok([0; BLOCK_SIZE]),
    }
}
fn normalize(mut extents: Vec<Extent>) -> Vec<Extent> {
    extents.sort_unstable_by_key(|e| e.logical_start);
    let mut out: Vec<Extent> = Vec::new();
    for e in extents {
        if let Some(last) = out.last_mut() {
            if last.logical_start + last.block_count == e.logical_start &&
                last.physical_start + last.block_count == e.physical_start && last.write_id == e.write_id {
                last.block_count += e.block_count;
                continue;
            }
        }
        out.push(e);
    }
    out
}
fn replace_range(old: &[Extent], start: u64, end: u64, new: Vec<Extent>) -> Vec<Extent> {
    let mut out = new;
    for &e in old {
        let e_end = e.logical_start + e.block_count;
        if e_end <= start || e.logical_start >= end { out.push(e); continue; }
        if e.logical_start < start {
            out.push(Extent { block_count: start - e.logical_start, ..e });
        }
        if e_end > end {
            out.push(Extent { logical_start: end, physical_start: e.physical_start + end - e.logical_start,
                block_count: e_end - end, ..e });
        }
    }
    normalize(out)
}
fn read_data(disk: &Disk, f: &FileMetadata, offset: u64, buf: &mut [u8]) -> io::Result<usize> {
    let count = (buf.len() as u64).min(f.size.saturating_sub(offset)) as usize;
    let mut done = 0;
    while done < count {
        let pos = offset + done as u64;
        let logical = pos / B;
        let within = pos % B;
        let i = f.extents.partition_point(|e| e.logical_start <= logical);
        let containing = i.checked_sub(1).and_then(|j| f.extents.get(j))
            .filter(|e| logical - e.logical_start < e.block_count);
        if let Some(e) = containing {
            let delta = logical - e.logical_start;
            let available = (e.block_count - delta).saturating_mul(B).saturating_sub(within);
            // Plaintext mode can read the requested contiguous span directly.
            if !disk.algorithm().is_encrypted() {
                let n = available.min((count - done) as u64) as usize;
                let physical = disk.block_offset(e.physical_start + delta)?
                    .checked_add(within).ok_or_else(|| input("Offset overflow"))?;
                disk.read_exact_at(physical, &mut buf[done..done + n])?;
                done += n;
                continue;
            }
            // Authenticate every encrypted block before copying plaintext.
            let useful = available.min((count - done) as u64).min(256 * B - within);
            let blocks = div_up(within + useful, B);
            let start_physical = e.physical_start + delta;
            let start_offset = disk.block_offset(start_physical)?;
            let mut records = zero_buffer(blocks as usize * disk.record_size())?;
            disk.read_exact_at(start_offset, &mut records)?;
            let mut remaining = useful as usize;
            for (i, record) in records.chunks_exact(disk.record_size()).enumerate() {
                let offset = disk.block_offset(start_physical + i as u64)?;
                let block = Zeroizing::new(disk.crypto.decrypt(offset,
                                                               data_context(f.id, e, logical + i as u64), record)?);
                let start = if i == 0 { within as usize } else { 0 };
                let take = (BLOCK_SIZE - start).min(remaining);
                buf[done..done + take].copy_from_slice(&block[start..start + take]);
                done += take;
                remaining -= take;
            }
        } else {
            let next = f.extents.get(i).map(|e| e.logical_start.saturating_mul(B)).unwrap_or(f.size);
            let n = next.saturating_sub(pos).min((count - done) as u64) as usize;
            if n == 0 { return Err(invalid("Invalid sparse extent")); }
            buf[done..done + n].fill(0);
            done += n;
        }
    }
    Ok(count)
}
fn write_data(disk: &Disk, f: &mut FileMetadata, allocator: &mut Allocator, offset: u64, bytes: &[u8])
              -> io::Result<()> {
    if bytes.is_empty() { return Ok(()); }
    let end = offset.checked_add(bytes.len() as u64).ok_or_else(|| input("File size overflow"))?;
    let first = offset / B;
    let last = div_up(end, B);
    let new = allocator.allocate(last - first, first)?;
    for e in &new {
        let mut i = 0;
        while i < e.block_count {
            let logical = e.logical_start + i;
            let base = logical * B;
            // Write as many complete contiguous blocks as possible at once.
            if base >= offset && end - base >= B {
                let blocks = (e.block_count - i).min((end - base) / B);
                let src = (base - offset) as usize;
                let count = (blocks * B) as usize;
                let span = Extent { physical_start: e.physical_start + i, logical_start: logical,
                    block_count: blocks, ..*e };
                disk.write_extent(f.id, &span, &bytes[src..src + count])?;
                i += blocks;
            } else {
                // Only unaligned boundary blocks need a read/modify/write.
                let start = base.max(offset);
                let stop = base.saturating_add(B).min(end);
                let in_block = (start - base) as usize;
                let src = (start - offset) as usize;
                let count = (stop - start) as usize;
                let mut block = Zeroizing::new(read_logical(disk, f, logical)?);
                block[in_block..in_block + count].copy_from_slice(&bytes[src..src + count]);
                disk.write_block(e.physical_start + i, data_context(f.id, e, logical), &block)?;
                i += 1;
            }
        }
    }
    f.extents = replace_range(&f.extents, first, last, new);
    f.size = f.size.max(end);
    f.modified_at = now();
    Ok(())
}

const STREAM_BUFFER_SIZE: usize = 1024 * 1024;

fn zero_buffer(len: usize) -> io::Result<Vec<u8>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(len).map_err(|_| other("Cannot allocate I/O buffer"))?;
    buffer.resize(len, 0);
    Ok(buffer)
}

fn copy_buffer(bytes: &[u8]) -> io::Result<Vec<u8>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(bytes.len()).map_err(|_| other("Cannot allocate I/O buffer"))?;
    buffer.extend_from_slice(bytes);
    Ok(buffer)
}

fn read_at_blocking(core: &Core, target: &FileTarget, offset: u64, buf: &mut [u8]) -> io::Result<usize> {
    let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
    ensure_ready(&state)?;
    let id = target.resolve(&state.current.files)?;
    let f = regular_file(&state.current.files, id)?;
    read_data(&core.disk, f, offset, buf)
}

fn write_at_blocking(core: &Core, target: &FileTarget, offset: Option<u64>, bytes: &[u8]) -> io::Result<usize> {
    let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
    ensure_ready(&state)?;
    let id = target.resolve(&state.current.files)?;
    let original = regular_file(&state.current.files, id)?;
    if bytes.is_empty() { return Ok(0); }
    let offset = offset.unwrap_or(original.size);
    let mut files = state.current.files.clone();
    let f = files.get_mut(&id).ok_or_else(missing)?;
    let mut allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
    write_data(&core.disk, f, &mut allocator, offset, bytes)?;
    let next_id = state.current.sb.next_file_id;
    commit(core, &mut state, files, next_id, allocator)?;
    Ok(bytes.len())
}

fn file_size_blocking(core: &Core, id: u64) -> io::Result<u64> {
    let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
    ensure_ready(&state)?;
    Ok(regular_file(&state.current.files, id)?.size)
}

// Distinguish absent entries from invalid paths and I/O errors. A traversal
// through a regular file is treated as a missing descendant.
fn entry_kind(files: &Files, path: &str) -> io::Result<Option<FileKind>> {
    let parts = path_components(path)?;
    let mut parent = 0;
    let mut kind = FileKind::Directory;
    for part in parts {
        if kind != FileKind::Directory { return Ok(None); }
        let Some(id) = child(files, parent, part) else { return Ok(None); };
        let f = files.get(&id).ok_or_else(|| invalid("Missing child metadata"))?;
        parent = id;
        kind = f.kind;
    }
    Ok(Some(kind))
}

// Read as much as will fit, handling short reads and Interrupted correctly.
// A short final chunk is zero-padded on disk, not in the logical file.
fn fill_chunk(reader: &mut impl Read, buffer: &mut [u8]) -> io::Result<usize> {
    let mut total = 0;
    while total < buffer.len() {
        match reader.read(&mut buffer[total..]) {
            Ok(0) => break,
            Ok(n) if n <= buffer.len() - total => total += n,
            Ok(_) => return Err(invalid("Reader returned an invalid byte count")),
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(total)
}

// Replace or create one file in a single COW transaction. If reading the
// source fails before commit, the prior file is unchanged. The caller's
// reader MUST NOT re-enter this same open container while its lock is held.
fn replace_from_reader(core: &Core, path: &str, reader: &mut impl Read)
                       -> io::Result<(u64, u64)>
{
    let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
    ensure_ready(&state)?;
    let (parent_id, name) = parent_and_name(&state.current.files, path)?;
    let mut next_id = state.current.sb.next_file_id;
    let (id, created_at) = match child(&state.current.files, parent_id, &name) {
        Some(id) => (id, regular_file(&state.current.files, id)?.created_at),
        None => {
            let id = next_id;
            next_id = next_id.checked_add(1).ok_or_else(|| other("File ID overflow"))?;
            (id, now())
        }
    };
    let mut allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
    let mut extents = Vec::new();
    let mut size = 0u64;
    let mut buffer = Zeroizing::new(zero_buffer(STREAM_BUFFER_SIZE)?);
    loop {
        let n = fill_chunk(reader, &mut buffer)?;
        if n == 0 { break; }
        let logical = size / B;
        let next_size = size.checked_add(n as u64).ok_or_else(|| input("File size overflow"))?;
        let blocks = div_up(n as u64, B);
        let padded = (blocks * B) as usize;
        buffer[n..padded].fill(0);
        let allocated = allocator.allocate(blocks, logical)?;
        let mut at = 0;
        for e in &allocated {
            let len = (e.block_count * B) as usize;
            core.disk.write_extent(id, e, &buffer[at..at + len])?;
            at += len;
        }
        extents.extend(allocated);
        size = next_size;
        if n < buffer.len() { break; } // fill_chunk stopped at EOF.
    }
    let mut files = state.current.files.clone();
    files.insert(id, FileMetadata { id, parent_id, name, kind: FileKind::File, size,
        created_at, modified_at: now(), extents: normalize(extents) });
    commit(core, &mut state, files, next_id, allocator)?;
    Ok((id, size))
}

// Copy from a stable snapshot without ever materializing the entire file.
// The sink MUST NOT re-enter this same open container during the call.
fn copy_to_writer(disk: &Disk, file: &FileMetadata, writer: &mut impl Write) -> io::Result<u64> {
    let mut buffer = Zeroizing::new(zero_buffer(STREAM_BUFFER_SIZE)?);
    let mut offset = 0;
    while offset < file.size {
        let n = read_data(disk, file, offset, &mut buffer)?;
        if n == 0 { return Err(io::Error::new(ErrorKind::UnexpectedEof, "Unexpected end of file")); }
        writer.write_all(&buffer[..n])?;
        offset += n as u64;
    }
    writer.flush()?;
    Ok(offset)
}

fn seek_relative(base: u64, delta: i64) -> io::Result<u64> {
    let next = i128::from(base) + i128::from(delta);
    u64::try_from(next).map_err(|_| input("Seek position outside u64 range"))
}

// All clones share this open container. An exclusive OS file lock prevents
// cooperating UVFS processes from independently writing the same container.
#[derive(Clone)]
pub struct FileSystem {
    header: Header,
    core: Arc<Core>,
}
impl FileSystem {
    /// Reads only the public, unencrypted container header.
    ///
    /// This does not require a password, derive a key, decrypt any blocks,
    /// or open the filesystem for writing. The returned header is unverified
    /// until an encrypted container is successfully opened.
    ///
    /// Invalid headers, unsupported versions/algorithms and I/O errors
    /// are returned to the caller.
    pub fn read_metadata(path: impl AsRef<Path>) -> io::Result<Header> {
        Header::read(path)
    }

    /// Nonblocking-to-caller equivalent, using the existing I/O worker pool.
    pub async fn read_metadata_async(path: impl AsRef<Path>) -> io::Result<Header> {
        Header::read_async(path).await
    }

    /// Creates a new on-disk container. Never truncates an existing file.
    /// Use None as the password only for EncryptionAlgorithm::None, which
    /// stores all file contents and metadata as plaintext.
    pub fn create(path: impl AsRef<Path>, title: &str, password: Option<&str>,
                  algorithm: EncryptionAlgorithm) -> io::Result<Self> {
        let header = Header::create(title, algorithm)?;
        let header_bytes = header.to_bytes()?;
        let crypto = Crypto::derive(&header, password.map(str::as_bytes))?;
        let mut file = OpenOptions::new().read(true).write(true).create_new(true).open(path)?;
        file.try_lock().map_err(io::Error::from)?;
        file.write_all(&header_bytes)?;
        let disk = Disk::new(file, crypto);
        disk.file.set_len(disk.data_offset())?;
        let core = Arc::new(Core { disk, state: RwLock::new(State {
            current: Snapshot { sb: SuperBlock::empty(), bitmap: Bitmap::new(0)?, files: Files::new() },
            previous: None, poisoned: false,
        }) });
        {
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            let allocator = Allocator::new(&state.current.bitmap, None, core.disk.algorithm());
            commit(&core, &mut state, Files::new(), 1, allocator)?;
        }
        Ok(Self { header, core })
    }

    pub fn create_unencrypted(path: impl AsRef<Path>, title: &str) -> io::Result<Self> {
        Self::create(path, title, None, EncryptionAlgorithm::None)
    }

    /// Opens both superblocks, verifies metadata, and chooses the newest valid snapshot.
    /// None is required for plaintext; a nonempty Some(password) for AES-GCM.
    pub fn open(path: impl AsRef<Path>, password: Option<&str>) -> io::Result<Self> {
        let mut file = OpenOptions::new().read(true).write(true).open(path)?;
        file.try_lock().map_err(io::Error::from)?;
        let mut bytes = [0; HEADER_SIZE];
        file.read_exact(&mut bytes)?;
        let header = Header::from_bytes(&bytes)?;
        let crypto = Crypto::derive(&header, password.map(str::as_bytes))?;
        let disk = Disk::new(file, crypto);
        let a = load_snapshot(&disk, SUPERBLOCK_A_OFFSET).ok()
            .filter(|s| s.sb.generation % 2 == 1);
        let b = load_snapshot(&disk, disk.slot_b()).ok()
            .filter(|s| s.sb.generation % 2 == 0);
        let (current, previous) = match (a, b) {
            (Some(a), Some(b)) if a.sb.generation > b.sb.generation => (a, Some(b.bitmap)),
            (Some(a), Some(b)) => (b, Some(a.bitmap)),
            (Some(s), None) | (None, Some(s)) => (s, None),
            (None, None) => {
                let message = if header.algorithm.is_encrypted() {
                    "Cannot authenticate either snapshot: wrong password or damaged container"
                } else { "Neither plaintext snapshot is valid" };
                return Err(invalid(message));
            },
        };
        let core = Arc::new(Core { disk, state: RwLock::new(State { current, previous, poisoned: false }) });
        Ok(Self { header, core })
    }
    /// Nonblocking-to-caller constructors for use with an async executor.
    pub async fn create_async(path: impl AsRef<Path>, title: &str, password: Option<&str>,
                              algorithm: EncryptionAlgorithm) -> io::Result<Self> {
        let path = path.as_ref().to_owned();
        let title = title.to_owned();
        let password = password.map(|p| Zeroizing::new(p.to_owned()));
        worker::run(move || Self::create(path, &title, password.as_ref().map(|p| p.as_str()), algorithm)).await
    }
    pub async fn open_async(path: impl AsRef<Path>, password: Option<&str>) -> io::Result<Self> {
        let path = path.as_ref().to_owned();
        let password = password.map(|p| Zeroizing::new(p.to_owned()));
        worker::run(move || Self::open(path, password.as_ref().map(|p| p.as_str()))).await
    }
    pub fn header(&self) -> &Header { &self.header }
    pub fn algorithm(&self) -> EncryptionAlgorithm { self.header.algorithm }
    pub fn physical_block_size(&self) -> usize { self.algorithm().record_size() }
    pub fn block_offset(&self, block: u64) -> io::Result<u64> {
        self.core.disk.block_offset(block)
    }

    pub async fn superblock(&self) -> io::Result<SuperBlock> {
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            Ok(state.current.sb.clone())
        }).await
    }
    pub async fn allocation_bitmap(&self) -> io::Result<Bitmap> {
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            Ok(state.current.bitmap.clone())
        }).await
    }
    /// Counts currently reusable blocks (excludes the previous snapshot).
    pub async fn reusable_blocks(&self) -> io::Result<u64> {
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let alloc = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
            Ok(alloc.free.iter().map(|r| r.1).sum())
        }).await
    }
    /// Returns an entry ID. Root directory ID is always 0.
    pub async fn lookup(&self, path: &str) -> io::Result<u64> {
        let path = path.to_owned();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            resolve_parts(&state.current.files, &path_components(&path)?)
        }).await
    }
    pub async fn metadata(&self, target: impl Into<FileTarget>) -> io::Result<FileMetadata> {
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            state.current.files.get(&id).cloned().ok_or_else(missing)
        }).await
    }
    pub async fn list(&self, directory: impl Into<FileTarget>) -> io::Result<Vec<FileMetadata>> {
        let directory = directory.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let directory_id = directory.resolve(&state.current.files)?;
            if directory_id != 0 && state.current.files.get(&directory_id).ok_or_else(missing)?.kind != FileKind::Directory {
                return Err(input("Entry is not a directory"));
            }
            Ok(state.current.files.values().filter(|f| f.parent_id == directory_id).cloned().collect())
        }).await
    }
    async fn create_entry(&self, path: &str, kind: FileKind) -> io::Result<u64> {
        let path = path.to_owned();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let (parent_id, name) = parent_and_name(&state.current.files, &path)?;
            if child(&state.current.files, parent_id, &name).is_some() { return Err(exists()); }
            let id = state.current.sb.next_file_id;
            let next_id = id.checked_add(1).ok_or_else(|| other("File ID overflow"))?;
            let ts = now();
            let mut files = state.current.files.clone();
            files.insert(id, FileMetadata { id, parent_id, name, kind, size: 0,
                created_at: ts, modified_at: ts, extents: Vec::new() });
            let allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
            commit(&core, &mut state, files, next_id, allocator)?;
            Ok(id)
        }).await
    }
    pub async fn create_file(&self, path: &str) -> io::Result<u64> {
        self.create_entry(path, FileKind::File).await
    }
    pub async fn create_dir(&self, path: &str) -> io::Result<u64> {
        self.create_entry(path, FileKind::Directory).await
    }

    /// True for any existing entry (including the implicit root directory).
    /// A malformed path or a failed filesystem is still an error.
    pub async fn exists(&self, path: &str) -> io::Result<bool> {
        Ok(self.kind_at(path).await?.is_some())
    }

    pub async fn file_exists(&self, path: &str) -> io::Result<bool> {
        Ok(self.kind_at(path).await? == Some(FileKind::File))
    }

    pub async fn directory_exists(&self, path: &str) -> io::Result<bool> {
        Ok(self.kind_at(path).await? == Some(FileKind::Directory))
    }

    pub async fn dir_exists(&self, path: &str) -> io::Result<bool> {
        self.directory_exists(path).await
    }

    async fn kind_at(&self, path: &str) -> io::Result<Option<FileKind>> {
        let path = path.to_owned();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            entry_kind(&state.current.files, &path)
        }).await
    }

    /// Creates all missing parent directories in one transaction.
    /// Existing directories are reused; a regular file in the path is an error.
    pub async fn create_dir_all(&self, path: &str) -> io::Result<u64> {
        let path = path.to_owned();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let parts = path_components(&path)?;
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let mut files = state.current.files.clone();
            let mut next_id = state.current.sb.next_file_id;
            let mut parent = 0;
            let mut changed = false;
            for name in parts {
                if let Some(id) = child(&files, parent, name) {
                    if files.get(&id).ok_or_else(missing)?.kind != FileKind::Directory {
                        return Err(input("Path component is not a directory"));
                    }
                    parent = id;
                } else {
                    let id = next_id;
                    next_id = next_id.checked_add(1).ok_or_else(|| other("File ID overflow"))?;
                    let ts = now();
                    files.insert(id, FileMetadata {
                        id, parent_id: parent, name: name.to_owned(), kind: FileKind::Directory,
                        size: 0, created_at: ts, modified_at: ts, extents: Vec::new(),
                    });
                    parent = id;
                    changed = true;
                }
            }
            if changed {
                let allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
                commit(&core, &mut state, files, next_id, allocator)?;
            }
            Ok(parent)
        }).await
    }

    /// Reads a complete file into a Vec. Prefer open_reader/read_to_writer
    /// for large files; a complete file must fit in process memory here.
    pub async fn read_file(&self, target: impl Into<FileTarget>) -> io::Result<Vec<u8>> {
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            let file = regular_file(&state.current.files, id)?;
            let mut buffer = zero_buffer(to_usize(file.size)?)?;
            let n = read_data(&core.disk, file, 0, &mut buffer)?;
            if n != buffer.len() {
                return Err(io::Error::new(ErrorKind::UnexpectedEof, "Short whole-file read"));
            }
            Ok(buffer)
        }).await
    }

    /// Reads up to len bytes at offset, returning an owned buffer.
    pub async fn read_range(&self, target: impl Into<FileTarget>, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            let file = regular_file(&state.current.files, id)?;
            let count = (len as u64).min(file.size.saturating_sub(offset)) as usize;
            let mut buffer = zero_buffer(count)?;
            let n = read_data(&core.disk, file, offset, &mut buffer)?;
            buffer.truncate(n);
            Ok(buffer)
        }).await
    }

    /// Creates a regular file or atomically replaces its complete contents.
    /// Existing directories cannot be overwritten. Parent directories must exist.
    /// Returns bytes written. Empty input creates/truncates to an empty file.
    pub async fn write_file(&self, path: &str, bytes: &[u8]) -> io::Result<usize> {
        let path = path.to_owned();
        let core = Arc::clone(&self.core);
        let bytes = Zeroizing::new(copy_buffer(bytes)?);
        let len = bytes.len();
        worker::run(move || {
            let mut source = io::Cursor::new(bytes.as_slice());
            replace_from_reader(&core, &path, &mut source)?;
            Ok(len)
        }).await
    }

    /// Streams an owned std::io::Read source into a new or existing file.
    /// Publishes the replacement in one transaction after EOF.
    /// Uses a fixed 1 MiB transfer buffer; no input-size requirement.
    /// The source must not re-enter this same open container while streaming.
    pub async fn write_from_reader<R>(&self, path: &str, mut reader: R) -> io::Result<u64>
    where R: Read + Send + 'static
    {
        let path = path.to_owned();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let (_, count) = replace_from_reader(&core, &path, &mut reader)?;
            Ok(count)
        }).await
    }

    /// Streams a stable file snapshot to an owned std::io::Write sink,
    /// flushes it, and returns (sink, bytes_written). The sink must not
    /// re-enter this same open container while streaming.
    pub async fn read_to_writer<W>(&self, target: impl Into<FileTarget>, mut writer: W) -> io::Result<(W, u64)>
    where W: Write + Send + 'static
    {
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            let file = regular_file(&state.current.files, id)?;
            let count = copy_to_writer(&core.disk, file, &mut writer)?;
            Ok((writer, count))
        }).await
    }

    /// Size of a regular file without loading its contents.
    pub async fn file_len(&self, target: impl Into<FileTarget>) -> io::Result<u64> {
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            Ok(regular_file(&state.current.files, id)?.size)
        }).await
    }

    async fn open_handle(&self, target: FileTarget, readable: bool, writable: bool) -> io::Result<FileHandle> {
        let core = Arc::clone(&self.core);
        let id = worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            regular_file(&state.current.files, id)?;
            Ok(id)
        }).await?;
        Ok(FileHandle { fs: self.clone(), id, position: 0, readable, writable })
    }

    /// Opens an existing file for reading and seeking.
    pub async fn open_reader(&self, target: impl Into<FileTarget>) -> io::Result<FileHandle> {
        self.open_handle(target.into(), true, false).await
    }

    /// Opens an existing file for reading, writing and seeking. Does not truncate.
    pub async fn open_file(&self, target: impl Into<FileTarget>) -> io::Result<FileHandle> {
        self.open_handle(target.into(), true, true).await
    }

    /// Creates or truncates a file and opens a write-only, seekable output stream.
    /// Use open_file to modify an existing file without truncating it.
    pub async fn open_writer(&self, path: &str) -> io::Result<FileHandle> {
        let path = path.to_owned();
        let core = Arc::clone(&self.core);
        let id = worker::run(move || {
            let (id, _) = replace_from_reader(&core, &path, &mut io::empty())?;
            Ok(id)
        }).await?;
        Ok(FileHandle { fs: self.clone(), id, position: 0, readable: false, writable: true })
    }

    /// Random-access read. Returns 0 at EOF. Sparse regions read as zeroes.
    pub async fn read_at(&self, target: impl Into<FileTarget>, offset: u64, buf: &mut [u8]) -> io::Result<usize> {
        let result = Zeroizing::new(self.read_range(target, offset, buf.len()).await?);
        buf[..result.len()].copy_from_slice(&result);
        Ok(result.len())
    }
    /// Writes only touched blocks; extends with sparse zeroes if necessary.
    /// Returns the number of input bytes on success, after a durable commit.
    pub async fn write_at(&self, target: impl Into<FileTarget>, offset: u64, bytes: &[u8]) -> io::Result<usize> {
        self.write_inner(target.into(), Some(offset), bytes).await
    }
    /// Appends in a single transaction (no separate size lookup race).
    pub async fn append(&self, target: impl Into<FileTarget>, bytes: &[u8]) -> io::Result<usize> {
        self.write_inner(target.into(), None, bytes).await
    }
    async fn write_inner(&self, target: FileTarget, offset: Option<u64>, bytes: &[u8]) -> io::Result<usize> {
        let core = Arc::clone(&self.core);
        let bytes = Zeroizing::new(copy_buffer(bytes)?);
        worker::run(move || write_at_blocking(&core, &target, offset, &bytes)).await
    }
    /// Truncates or extends a file. Extended ranges are sparse zeroes.
    pub async fn set_len(&self, target: impl Into<FileTarget>, size: u64) -> io::Result<()> {
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            let original = regular_file(&state.current.files, id)?;
            if size == original.size { return Ok(()); }
            let mut allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
            let mut files = state.current.files.clone();
            let f = files.get_mut(&id).ok_or_else(missing)?;
            if size < f.size {
                let keep = div_up(size, B);
                if size % B != 0 {
                    let logical = size / B;
                    if physical_block(&f.extents, logical).is_some() {
                        let mut block = Zeroizing::new(read_logical(&core.disk, f, logical)?);
                        block[(size % B) as usize..].fill(0);
                        let e = allocator.allocate(1, logical)?;
                        core.disk.write_block(e[0].physical_start, data_context(f.id, &e[0], logical), &block)?;
                        f.extents = replace_range(&f.extents, logical, logical + 1, e);
                    }
                }
                f.extents = replace_range(&f.extents, keep, u64::MAX, Vec::new());
            }
            f.size = size;
            f.modified_at = now();
            let next_id = state.current.sb.next_file_id;
            commit(&core, &mut state, files, next_id, allocator)
        }).await
    }
    /// Removes a regular file or an empty directory. Does not shrink the host file.
    pub async fn remove(&self, target: impl Into<FileTarget>) -> io::Result<()> {
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            if !state.current.files.contains_key(&id) { return Err(missing()); }
            if state.current.files.values().any(|f| f.parent_id == id) {
                return Err(input("Directory is not empty"));
            }
            let mut files = state.current.files.clone();
            files.remove(&id);
            let allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
            let next_id = state.current.sb.next_file_id;
            commit(&core, &mut state, files, next_id, allocator)
        }).await
    }
    /// Renames an entry without moving it or rewriting any file data.
    pub async fn rename(&self, target: impl Into<FileTarget>, name: &str) -> io::Result<()> {
        if !valid_name(name) { return Err(input("Invalid filename")); }
        let name = name.to_owned();
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            let original = state.current.files.get(&id).ok_or_else(missing)?;
            if original.name == name { return Ok(()); }
            if child(&state.current.files, original.parent_id, &name).is_some() { return Err(exists()); }
            let mut files = state.current.files.clone();
            let f = files.get_mut(&id).ok_or_else(missing)?;
            f.name = name;
            f.modified_at = now();
            let allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
            let next_id = state.current.sb.next_file_id;
            commit(&core, &mut state, files, next_id, allocator)
        }).await
    }
    /// Streams a disk file into a new container entry in one transaction.
    /// Uses a fixed 1 MiB buffer; the source must not be changed during import.
    pub async fn import_file(&self, source: impl AsRef<Path>, destination: &str) -> io::Result<u64> {
        let source = source.as_ref().to_owned();
        let destination = destination.to_owned();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let mut source = File::open(source)?;
            let meta = source.metadata()?;
            if !meta.is_file() { return Err(input("Source is not a regular file")); }
            let size = meta.len();
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let (parent_id, name) = parent_and_name(&state.current.files, &destination)?;
            if child(&state.current.files, parent_id, &name).is_some() { return Err(exists()); }
            let mut allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
            let extents = allocator.allocate(div_up(size, B), 0)?;
            let mut remaining = size;
            let id = state.current.sb.next_file_id;
            let mut buffer = Zeroizing::new(zero_buffer(STREAM_BUFFER_SIZE)?);
            for e in &extents {
                let mut blocks = e.block_count;
                let mut physical = e.physical_start;
                while blocks > 0 {
                    let nblocks = blocks.min(buffer.len() as u64 / B);
                    let nbytes = (nblocks * B) as usize;
                    let useful = remaining.min(nbytes as u64) as usize;
                    source.read_exact(&mut buffer[..useful])?;
                    buffer[useful..nbytes].fill(0);
                    let span = Extent { physical_start: physical,
                        logical_start: e.logical_start + (physical - e.physical_start),
                        block_count: nblocks, ..*e };
                    core.disk.write_extent(id, &span, &buffer[..nbytes])?;
                    remaining -= useful as u64;
                    physical += nblocks;
                    blocks -= nblocks;
                }
            }
            if source.metadata()?.len() != size { return Err(input("Source size changed during import")); }
            let next_id = id.checked_add(1).ok_or_else(|| other("File ID overflow"))?;
            let ts = now();
            let mut files = state.current.files.clone();
            files.insert(id, FileMetadata { id, parent_id, name, kind: FileKind::File, size,
                created_at: ts, modified_at: ts, extents: normalize(extents) });
            commit(&core, &mut state, files, next_id, allocator)?;
            Ok(id)
        }).await
    }
    /// Streams an entry to a new external file; never overwrites an existing
    /// destination. An I/O failure can leave a partial destination file.
    pub async fn extract_file(&self, target: impl Into<FileTarget>, destination: impl AsRef<Path>) -> io::Result<()> {
        let destination = destination.as_ref().to_owned();
        let target = target.into();
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let state = core.state.read().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let id = target.resolve(&state.current.files)?;
            let f = regular_file(&state.current.files, id)?;
            let mut out = OpenOptions::new().write(true).create_new(true).open(destination)?;
            copy_to_writer(&core.disk, f, &mut out)?;
            out.sync_all()
        }).await
    }
    /// Publishes an unchanged snapshot. This retires the previous generation,
    /// making its exclusively owned blocks reusable by future transactions.
    pub async fn checkpoint(&self) -> io::Result<()> {
        let core = Arc::clone(&self.core);
        worker::run(move || {
            let mut state = core.state.write().map_err(|_| other("Filesystem lock poisoned"))?;
            ensure_ready(&state)?;
            let files = state.current.files.clone();
            let next_id = state.current.sb.next_file_id;
            let allocator = Allocator::new(&state.current.bitmap, state.previous.as_ref(), core.disk.algorithm());
            commit(&core, &mut state, files, next_id, allocator)
        }).await
    }
}

/// An independent seek cursor over a regular UVFS file.
///
/// The standard Read/Write/Seek traits are blocking. Use read_async,
/// write_async, seek_async and flush_async on an async executor. Each
/// successful write is a separate durable COW transaction. Use BufWriter
/// to batch small synchronous writes; explicitly flush it to observe errors.
///
/// A handle refers to a stable file ID, not its original path. Renames do
/// not invalidate it; after removal, operations fail with NotFound.
pub struct FileHandle {
    fs: FileSystem,
    id: u64,
    position: u64,
    readable: bool,
    writable: bool,
}

impl FileHandle {
    pub fn id(&self) -> u64 { self.id }
    pub fn position(&self) -> u64 { self.position }

    fn require_read(&self) -> io::Result<()> {
        if self.readable { Ok(()) }
        else { Err(io::Error::new(ErrorKind::PermissionDenied, "Handle is not readable")) }
    }
    fn require_write(&self) -> io::Result<()> {
        if self.writable { Ok(()) }
        else { Err(io::Error::new(ErrorKind::PermissionDenied, "Handle is not writable")) }
    }
    fn advance(&mut self, n: usize) -> io::Result<()> {
        self.position = self.position.checked_add(n as u64)
            .ok_or_else(|| input("Stream position overflow"))?;
        Ok(())
    }

    pub async fn len_async(&self) -> io::Result<u64> {
        self.fs.file_len(self.id).await
    }

    pub async fn read_async(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.require_read()?;
        let n = self.fs.read_at(self.id, self.position, buffer).await?;
        self.advance(n)?;
        Ok(n)
    }

    pub async fn read_exact_async(&mut self, buffer: &mut [u8]) -> io::Result<()> {
        let n = self.read_async(buffer).await?;
        if n != buffer.len() {
            return Err(io::Error::new(ErrorKind::UnexpectedEof, "Short stream read"));
        }
        Ok(())
    }

    pub async fn write_async(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.require_write()?;
        let n = self.fs.write_at(self.id, self.position, bytes).await?;
        self.advance(n)?;
        Ok(n)
    }

    pub async fn write_all_async(&mut self, bytes: &[u8]) -> io::Result<()> {
        let n = self.write_async(bytes).await?;
        if n != bytes.len() {
            return Err(io::Error::new(ErrorKind::WriteZero, "Short stream write"));
        }
        Ok(())
    }

    pub async fn seek_async(&mut self, from: SeekFrom) -> io::Result<u64> {
        let next = match from {
            SeekFrom::Start(n) => n,
            SeekFrom::Current(delta) => seek_relative(self.position, delta)?,
            SeekFrom::End(delta) => seek_relative(self.len_async().await?, delta)?,
        };
        self.position = next;
        Ok(next)
    }

    /// All successful writes are already synced by the transaction.
    pub async fn flush_async(&mut self) -> io::Result<()> {
        self.require_write()?;
        self.len_async().await?;
        Ok(())
    }
}

impl Read for FileHandle {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.require_read()?;
        let n = read_at_blocking(&self.fs.core, &FileTarget::Id(self.id), self.position, buffer)?;
        self.advance(n)?;
        Ok(n)
    }
}

impl Write for FileHandle {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.require_write()?;
        let n = write_at_blocking(&self.fs.core, &FileTarget::Id(self.id), Some(self.position), bytes)?;
        self.advance(n)?;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.require_write()?;
        file_size_blocking(&self.fs.core, self.id)?;
        Ok(())
    }
}

impl Seek for FileHandle {
    fn seek(&mut self, from: SeekFrom) -> io::Result<u64> {
        let next = match from {
            SeekFrom::Start(n) => n,
            SeekFrom::Current(delta) => seek_relative(self.position, delta)?,
            SeekFrom::End(delta) => seek_relative(file_size_blocking(&self.fs.core, self.id)?, delta)?,
        };
        self.position = next;
        Ok(next)
    }
}

#[cfg(test)]
mod unit_tests {
    use super::*;
    #[test]
    fn bitmap_bits_and_best_fit() {
        let mut b = Bitmap::new(40).unwrap();
        b.claim(0, 2).unwrap();
        b.claim(8, 10).unwrap();
        b.claim(20, 5).unwrap();
        assert_eq!(b.is_used(0), Some(true));
        assert_eq!(b.is_used(2), Some(false));
        assert_eq!(b.free_blocks(), 23);
        assert!(b.claim(1, 2).is_err());
        let mut alloc = Allocator::new(&b, None, EncryptionAlgorithm::Aes256Gcm);
        let e = alloc.allocate(2, 0).unwrap();
        assert_eq!(e[0].physical_start, 18);
        let e = alloc.allocate(6, 0).unwrap();
        assert_eq!(e[0].physical_start, 2);
    }
    #[test]
    fn extent_split() {
        let old = [Extent { logical_start: 0, physical_start: 10, block_count: 5, write_id: [1; 32] }];
        let result = replace_range(&old, 2, 3, vec![Extent {
            logical_start: 2, physical_start: 25, block_count: 1, write_id: [2; 32] }]);
        assert_eq!(physical_block(&result, 1), Some(11));
        assert_eq!(physical_block(&result, 2), Some(25));
        assert_eq!(physical_block(&result, 3), Some(13));
    }
    #[test]
    fn bitmap_expands_past_one_page() {
        let path = std::env::temp_dir().join(format!("uvfs-map-{}-{}.uv",
                                                     std::process::id(), std::time::SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));
        let fs = FileSystem::create(&path, "map test", Some("map test password"), EncryptionAlgorithm::Aes256Gcm).unwrap();
        {
            let mut state = fs.core.state.write().unwrap();
            let mut alloc = Allocator::new(&state.current.bitmap, state.previous.as_ref(), fs.core.disk.algorithm());
            // Model a large arena with a sparse host file.
            alloc.total = (PAGE_PAYLOAD as u64) * 8 + 1;
            let files = state.current.files.clone();
            let next_id = state.current.sb.next_file_id;
            commit(&fs.core, &mut state, files, next_id, alloc).unwrap();
            let (pages, bytes) = read_chain(&fs.core.disk, state.current.sb.allocation_root,
                                            state.current.sb.total_blocks, BITMAP_MAGIC, state.current.sb.snapshot_id, None).unwrap();
            assert!(pages.len() >= 2);
            assert_eq!(bytes, state.current.bitmap.bytes);
        }
        drop(fs);
        FileSystem::open(&path, Some("map test password")).unwrap();
        std::fs::remove_file(path).unwrap();
    }
    #[test]
    fn read_public_metadata_without_unlocking() -> io::Result<()> {
        for algorithm in [EncryptionAlgorithm::None, EncryptionAlgorithm::Aes256Gcm] {
            let path = std::env::temp_dir().join(format!("uvfs-header-{}-{}-{}.uv",
                                                         std::process::id(),
                                                         SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos(),
                                                         algorithm as u8));
            let expected = Header::create("UV library — public title", algorithm)?;
            // Only write the header. There are no superblocks or data to
            // decrypt, and no password has been used to create this file.
            let mut file = OpenOptions::new().write(true).create_new(true).open(&path)?;
            file.write_all(&expected.to_bytes()?)?;
            drop(file);
            let result = FileSystem::read_metadata(&path);
            std::fs::remove_file(&path)?;
            assert_eq!(result?, expected);
        }
        Ok(())
    }

    #[test]
    fn read_metadata_rejects_invalid_header() -> io::Result<()> {
        let path = std::env::temp_dir().join(format!("uvfs-invalid-header-{}-{}.uv",
                                                     std::process::id(),
                                                     SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));
        let mut file = OpenOptions::new().write(true).create_new(true).open(&path)?;
        file.write_all(&[0u8; HEADER_SIZE])?;
        drop(file);
        let result = FileSystem::read_metadata(&path);
        std::fs::remove_file(&path)?;
        assert_eq!(result.unwrap_err().kind(), ErrorKind::InvalidData);
        Ok(())
    }

    #[test]
    fn header_round_trip() {
        let header = Header::create("UV library", EncryptionAlgorithm::Aes256Gcm).unwrap();
        assert_eq!(Header::from_bytes(&header.to_bytes().unwrap()).unwrap(), header);
    }
}
