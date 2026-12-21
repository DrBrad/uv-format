// Record encoding is selected explicitly by the immutable container header.
// AES-GCM authenticates every record; None stores raw 4096-byte blocks.
use aes_gcm::{Aes256Gcm, aead::{AeadInOut, KeyInit}};
use argon2::{Argon2, Algorithm, Params, Version};
use hkdf::Hkdf;
use rand::{rngs::SysRng, TryRng};
use sha2::{Digest, Sha256};
use std::io::{self, ErrorKind};
use zeroize::Zeroizing;

use crate::header::Header;
use crate::filesystem::BLOCK_SIZE;

pub(crate) const RECORD_SALT_SIZE: usize = 32;
pub(crate) const TAG_SIZE: usize = 16;
pub(crate) const RECORD_SIZE: usize = RECORD_SALT_SIZE + BLOCK_SIZE + TAG_SIZE;
pub(crate) type WriteId = [u8; 32];

/// Stable on-disk identifiers: never renumber or reuse an identifier.
#[repr(u8)]
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum EncryptionAlgorithm {
    None = 0x00,
    #[default]
    Aes256Gcm = 0x01,
}

impl TryFrom<u8> for EncryptionAlgorithm {
    type Error = io::Error;
    fn try_from(value: u8) -> io::Result<Self> {
        match value {
            0x00 => Ok(Self::None),
            0x01 => Ok(Self::Aes256Gcm),
            _ => Err(io::Error::new(ErrorKind::Unsupported, "Unsupported encryption algorithm")),
        }
    }
}

impl EncryptionAlgorithm {
    /// Physical size of one logical 4096-byte block in this mode.
    pub const fn record_size(self) -> usize {
        match self {
            Self::None => BLOCK_SIZE,
            Self::Aes256Gcm => RECORD_SIZE,
        }
    }

    pub const fn is_encrypted(self) -> bool {
        match self {
            Self::None => false,
            Self::Aes256Gcm => true,
        }
    }
}

pub(crate) fn random_bytes<const N: usize>() -> io::Result<[u8; N]> {
    let mut bytes = [0u8; N];
    SysRng.try_fill_bytes(&mut bytes)
        .map_err(|e| io::Error::other(format!("Secure random source failed: {e}")))?;
    Ok(bytes)
}

/// AAD distinguishes superblocks, metadata snapshots and data allocations.
/// Address binding is in Crypto::context, not in individual callers.
#[derive(Clone, Copy)]
pub(crate) enum RecordContext {
    Superblock,
    Metadata { snapshot: WriteId, kind: [u8; 4] },
    Data { allocation: WriteId, file: u64, logical: u64 },
}

pub(crate) struct Crypto {
    algorithm: EncryptionAlgorithm,
    master: Option<Zeroizing<[u8; 32]>>,
    header_hash: [u8; 32],
}

impl Crypto {
    pub(crate) fn derive(header: &Header, password: Option<&[u8]>) -> io::Result<Self> {
        let bytes = header.to_bytes()?;
        let password = match header.algorithm {
            EncryptionAlgorithm::None => {
                if password.is_some() {
                    return Err(io::Error::new(ErrorKind::InvalidInput,
                        "Unencrypted containers require None, not a password"));
                }
                return Ok(Self {
                    algorithm: header.algorithm, master: None, header_hash: [0; 32],
                });
            }
            EncryptionAlgorithm::Aes256Gcm => password.filter(|p| !p.is_empty())
                .ok_or_else(|| io::Error::new(ErrorKind::InvalidInput,
                    "AES-256-GCM requires a nonempty password"))?,
        };
        let params = Params::new(header.memory_kib, header.iterations, header.parallelism, Some(32))
            .map_err(|e| io::Error::other(format!("Invalid Argon2 parameters: {e}")))?;
        let mut master = Zeroizing::new([0u8; 32]);
        Argon2::new(Algorithm::Argon2id, Version::V0x13, params)
            .hash_password_into(password, &header.salt, &mut master[..])
            .map_err(|e| io::Error::other(format!("Argon2id derivation failed: {e}")))?;
        let mut header_hash = [0u8; 32];
        header_hash.copy_from_slice(&Sha256::digest(bytes));
        Ok(Self { algorithm: header.algorithm, master: Some(master), header_hash })
    }

    pub(crate) fn algorithm(&self) -> EncryptionAlgorithm { self.algorithm }

    fn context(&self, offset: u64, context: RecordContext) -> [u8; 89] {
        let mut aad = [0u8; 89];
        aad[..32].copy_from_slice(&self.header_hash);
        aad[32..40].copy_from_slice(&offset.to_le_bytes());
        match context {
            RecordContext::Superblock => aad[40] = 1,
            RecordContext::Metadata { snapshot, kind } => {
                aad[40] = 2;
                aad[41..73].copy_from_slice(&snapshot);
                aad[73..77].copy_from_slice(&kind);
            }
            RecordContext::Data { allocation, file, logical } => {
                aad[40] = 3;
                aad[41..73].copy_from_slice(&allocation);
                aad[73..81].copy_from_slice(&file.to_le_bytes());
                aad[81..89].copy_from_slice(&logical.to_le_bytes());
            }
        }
        aad
    }

    // A fresh 256-bit salt is generated for every encryption, even retrying
    // the same offset after a crash. HKDF derives a fresh key AND nonce.
    // The random-salt collision probability is negligible, not a guarantee.
    fn material(&self, salt: &[u8], aad: &[u8]) -> io::Result<Zeroizing<[u8; 44]>> {
        let master = self.master.as_ref()
            .ok_or_else(|| io::Error::other("Missing encryption key"))?;
        let hk = Hkdf::<Sha256>::new(Some(salt), &master[..]);
        let mut material = Zeroizing::new([0u8; 44]);
        hk.expand(aad, &mut material[..])
            .map_err(|_| io::Error::other("Record key derivation failed"))?;
        Ok(material)
    }

    pub(crate) fn encrypt(&self, offset: u64, context: RecordContext, plain: &[u8; BLOCK_SIZE])
        -> io::Result<Vec<u8>>
    {
        match self.algorithm {
            EncryptionAlgorithm::None => Ok(plain.to_vec()),
            EncryptionAlgorithm::Aes256Gcm => {
                let salt: [u8; RECORD_SALT_SIZE] = random_bytes()?;
                let aad = self.context(offset, context);
                let mut body = Zeroizing::new(Vec::with_capacity(BLOCK_SIZE + TAG_SIZE));
                body.extend_from_slice(plain);
                let material = self.material(&salt, &aad)?;
                let cipher = Aes256Gcm::new_from_slice(&material[..32])
                    .map_err(|_| io::Error::other("Invalid AES key"))?;
                let nonce_bytes: [u8; 12] = material[32..].try_into().unwrap();
                let nonce = nonce_bytes.into();
                cipher.encrypt_in_place(&nonce, &aad, &mut *body)
                    .map_err(|_| io::Error::other("Record encryption failed"))?;
                let mut record = vec![0u8; RECORD_SIZE];
                record[..RECORD_SALT_SIZE].copy_from_slice(&salt);
                record[RECORD_SALT_SIZE..].copy_from_slice(&body);
                Ok(record)
            }
        }
    }

    pub(crate) fn decrypt(&self, offset: u64, context: RecordContext, record: &[u8])
        -> io::Result<[u8; BLOCK_SIZE]>
    {
        if record.len() != self.algorithm.record_size() {
            return Err(io::Error::new(ErrorKind::InvalidData, "Incorrect physical record size"));
        }
        match self.algorithm {
            EncryptionAlgorithm::None => Ok(record.try_into().unwrap()),
            EncryptionAlgorithm::Aes256Gcm => {
                let aad = self.context(offset, context);
                let (salt, ciphertext) = record.split_at(RECORD_SALT_SIZE);
                let mut body = Zeroizing::new(ciphertext.to_vec());
                let material = self.material(salt, &aad)?;
                let cipher = Aes256Gcm::new_from_slice(&material[..32])
                    .map_err(|_| io::Error::other("Invalid AES key"))?;
                let nonce_bytes: [u8; 12] = material[32..].try_into().unwrap();
                let nonce = nonce_bytes.into();
                cipher.decrypt_in_place(&nonce, &aad, &mut *body)
                    .map_err(|_| io::Error::new(ErrorKind::InvalidData,
                        "Record authentication failed (wrong password or modified container)"))?;
                let mut plain = [0u8; BLOCK_SIZE];
                plain.copy_from_slice(&body);
                Ok(plain)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn none_copies_exactly_one_logical_block_without_key() {
        let header = Header::create("test", EncryptionAlgorithm::None).unwrap();
        let crypto = Crypto::derive(&header, None).unwrap();
        assert!(crypto.master.is_none());
        let plain = [12u8; BLOCK_SIZE];
        let bytes = crypto.encrypt(0, RecordContext::Superblock, &plain).unwrap();
        assert_eq!(bytes.as_slice(), plain.as_slice());
        assert_eq!(crypto.decrypt(0, RecordContext::Superblock, &bytes).unwrap(), plain);
        assert!(crypto.decrypt(0, RecordContext::Superblock, &bytes[..BLOCK_SIZE - 1]).is_err());
    }

    #[test]
    fn repeat_writes_use_fresh_material_and_bind_context() {
        let header = Header::create("test", EncryptionAlgorithm::Aes256Gcm).unwrap();
        let crypto = Crypto::derive(&header, Some(b"test password")).unwrap();
        let plain = [12u8; BLOCK_SIZE];
        let ctx = RecordContext::Data { allocation: [1; 32], file: 42, logical: 3 };
        let a = crypto.encrypt(4000, ctx, &plain).unwrap();
        let b = crypto.encrypt(4000, ctx, &plain).unwrap();
        assert_ne!(&a[..RECORD_SALT_SIZE], &b[..RECORD_SALT_SIZE]);
        assert_eq!(crypto.decrypt(4000, ctx, &a).unwrap(), plain);
        assert_eq!(crypto.decrypt(4000, ctx, &b).unwrap(), plain);
        assert!(crypto.decrypt(4001, ctx, &a).is_err());
        let rewritten = RecordContext::Data { allocation: [2; 32], file: 42, logical: 3 };
        assert!(crypto.decrypt(4000, rewritten, &a).is_err());
        assert!(crypto.decrypt(4000, RecordContext::Superblock, &a).is_err());
    }
}
