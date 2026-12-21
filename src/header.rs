use crate::encryption::{random_bytes, EncryptionAlgorithm};
use std::io::{self, ErrorKind, Read};
use std::path::Path;

pub const MAGIC: &[u8; 4] = b"UVFS";
pub const VERSION: u16 = 2;
pub const HEADER_SIZE: usize = 4096;
pub const SALT_SIZE: usize = 32;
pub const ARGON2_MEMORY_KIB: u32 = 64 * 1024;
pub const ARGON2_ITERATIONS: u32 = 3;
pub const ARGON2_PARALLELISM: u32 = 1;
const TITLE_START: usize = 8;
const SALT_START: usize = TITLE_START + 255;
const KDF_START: usize = SALT_START + SALT_SIZE;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    pub version: u16,
    pub algorithm: EncryptionAlgorithm,
    pub title: String,
    pub salt: [u8; SALT_SIZE],
    pub memory_kib: u32,
    pub iterations: u32,
    pub parallelism: u32,
}

impl Header {
    pub fn create(title: &str, algorithm: EncryptionAlgorithm) -> io::Result<Self> {
        let (salt, memory_kib, iterations, parallelism) = match algorithm {
            EncryptionAlgorithm::None => ([0; SALT_SIZE], 0, 0, 0),
            EncryptionAlgorithm::Aes256Gcm => (random_bytes()?, ARGON2_MEMORY_KIB,
                ARGON2_ITERATIONS, ARGON2_PARALLELISM),
        };
        let header = Self {
            version: VERSION, algorithm, title: title.to_owned(),
            salt, memory_kib, iterations, parallelism,
        };
        header.to_bytes()?;
        Ok(header)
    }

    fn validate(&self) -> io::Result<()> {
        if self.version != VERSION {
            return Err(io::Error::new(ErrorKind::Unsupported, "Unsupported UVFS version"));
        }
        if self.title.len() > 255 {
            return Err(io::Error::new(ErrorKind::InvalidInput, "Title exceeds 255 UTF-8 bytes"));
        }
        // Version 2 supports exactly this KDF profile. Reject other values
        // before allocating Argon2 memory; do not trust an unauthenticated header.
        match self.algorithm {
            EncryptionAlgorithm::None => {
                if self.salt != [0; SALT_SIZE] || self.memory_kib != 0
                    || self.iterations != 0 || self.parallelism != 0 {
                    return Err(io::Error::new(ErrorKind::InvalidData,
                        "Unencrypted header must have zero KDF fields"));
                }
            }
            EncryptionAlgorithm::Aes256Gcm => {
                if self.memory_kib != ARGON2_MEMORY_KIB || self.iterations != ARGON2_ITERATIONS
                    || self.parallelism != ARGON2_PARALLELISM {
                    return Err(io::Error::new(ErrorKind::Unsupported,
                        "Unsupported Argon2id parameters"));
                }
            }
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> io::Result<[u8; HEADER_SIZE]> {
        self.validate()?;
        let title = self.title.as_bytes();
        let mut buffer = [0u8; HEADER_SIZE];
        buffer[..4].copy_from_slice(MAGIC);
        buffer[4..6].copy_from_slice(&self.version.to_le_bytes());
        buffer[6] = self.algorithm as u8;
        buffer[7] = title.len() as u8;
        buffer[TITLE_START..TITLE_START + title.len()].copy_from_slice(title);
        buffer[SALT_START..KDF_START].copy_from_slice(&self.salt);
        buffer[KDF_START..KDF_START + 4].copy_from_slice(&self.memory_kib.to_le_bytes());
        buffer[KDF_START + 4..KDF_START + 8].copy_from_slice(&self.iterations.to_le_bytes());
        buffer[KDF_START + 8..KDF_START + 12].copy_from_slice(&self.parallelism.to_le_bytes());
        buffer[KDF_START + 12] = match self.algorithm {
            EncryptionAlgorithm::None => 0,
            EncryptionAlgorithm::Aes256Gcm => 0x13, // Argon2 v1.3
        };
        Ok(buffer)
    }

    pub fn from_bytes(buffer: &[u8]) -> io::Result<Self> {
        if buffer.len() != HEADER_SIZE || &buffer[..4] != MAGIC {
            return Err(io::Error::new(ErrorKind::InvalidData, "Invalid UVFS header"));
        }
        let version = u16::from_le_bytes(buffer[4..6].try_into().unwrap());
        if version != VERSION {
            return Err(io::Error::new(ErrorKind::Unsupported, "Unsupported UVFS version; v1 has a different on-disk format"));
        }
        let algorithm = EncryptionAlgorithm::try_from(buffer[6])?;
        let title_len = buffer[7] as usize;
        let title = String::from_utf8(buffer[TITLE_START..TITLE_START + title_len].to_vec())
            .map_err(|_| io::Error::new(ErrorKind::InvalidData, "Invalid UTF-8 title"))?;
        let header = Self {
            version, algorithm, title,
            salt: buffer[SALT_START..KDF_START].try_into().unwrap(),
            memory_kib: u32::from_le_bytes(buffer[KDF_START..KDF_START + 4].try_into().unwrap()),
            iterations: u32::from_le_bytes(buffer[KDF_START + 4..KDF_START + 8].try_into().unwrap()),
            parallelism: u32::from_le_bytes(buffer[KDF_START + 8..KDF_START + 12].try_into().unwrap()),
        };
        // Check KDF version and reserved bytes as well as the canonical layout.
        if header.to_bytes()?.as_slice() != buffer {
            return Err(io::Error::new(ErrorKind::InvalidData, "Noncanonical UVFS header"));
        }
        Ok(header)
    }

    /// Reads public information without a password. It is NOT authenticated
    /// until an encrypted container is successfully opened with the correct
    /// password. A None container's header is never authenticated.
    pub fn read(path: impl AsRef<Path>) -> io::Result<Self> {
        let mut file = std::fs::File::open(path)?;
        let mut bytes = [0u8; HEADER_SIZE];
        file.read_exact(&mut bytes)?;
        Self::from_bytes(&bytes)
    }

    pub async fn read_async(path: impl AsRef<Path>) -> io::Result<Self> {
        let path = path.as_ref().to_owned();
        crate::worker::run(move || Self::read(path)).await
    }
}
