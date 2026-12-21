use std::io::{self, ErrorKind};

pub const MAGIC: &[u8; 4] = b"UVFS";
pub const VERSION: u16 = 1;
pub const HEADER_SIZE: usize = 4096;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header {
    pub version: u16,
    pub title: String,
}

impl Header {

    pub fn create(title: &str) -> Self {
        Self {
            version: VERSION,
            title: title.to_string(),
        }
    }

    pub fn to_bytes(&self) -> io::Result<[u8; HEADER_SIZE]> {
        let title = self.title.as_bytes();

        if title.len() > 255 {
            return Err(io::Error::new(ErrorKind::InvalidInput, "Title exceeds 255 bytes"));
        }

        let mut buffer = [0u8; HEADER_SIZE];

        buffer[0..4].copy_from_slice(MAGIC);
        buffer[4..6].copy_from_slice(&self.version.to_le_bytes());

        buffer[6] = title.len() as u8;

        buffer[7..7 + title.len()].copy_from_slice(title);

        Ok(buffer)
    }

    pub fn from_bytes(buffer: &[u8]) -> io::Result<Self> {
        if buffer.len() != HEADER_SIZE {
            return Err(io::Error::new(
                ErrorKind::InvalidData,
                "Invalid header size",
            ));
        }

        let magic: [u8; 4] = buffer[0..4]
            .try_into()
            .unwrap();

        if magic != *MAGIC {
            return Err(io::Error::new(ErrorKind::InvalidData, "Invalid magic bytes"));
        }

        let version = u16::from_le_bytes(
            buffer[4..6].try_into().unwrap()
        );

        if version != VERSION {
            return Err(io::Error::new(ErrorKind::Unsupported, "Unsupported filesystem version"));
        }

        let title_len = buffer[6] as usize;

        let title = String::from_utf8(
            buffer[7..7 + title_len].to_vec()
        ).map_err(|_| {
            io::Error::new(ErrorKind::InvalidData, "Invalid UTF-8 title")
        })?;

        Ok(Self {
            version,
            title,
        })
    }
}
