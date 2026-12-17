//! Loaders for the fixtures in `fixtures/` (see `fixtures/README.md`).
//!
//! Formats (lrup-backend-p3, p3 0.9.0-rc.2):
//! - monolithic: bincode 1 of `lrup_backend_p3::Certificate`, no magic;
//! - sharded: the magic `LRUPSHD2`, then bincode 1 of `ShardedCertificate`.
//!
//! Both decoders reject trailing bytes. Detection follows `starkunsat --verify`: a file that
//! starts with `LRUPSHD` but not with the exact magic is refused rather than read as monolithic.

use std::fmt;
use std::path::{Path, PathBuf};

use lrup_backend_p3::{Certificate, ShardedCertificate};
use lrup_core::VerifierInput;

/// The fixtures directory of this crate.
pub fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures")
}

/// The hole7 certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hole7 {
    /// `hole7.mono.cert`: one standard batch proof.
    Mono,
    /// `hole7.k2.cert`: 2 shards.
    K2,
    /// `hole7.k5.cert`: 5 shards (`--shard-caps 14,17,13`).
    K5,
}

impl Hole7 {
    pub const ALL: [Self; 3] = [Self::Mono, Self::K2, Self::K5];

    pub const fn file_name(self) -> &'static str {
        match self {
            Self::Mono => "hole7.mono.cert",
            Self::K2 => "hole7.k2.cert",
            Self::K5 => "hole7.k5.cert",
        }
    }

    /// Shards in the certificate (1 for the monolithic one).
    pub const fn num_shards(self) -> usize {
        match self {
            Self::Mono => 1,
            Self::K2 => 2,
            Self::K5 => 5,
        }
    }

    pub fn path(self) -> PathBuf {
        dir().join(self.file_name())
    }

    /// Read and decode this certificate.
    pub fn load(self) -> Result<LoadedCertificate, FixtureError> {
        load_certificate(&self.path())
    }
}

/// A decoded certificate.
pub enum LoadedCertificate {
    Mono(Box<Certificate>),
    Sharded(ShardedCertificate),
}

impl LoadedCertificate {
    /// The claimed last derived id (of the last shard, if sharded).
    pub fn id_end(&self) -> Option<u32> {
        match self {
            Self::Mono(c) => Some(c.id_end),
            Self::Sharded(c) => c.shards.last().map(|s| s.id_end),
        }
    }

    pub fn into_mono(self) -> Option<Certificate> {
        match self {
            Self::Mono(c) => Some(*c),
            Self::Sharded(_) => None,
        }
    }

    pub fn into_sharded(self) -> Option<ShardedCertificate> {
        match self {
            Self::Sharded(c) => Some(c),
            Self::Mono(_) => None,
        }
    }
}

#[derive(Debug)]
pub enum FixtureError {
    Io(PathBuf, std::io::Error),
    /// Starts with `LRUPSHD` but not with this verifier's magic.
    UnknownShardedVersion(PathBuf),
    /// The bincode decoder's message.
    Decode(PathBuf, String),
    NoShards(PathBuf),
}

impl fmt::Display for FixtureError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(p, e) => write!(f, "reading {}: {e}", p.display()),
            Self::UnknownShardedVersion(p) => write!(
                f,
                "{} is a truncated sharded certificate or one of another format version",
                p.display()
            ),
            Self::Decode(p, e) => write!(f, "decoding {}: {e}", p.display()),
            Self::NoShards(p) => write!(f, "{} has no shards", p.display()),
        }
    }
}

impl std::error::Error for FixtureError {}

/// Read and decode a monolithic or sharded certificate.
pub fn load_certificate(path: &Path) -> Result<LoadedCertificate, FixtureError> {
    let bytes = std::fs::read(path).map_err(|e| FixtureError::Io(path.to_owned(), e))?;
    if ShardedCertificate::is_sharded(&bytes) {
        let cert = ShardedCertificate::from_bytes(&bytes)
            .map_err(|e| FixtureError::Decode(path.to_owned(), e.to_string()))?;
        if cert.shards.is_empty() {
            return Err(FixtureError::NoShards(path.to_owned()));
        }
        Ok(LoadedCertificate::Sharded(cert))
    } else if bytes.starts_with(b"LRUPSHD") {
        Err(FixtureError::UnknownShardedVersion(path.to_owned()))
    } else {
        Certificate::from_bytes(&bytes)
            .map(|c| LoadedCertificate::Mono(Box::new(c)))
            .map_err(|e| FixtureError::Decode(path.to_owned(), e.to_string()))
    }
}

/// The text of `hole7.cnf`.
pub fn hole7_cnf() -> Result<String, FixtureError> {
    let path = dir().join("hole7.cnf");
    std::fs::read_to_string(&path).map_err(|e| FixtureError::Io(path, e))
}

/// `hole7.cnf` as verifier input, carrying the certificate's `id_end` claim (the CNF alone
/// cannot say where the refutation ends).
pub fn hole7_input(id_end: u32) -> Result<VerifierInput, FixtureError> {
    Ok(lrup_core::parse_dimacs(&hole7_cnf()?, id_end))
}
