//! The output proof file: what `lrup-recursion --prove` writes and `--verify`
//! reads. Versioned, mode-tagged and strictly decoded.
//!
//! Two layouts, told apart by the version and mode tag: the SNARK file (version 1, tag
//! [`TAG_SNARK`]) and the ZK file (version 2, tag [`TAG_ZK`]; the
//! private-formula `--zk` output). A version-1 ZK file (the earlier public-formula wrap) is
//! refused ([`FormatError::LegacyZk`]), and so is any other (version, tag) pair.
//!
//! # SNARK layout (version 1; integers little-endian)
//!
//! | offset | size | field |
//! |---|---|---|
//! | 0 | 8 | magic [`MAGIC`] (`LRUPRECU`) |
//! | 8 | 2 | version, `u16` ([`VERSION`] = 1) |
//! | 10 | 1 | mode tag: [`TAG_SNARK`] (the aggregation root's proof) |
//! | 11 | 4 | header: `K`, `u32` |
//! | 15 | 3 | header: shard 0's line-indexed degree bits (derived, hint, conflict), `u8` each |
//! | 18 | 1 | header: `1` if the middle variant is present, else `0` |
//! | 19 | 3 | header: the middle variant's degree bits, as above; all zero when absent |
//! | 22 | 48 | statement: `formula_root`, 6 canonical Goldilocks elements, `u64` each |
//! | 70 | 4 | statement: `n`, `u32` |
//! | 74 | 4 | statement: `K`, `u32` |
//! | 78 | 8 | `L`, the proof's length in bytes, `u64` |
//! | 86 | `L` | the proof: bincode 1 (fixed-width integers, little-endian) of the fork's `BatchStarkProof` over [`D3Config`], with `stark_common` absent |
//!
//! The file ends exactly at `86 + L`.
//!
//! # ZK layout (version 2)
//!
//! | offset | size | field |
//! |---|---|---|
//! | 0 | 8 | magic [`MAGIC`] |
//! | 8 | 2 | version, `u16` ([`ZK_VERSION`] = 2) |
//! | 10 | 1 | mode tag: [`TAG_ZK`] (the outer hiding wrap) |
//! | 11 | 4 | header: `K`, `u32` |
//! | 15 | 3 | header: shard 0's line-indexed degree bits, as above |
//! | 18 | 1 | header: middle-variant presence flag, as above |
//! | 19 | 3 | header: the middle variant's degree bits, as above |
//! | 22 | 1 | header: T_input's degree bits (the private T_input's `log2` height), `u8` |
//! | 23 | 48 | statement: `formula_commitment`, 6 canonical Goldilocks elements, `u64` each |
//! | 71 | 4 | statement: `K`, `u32` |
//! | 75 | 8 | `L`, the proof's length in bytes, `u64` |
//! | 83 | `L` | the proof: bincode 1 of the fork's `BatchStarkProof` over [`ZkConfig`], with `stark_common` absent |
//!
//! The file ends exactly at `83 + L`. Neither the formula root nor `n` appears in a ZK file
//! ([`crate::formula`]): only the salted commitment, `K` and the header.
//!
//! The headers ([`TowerHeader`], [`ZkHeader`]) and statements ([`RootOutputs`],
//! [`ZkStatement`]) are untrusted: the verifier (`crate::verify`) derives the keys from the header
//! and checks the statement against the proof (and, for a SNARK, against the CNF). The tag
//! selects the layout and the verifying key; each mode has its own fixed key and proof type.
//!
//! # From the pipeline
//!
//! The streaming prover's `PipelineOutput` maps onto [`ProofFile`]
//! (`PipelineOutput::into_parts`); [`encode_snark`] and [`encode_zk`] write the two layouts
//! from borrowed parts.
//!
//! # Strict decoding
//!
//! [`decode`] refuses: a wrong magic, an unknown version or mode tag (or a pair the format does
//! not define), a malformed header (a presence flag other than 0/1, nonzero bits for an absent
//! variant), a non-canonical field element, a proof length other than the bytes remaining (so
//! truncation and trailing bytes both fail), a proof over [`MAX_PROOF_BYTES`], a proof whose
//! bincode does not parse in exactly `L` bytes, a proof carrying `stark_common` (legacy transport
//! metadata the verifier ignores; refused so that no byte of a file is ignored), and a proof that
//! does not re-encode to the same bytes. The bincode decoder is limited to `L` bytes, so a length
//! prefix inside the proof cannot make it allocate more than the input supports (serde also caps
//! each up-front reservation).

use std::fmt;

use bincode::Options;
use p3_circuit_prover::BatchStarkProof;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_uni_stark::StarkGenericConfig;

use crate::OutputMode;
use crate::config::{D3Config, DIGEST, F};
use crate::formula::ZkStatement;
use crate::keys::{LineDegreeBits, TowerHeader, ZkHeader};
use crate::node::RootOutputs;
use crate::outer_zk::{WrapProof, ZkConfig};

/// The file's first eight bytes.
pub const MAGIC: [u8; 8] = *b"LRUPRECU";
/// The SNARK layout's version.
pub const VERSION: u16 = 1;
/// The ZK (private-formula) layout's version. Version 1 with the ZK tag was the public-formula
/// wrap, no longer accepted.
pub const ZK_VERSION: u16 = 2;
/// Mode tag: the aggregation root's proof (default mode).
pub const TAG_SNARK: u8 = 1;
/// Mode tag: the outer hiding wrap (`--zk`).
pub const TAG_ZK: u8 = 2;
/// Bytes before the proof in a SNARK file.
pub const PREFIX_LEN: usize = 86;
/// Bytes before the proof in a ZK file.
pub const ZK_PREFIX_LEN: usize = 83;
/// Bytes that select the layout: magic, version, tag.
const SELECT_LEN: usize = 11;
/// The largest proof accepted (a root proof is about 1.5 MB, a wrap about 2 MB).
pub const MAX_PROOF_BYTES: usize = 64 << 20;
/// The largest file accepted (the longer prefix plus the largest proof).
pub const MAX_FILE_BYTES: usize = PREFIX_LEN + MAX_PROOF_BYTES;

/// The proof a mode outputs (the pipeline's output).
pub enum OutputProof {
    Snark(BatchStarkProof<D3Config>),
    Zk(WrapProof),
}

impl OutputProof {
    pub const fn mode(&self) -> OutputMode {
        match self {
            Self::Snark(_) => OutputMode::Snark,
            Self::Zk(_) => OutputMode::Zk,
        }
    }
}

impl fmt::Debug for OutputProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "OutputProof::{:?}", self.mode())
    }
}

/// A decoded proof file. Nothing in it is trusted until `crate::verify` accepts it.
pub enum ProofFile {
    /// The aggregation root's proof of the public formula's statement.
    Snark {
        header: TowerHeader,
        statement: RootOutputs,
        proof: BatchStarkProof<D3Config>,
    },
    /// The hiding wrap's proof of the private formula's statement.
    Zk {
        header: ZkHeader,
        statement: ZkStatement,
        proof: WrapProof,
    },
}

impl fmt::Debug for ProofFile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Snark {
                header, statement, ..
            } => f
                .debug_struct("ProofFile::Snark")
                .field("header", header)
                .field("statement", statement)
                .finish_non_exhaustive(),
            Self::Zk {
                header, statement, ..
            } => f
                .debug_struct("ProofFile::Zk")
                .field("header", header)
                .field("statement", statement)
                .finish_non_exhaustive(),
        }
    }
}

impl ProofFile {
    /// The mode the tag names (the proof's type is the tag's).
    pub const fn mode(&self) -> OutputMode {
        match self {
            Self::Snark { .. } => OutputMode::Snark,
            Self::Zk { .. } => OutputMode::Zk,
        }
    }

    /// The tree header (`K` and the line-indexed degree bits), in either layout.
    pub const fn tower_header(&self) -> &TowerHeader {
        match self {
            Self::Snark { header, .. } => header,
            Self::Zk { header, .. } => &header.tower,
        }
    }

    /// Re-encode (the exact bytes [`decode`] accepted).
    pub fn encode(&self) -> Result<Vec<u8>, FormatError> {
        match self {
            Self::Snark {
                header,
                statement,
                proof,
            } => encode_snark(header, statement, proof),
            Self::Zk {
                header,
                statement,
                proof,
            } => encode_zk(header, statement, proof),
        }
    }
}

/// Why a file could not be encoded or decoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FormatError {
    /// The file ends before its fixed prefix does.
    Truncated {
        len: usize,
    },
    BadMagic,
    UnsupportedVersion(u16),
    UnknownMode(u8),
    /// A version-1 ZK file: the earlier public-formula `--zk` layout, no longer accepted.
    LegacyZk,
    /// The middle variant's presence flag is not 0 or 1.
    BadPresenceFlag(u8),
    /// The middle variant is absent but its degree bits are not zero.
    AbsentVariantBits,
    /// A statement element (`formula_root` or `formula_commitment`) is not a canonical
    /// Goldilocks element.
    NonCanonical {
        slot: usize,
    },
    /// The declared proof length differs from the bytes after the prefix.
    ProofLength {
        declared: u64,
        remaining: usize,
    },
    /// The proof (or file) exceeds [`MAX_PROOF_BYTES`] ([`MAX_FILE_BYTES`]).
    TooLarge {
        len: u64,
    },
    /// The proof's bincode did not parse in exactly its declared length (the decoder's
    /// message).
    Proof(String),
    /// The proof carries `stark_common`.
    StarkCommonPresent,
    /// The proof parsed but does not re-encode to the same bytes.
    NonCanonicalProof,
    /// A value does not fit the format (encoding only).
    Unrepresentable(String),
}

impl fmt::Display for FormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Truncated { len } => write!(
                f,
                "the file has {len} bytes, fewer than its fixed prefix"
            ),
            Self::BadMagic => write!(f, "not an lrup-recursion proof file (bad magic)"),
            Self::UnsupportedVersion(v) => write!(
                f,
                "format version {v} (this verifier reads {VERSION} for SNARK files and \
                 {ZK_VERSION} for ZK files)"
            ),
            Self::UnknownMode(t) => write!(f, "unknown mode tag {t}"),
            Self::LegacyZk => write!(
                f,
                "a version-{VERSION} ZK file: the earlier --zk format, which published the \
                 formula root and n; it is no longer accepted (re-prove with --zk)"
            ),
            Self::BadPresenceFlag(b) => write!(f, "middle-variant presence flag {b}"),
            Self::AbsentVariantBits => {
                write!(f, "nonzero degree bits for an absent middle variant")
            }
            Self::NonCanonical { slot } => {
                write!(f, "statement element {slot} is not a canonical field element")
            }
            Self::ProofLength {
                declared,
                remaining,
            } => write!(
                f,
                "the proof is declared {declared} bytes, {remaining} remain"
            ),
            Self::TooLarge { len } => write!(f, "{len} bytes exceed the format's limit"),
            Self::Proof(e) => write!(f, "proof: {e}"),
            Self::StarkCommonPresent => write!(f, "the proof carries stark_common"),
            Self::NonCanonicalProof => write!(f, "the proof's encoding is not canonical"),
            Self::Unrepresentable(e) => write!(f, "cannot encode: {e}"),
        }
    }
}

impl std::error::Error for FormatError {}

/// bincode 1 exactly as lrup encodes certificates (fixed-width integers, little-endian),
/// rejecting trailing bytes and reading at most `limit` bytes.
fn bincode_options(limit: u64) -> impl Options {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_little_endian()
        .with_limit(limit)
        .reject_trailing_bytes()
}

/// The proof's bytes: every field of `BatchStarkProof` in declaration order, with
/// `stark_common` written as absent (`None`). bincode writes a struct as its fields in order, so
/// this is the struct's own encoding with `stark_common` cleared (`tests/verify.rs` checks
/// this against the derived `Serialize`).
fn proof_bytes<SC: StarkGenericConfig>(proof: &BatchStarkProof<SC>) -> Result<Vec<u8>, String> {
    let BatchStarkProof {
        proof,
        table_packing,
        rows,
        alu_variant,
        ext_degree,
        w_binomial,
        alu_quintic_trinomial,
        non_primitives,
        stark_common: _,
    } = proof;
    let wire = (
        proof,
        table_packing,
        rows,
        alu_variant,
        ext_degree,
        w_binomial,
        alu_quintic_trinomial,
        non_primitives,
        None::<()>,
    );
    bincode_options(MAX_PROOF_BYTES as u64)
        .serialize(&wire)
        .map_err(|e| e.to_string())
}

fn unrepresentable(what: &str) -> FormatError {
    FormatError::Unrepresentable(what.to_owned())
}

fn byte(v: usize, what: &str) -> Result<u8, FormatError> {
    u8::try_from(v).map_err(|_| unrepresentable(what))
}

/// Magic, version, tag and the tree header (offsets 0..22 of both layouts).
fn write_head(
    out: &mut Vec<u8>,
    version: u16,
    tag: u8,
    header: &TowerHeader,
) -> Result<(), FormatError> {
    let k = u32::try_from(header.num_shards).map_err(|_| unrepresentable("K over u32"))?;
    let bits = |b: &LineDegreeBits| -> Result<[u8; 3], FormatError> {
        let what = "degree bits over u8";
        Ok([byte(b.derived, what)?, byte(b.hint, what)?, byte(b.conflict, what)?])
    };
    out.extend(MAGIC);
    out.extend(version.to_le_bytes());
    out.push(tag);
    out.extend(k.to_le_bytes());
    out.extend(bits(&header.shard0)?);
    match &header.middle {
        Some(m) => {
            out.push(1);
            out.extend(bits(m)?);
        }
        None => out.extend([0; 4]),
    }
    Ok(())
}

fn write_digest(out: &mut Vec<u8>, digest: &[F; DIGEST]) {
    for e in digest {
        out.extend(e.as_canonical_u64().to_le_bytes());
    }
}

/// Encode a SNARK file (module docs): the pipeline's header, the root's statement and its
/// proof. `stark_common` is never written.
pub fn encode_snark(
    header: &TowerHeader,
    statement: &RootOutputs,
    proof: &BatchStarkProof<D3Config>,
) -> Result<Vec<u8>, FormatError> {
    let body = proof_bytes(proof).map_err(FormatError::Unrepresentable)?;
    let mut out = Vec::with_capacity(PREFIX_LEN + body.len());
    write_head(&mut out, VERSION, TAG_SNARK, header)?;
    write_digest(&mut out, &statement.formula_root);
    out.extend(statement.n.to_le_bytes());
    out.extend(statement.num_shards.to_le_bytes());
    out.extend((body.len() as u64).to_le_bytes());
    debug_assert_eq!(out.len(), PREFIX_LEN);
    out.extend(body);
    Ok(out)
}

/// Encode a ZK file (module docs): the ZK header (tree header and T_input's degree bits), the
/// wrap's statement (formula commitment, `K`) and the wrap proof. Nothing else.
pub fn encode_zk(
    header: &ZkHeader,
    statement: &ZkStatement,
    proof: &WrapProof,
) -> Result<Vec<u8>, FormatError> {
    let body = proof_bytes(proof).map_err(FormatError::Unrepresentable)?;
    let mut out = zk_prefix(header, statement, body.len())?;
    out.extend(body);
    Ok(out)
}

/// The ZK layout's prefix for a proof of `body_len` bytes.
fn zk_prefix(
    header: &ZkHeader,
    statement: &ZkStatement,
    body_len: usize,
) -> Result<Vec<u8>, FormatError> {
    let mut out = Vec::with_capacity(ZK_PREFIX_LEN + body_len);
    write_head(&mut out, ZK_VERSION, TAG_ZK, &header.tower)?;
    out.push(byte(header.input_degree_bits, "T_input degree bits over u8")?);
    write_digest(&mut out, &statement.formula_commitment);
    out.extend(statement.num_shards.to_le_bytes());
    out.extend((body_len as u64).to_le_bytes());
    debug_assert_eq!(out.len(), ZK_PREFIX_LEN);
    Ok(out)
}

/// A cursor over a fixed prefix (its length is checked before any read).
struct Prefix<'a>(&'a [u8]);

impl Prefix<'_> {
    fn take<const N: usize>(&mut self) -> [u8; N] {
        let (head, rest) = self.0.split_at(N);
        self.0 = rest;
        head.try_into().unwrap()
    }
    fn u8(&mut self) -> u8 {
        self.take::<1>()[0]
    }
    fn u16(&mut self) -> u16 {
        u16::from_le_bytes(self.take())
    }
    fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.take())
    }
    fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.take())
    }
    fn bits(&mut self) -> LineDegreeBits {
        let [derived, hint, conflict] = self.take::<3>().map(usize::from);
        LineDegreeBits {
            derived,
            hint,
            conflict,
        }
    }
    /// The tree header (offsets 11..22).
    fn tower_header(&mut self) -> Result<TowerHeader, FormatError> {
        let num_shards = self.u32() as usize;
        let shard0 = self.bits();
        let present = self.u8();
        let middle_bits = self.bits();
        let middle = match present {
            0 if middle_bits
                == (LineDegreeBits {
                    derived: 0,
                    hint: 0,
                    conflict: 0,
                }) =>
            {
                None
            }
            0 => return Err(FormatError::AbsentVariantBits),
            1 => Some(middle_bits),
            b => return Err(FormatError::BadPresenceFlag(b)),
        };
        Ok(TowerHeader {
            num_shards,
            shard0,
            middle,
        })
    }
    /// Six canonical elements; `first_slot` numbers them in errors.
    fn digest(&mut self, first_slot: usize) -> Result<[F; DIGEST], FormatError> {
        let mut digest = [F::ZERO; DIGEST];
        for (i, e) in digest.iter_mut().enumerate() {
            let v = self.u64();
            if v >= F::ORDER_U64 {
                return Err(FormatError::NonCanonical {
                    slot: first_slot + i,
                });
            }
            *e = F::from_u64(v);
        }
        Ok(digest)
    }
    /// The declared proof length, checked against the bytes after the prefix.
    fn proof_len(&mut self, body: &[u8]) -> Result<(), FormatError> {
        let declared = self.u64();
        debug_assert!(self.0.is_empty());
        if declared > MAX_PROOF_BYTES as u64 {
            return Err(FormatError::TooLarge { len: declared });
        }
        if declared != body.len() as u64 {
            return Err(FormatError::ProofLength {
                declared,
                remaining: body.len(),
            });
        }
        Ok(())
    }
}

/// Decode `bytes` as a proof file, strictly (module docs). This parses only; it verifies nothing.
pub fn decode(bytes: &[u8]) -> Result<ProofFile, FormatError> {
    let selects_zk = bytes.len() >= SELECT_LEN
        && bytes[..8] == MAGIC
        && u16::from_le_bytes([bytes[8], bytes[9]]) == ZK_VERSION
        && bytes[10] == TAG_ZK;
    if selects_zk {
        decode_zk(bytes)
    } else {
        decode_snark(bytes)
    }
}

/// The SNARK layout (version 1); a version-1 ZK tag is
/// [`FormatError::LegacyZk`].
fn decode_snark(bytes: &[u8]) -> Result<ProofFile, FormatError> {
    if bytes.len() < PREFIX_LEN {
        // A truncated magic is still reported as truncation only if it is a prefix of ours.
        if !MAGIC.starts_with(&bytes[..bytes.len().min(MAGIC.len())]) {
            return Err(FormatError::BadMagic);
        }
        return Err(FormatError::Truncated { len: bytes.len() });
    }
    if bytes.len() > MAX_FILE_BYTES {
        return Err(FormatError::TooLarge {
            len: bytes.len() as u64,
        });
    }
    let (prefix, body) = bytes.split_at(PREFIX_LEN);
    let mut r = Prefix(prefix);
    if r.take::<8>() != MAGIC {
        return Err(FormatError::BadMagic);
    }
    let version = r.u16();
    if version != VERSION {
        return Err(FormatError::UnsupportedVersion(version));
    }
    match r.u8() {
        TAG_SNARK => {}
        TAG_ZK => return Err(FormatError::LegacyZk),
        tag => return Err(FormatError::UnknownMode(tag)),
    }
    let header = r.tower_header()?;
    let formula_root = r.digest(0)?;
    let statement = RootOutputs {
        formula_root,
        n: r.u32(),
        num_shards: r.u32(),
    };
    r.proof_len(body)?;
    Ok(ProofFile::Snark {
        header,
        statement,
        proof: decode_proof::<D3Config>(body)?,
    })
}

/// The ZK layout (magic, version 2 and the ZK tag already read).
fn decode_zk(bytes: &[u8]) -> Result<ProofFile, FormatError> {
    let (header, statement, body) = zk_parts(bytes)?;
    Ok(ProofFile::Zk {
        header,
        statement,
        proof: decode_proof::<ZkConfig>(body)?,
    })
}

/// A ZK file's header, statement and proof bytes, everything but the proof checked.
fn zk_parts(bytes: &[u8]) -> Result<(ZkHeader, ZkStatement, &[u8]), FormatError> {
    if bytes.len() < ZK_PREFIX_LEN {
        return Err(FormatError::Truncated { len: bytes.len() });
    }
    if bytes.len() > MAX_FILE_BYTES {
        return Err(FormatError::TooLarge {
            len: bytes.len() as u64,
        });
    }
    let (prefix, body) = bytes.split_at(ZK_PREFIX_LEN);
    let mut r = Prefix(&prefix[SELECT_LEN..]);
    let tower = r.tower_header()?;
    let input_degree_bits = usize::from(r.u8());
    let formula_commitment = r.digest(0)?;
    let statement = ZkStatement {
        formula_commitment,
        num_shards: r.u32(),
    };
    r.proof_len(body)?;
    let header = ZkHeader {
        tower,
        input_degree_bits,
    };
    Ok((header, statement, body))
}

fn decode_proof<SC: StarkGenericConfig>(body: &[u8]) -> Result<BatchStarkProof<SC>, FormatError> {
    let proof: BatchStarkProof<SC> = bincode_options(body.len() as u64)
        .deserialize(body)
        .map_err(|e| FormatError::Proof(e.to_string()))?;
    if proof.stark_common.preprocessed.is_some() || !proof.stark_common.lookups.is_empty() {
        return Err(FormatError::StarkCommonPresent);
    }
    if proof_bytes(&proof).as_deref() != Ok(body) {
        return Err(FormatError::NonCanonicalProof);
    }
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header() -> ZkHeader {
        ZkHeader {
            tower: TowerHeader {
                num_shards: 176,
                shard0: LineDegreeBits {
                    derived: 20,
                    hint: 24,
                    conflict: 18,
                },
                middle: Some(LineDegreeBits {
                    derived: 20,
                    hint: 24,
                    conflict: 18,
                }),
            },
            input_degree_bits: 21,
        }
    }

    fn statement() -> ZkStatement {
        ZkStatement {
            formula_commitment: core::array::from_fn(|i| F::from_u64(0xABCD_0000 + i as u64)),
            num_shards: 176,
        }
    }

    /// A ZK prefix and a body of `body` bytes (not a proof).
    fn zk_file(h: &ZkHeader, s: &ZkStatement, body: &[u8]) -> Vec<u8> {
        let mut f = zk_prefix(h, s, body.len()).unwrap();
        f.extend(body);
        f
    }

    /// The ZK layout's prefix round-trips (header with and without the middle variant, T_input
    /// bits, commitment, K); every malformed prefix is refused before the proof is read, and a
    /// body that is not a wrap proof is refused by the proof decoder. Nothing of `formula_root`
    /// or `n` has a place in the layout: it is exactly 83 bytes before the proof.
    #[test]
    fn zk_layout_round_trip_and_rejections() {
        let (h, s) = (header(), statement());
        let body = [7u8; 40];
        let file = zk_file(&h, &s, &body);
        assert_eq!(file.len(), ZK_PREFIX_LEN + body.len());
        assert_eq!(zk_parts(&file).unwrap(), (h, s.clone(), &body[..]));
        let mut single = h;
        single.tower.num_shards = 1;
        single.tower.middle = None;
        let f1 = zk_file(&single, &s, &[]);
        assert_eq!(zk_parts(&f1).unwrap().0, single);

        // The layout is selected by version 2 and the ZK tag; the body is no proof.
        assert!(matches!(decode(&file), Err(FormatError::Proof(_))));

        let edited = |at: usize, b: &[u8]| {
            let mut f = file.clone();
            f[at..at + b.len()].copy_from_slice(b);
            f
        };
        // Truncated within the ZK prefix, or a declared length that disagrees.
        for cut in [SELECT_LEN, 22, ZK_PREFIX_LEN - 1] {
            assert_eq!(
                decode(&file[..cut]).err(),
                Some(FormatError::Truncated { len: cut })
            );
        }
        assert!(matches!(
            decode(&file[..file.len() - 1]),
            Err(FormatError::ProofLength { .. })
        ));
        let mut longer = file.clone();
        longer.push(0);
        assert!(matches!(
            decode(&longer),
            Err(FormatError::ProofLength { .. })
        ));
        assert!(matches!(
            decode(&edited(75, &u64::MAX.to_le_bytes())),
            Err(FormatError::TooLarge { .. })
        ));
        // Header and statement fields.
        assert_eq!(
            decode(&edited(18, &[2])).err(),
            Some(FormatError::BadPresenceFlag(2))
        );
        let absent = zk_file(&single, &s, &body);
        let mut bits = absent.clone();
        bits[19] = 1;
        assert_eq!(decode(&bits).err(), Some(FormatError::AbsentVariantBits));
        assert_eq!(
            decode(&edited(23 + 8 * 3, &F::ORDER_U64.to_le_bytes())).err(),
            Some(FormatError::NonCanonical { slot: 3 })
        );
        // The earlier (version 1) ZK layout, an unknown version, an unknown tag, a bad magic.
        assert_eq!(
            decode(&edited(8, &VERSION.to_le_bytes())).err(),
            Some(FormatError::LegacyZk)
        );
        assert_eq!(
            decode(&edited(8, &3u16.to_le_bytes())).err(),
            Some(FormatError::UnsupportedVersion(3))
        );
        assert_eq!(
            decode(&edited(10, &[TAG_SNARK])).err(),
            Some(FormatError::UnsupportedVersion(ZK_VERSION))
        );
        assert_eq!(
            decode(&edited(10, &[9])).err(),
            Some(FormatError::UnsupportedVersion(ZK_VERSION))
        );
        assert_eq!(decode(&edited(0, b"X")).err(), Some(FormatError::BadMagic));

        // Encoding refuses what the layout cannot hold.
        let mut wide = h;
        wide.input_degree_bits = 256;
        assert!(matches!(
            zk_prefix(&wide, &s, 0),
            Err(FormatError::Unrepresentable(_))
        ));
    }

    /// The SNARK layout's prefix handling is unaffected by the ZK layout: version 1 with the SNARK
    /// tag, the same truncation and selection errors.
    #[test]
    fn snark_layout_selection_unchanged() {
        let mut f = Vec::new();
        write_head(&mut f, VERSION, TAG_SNARK, &header().tower).unwrap();
        write_digest(&mut f, &statement().formula_commitment);
        f.extend(5u32.to_le_bytes());
        f.extend(176u32.to_le_bytes());
        f.extend(3u64.to_le_bytes());
        assert_eq!(f.len(), PREFIX_LEN);
        f.extend([1, 2, 3]);
        assert!(matches!(decode(&f), Err(FormatError::Proof(_))));
        assert_eq!(
            decode(&f[..PREFIX_LEN - 1]).err(),
            Some(FormatError::Truncated {
                len: PREFIX_LEN - 1
            })
        );
        assert_eq!(decode(b"LRUP").err(), Some(FormatError::Truncated { len: 4 }));
        assert_eq!(decode(b"nope").err(), Some(FormatError::BadMagic));
        let mut v2 = f.clone();
        v2[8..10].copy_from_slice(&ZK_VERSION.to_le_bytes());
        assert_eq!(
            decode(&v2).err(),
            Some(FormatError::UnsupportedVersion(ZK_VERSION))
        );
        let mut tag = f.clone();
        tag[10] = 7;
        assert_eq!(decode(&tag).err(), Some(FormatError::UnknownMode(7)));
    }
}
