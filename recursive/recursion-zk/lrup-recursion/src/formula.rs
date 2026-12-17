//! The `--zk` public statement: a salted hiding commitment to the formula, and `K`.
//!
//! # Statement ([`ZkStatement`], 7 base elements)
//!
//! In `--zk` mode the proof's public values are `formula_commitment ‖ K`, where
//!
//! ```text
//! formula_commitment = H(TAG ‖ VERSION ‖ formula_root (6) ‖ n ‖ salt (4))
//! ```
//!
//! - `H` is `MyHash` (lrup's Poseidon2 W12 padding-free sponge, rate 6, 6-element digest), the
//!   sponge the shard binding digests use, computed in circuit by the same gadget
//!   ([`crate::shard::hash_base_elements`]). The input has a fixed length (13 elements), so the
//!   padding-free sponge is unambiguous.
//! - `TAG ‖ VERSION` ([`COMMITMENT_TAG`], [`COMMITMENT_VERSION`]) separate this hash from every
//!   other use of the sponge.
//! - `formula_root` is shard 0's private-mode preprocessed commitment (lrup's
//!   `private_formula_commitment`: the formula's private T_input skeleton and T_range under one
//!   Merkle root), and `n` the input-clause count, both exactly the root circuit's verified
//!   outputs ([`crate::node::RootOutputs`]).
//! - `salt` is 4 uniformly random Goldilocks elements (~256 bits) from the operating system's
//!   generator ([`fresh_salt`]), drawn per proof. It is a private input of the wrap circuit.
//!
//! The wrap circuit ([`crate::outer_zk::WrapCircuit`]) computes the commitment from the targets of
//! the root statement it verifies, so the commitment is bound to the verified formula root and
//! `n`; it exports neither. Under the usual random-oracle view of Poseidon2 the commitment is
//! hiding (the salt has 256 bits of entropy) and binding (6-element digest, ~192-bit
//! collisions; lrup's preprocessed commitment is itself binding to the formula).
//!
//! # Opening ([`FormulaOpening`]): SECRET
//!
//! The prover also writes `<out>.fopen` ([`opening_path`]): a magic, a version, `n` and the salt.
//! With it and the CNF, anyone can check that the proof is about that CNF ([`check_formula`]);
//! without it the commitment reveals nothing about the formula beyond the public header's T_input
//! size bucket. **Whoever holds the opening and guesses the formula can confirm the guess: keep
//! it private** (it is written with mode 0600, never printed, and its `Debug` is redacted).
//!
//! # File layout of the opening (integers little-endian)
//!
//! | offset | size | field |
//! |---|---|---|
//! | 0 | 8 | magic [`OPENING_MAGIC`] (`LRUPFOPN`) |
//! | 8 | 2 | version, `u16` ([`OPENING_VERSION`]) |
//! | 10 | 4 | `n`, `u32` |
//! | 14 | 32 | salt: 4 canonical Goldilocks elements, `u64` each |
//!
//! The file is exactly [`OPENING_LEN`] bytes and decoded strictly.

use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

use lrup_air::input_private::{private_input_height, validate_clauses};
use lrup_air::range::RANGE_BITS;
use lrup_backend_p3::{MyHash, PrivateInputError, poseidon_perm, private_formula_commitment};
use lrup_core::VerifierInput;
use p3_circuit::{CircuitBuilder, CircuitBuilderError};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_recursion::Target;
use p3_symmetric::CryptographicHasher;
use rand::TryRng;
use rand::rngs::SysRng;

use crate::config::{DIGEST, EF, F, PERM};
use crate::proof_file::{FormatError, ProofFile, decode};
use crate::shard::hash_base_elements;

/// The commitment's domain tag: `"LRUPFCOM"` read as a little-endian `u64` (below the Goldilocks
/// order, so a canonical element).
pub const COMMITMENT_TAG: u64 = u64::from_le_bytes(*b"LRUPFCOM");
/// The commitment's version, hashed after the tag.
pub const COMMITMENT_VERSION: u64 = 1;
/// Salt elements.
pub const SALT_LEN: usize = 4;
/// Elements the commitment hashes: tag, version, `formula_root`, `n`, salt.
pub const COMMITMENT_INPUT_LEN: usize = 2 + DIGEST + 1 + SALT_LEN;

/// The commitment's salt: [`SALT_LEN`] Goldilocks elements.
pub type Salt = [F; SALT_LEN];

/// The `--zk` proof's public values, in Statement order (7 base elements): the salted formula
/// commitment (module docs) and `K`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkStatement {
    pub formula_commitment: [F; DIGEST],
    pub num_shards: u32,
}

impl ZkStatement {
    pub const LEN: usize = DIGEST + 1;

    pub fn to_statement(&self) -> Vec<F> {
        let mut out = self.formula_commitment.to_vec();
        out.push(F::from_u32(self.num_shards));
        out
    }

    /// Parse Statement values; `None` unless 7 elements with `K` below 2^32.
    pub fn from_statement(values: &[F]) -> Option<Self> {
        if values.len() != Self::LEN {
            return None;
        }
        Some(Self {
            formula_commitment: values[..DIGEST].try_into().unwrap(),
            num_shards: u32::try_from(values[DIGEST].as_canonical_u64()).ok()?,
        })
    }

    /// The commitment as `:`-separated 16-digit hex elements (what the CLI prints).
    pub fn commitment_hex(&self) -> String {
        self.formula_commitment
            .iter()
            .map(|e| format!("{:016x}", e.as_canonical_u64()))
            .collect::<Vec<_>>()
            .join(":")
    }
}

/// The hash input (module docs): tag, version, `formula_root`, `n`, salt.
pub fn commitment_input(formula_root: &[F; DIGEST], n: u32, salt: &Salt) -> Vec<F> {
    let mut v = Vec::with_capacity(COMMITMENT_INPUT_LEN);
    v.push(F::from_u64(COMMITMENT_TAG));
    v.push(F::from_u64(COMMITMENT_VERSION));
    v.extend(formula_root);
    v.push(F::from_u32(n));
    v.extend(salt);
    v
}

/// The formula commitment, natively (module docs): the mirror of
/// [`formula_commitment_circuit`].
pub fn formula_commitment(formula_root: &[F; DIGEST], n: u32, salt: &Salt) -> [F; DIGEST] {
    MyHash::new(poseidon_perm()).hash_iter(commitment_input(formula_root, n, salt))
}

/// The formula commitment in circuit over targets: `formula_root` (6 base targets), `n` and the
/// salt (4 base targets). The tag and version are constants. Every element enters the sponge
/// through coefficient-bound recomposition ([`hash_base_elements`]), so each must be a base
/// element. The digest targets are returned for export.
pub fn formula_commitment_circuit(
    b: &mut CircuitBuilder<EF>,
    formula_root: &[Target],
    n: Target,
    salt: &[Target],
) -> Result<[Target; DIGEST], CircuitBuilderError> {
    assert_eq!(formula_root.len(), DIGEST, "a formula root is one digest");
    assert_eq!(salt.len(), SALT_LEN, "the salt has SALT_LEN elements");
    let mut elements = Vec::with_capacity(COMMITMENT_INPUT_LEN);
    elements.push(b.define_const(EF::from(F::from_u64(COMMITMENT_TAG))));
    elements.push(b.define_const(EF::from(F::from_u64(COMMITMENT_VERSION))));
    elements.extend_from_slice(formula_root);
    elements.push(n);
    elements.extend_from_slice(salt);
    hash_base_elements(b, PERM.into(), &elements)
}

/// A fresh salt: [`SALT_LEN`] uniformly random Goldilocks elements from the operating system's
/// generator (`SysRng`), by rejection sampling of `u64`s below the field order.
pub fn fresh_salt() -> Result<Salt, FormulaError> {
    let mut rng = SysRng;
    let mut salt = [F::ZERO; SALT_LEN];
    for s in &mut salt {
        *s = loop {
            let v = rng
                .try_next_u64()
                .map_err(|e| FormulaError::Entropy(e.to_string()))?;
            if v < F::ORDER_U64 {
                break F::from_u64(v);
            }
        };
    }
    Ok(salt)
}

/// The opening file's first eight bytes.
pub const OPENING_MAGIC: [u8; 8] = *b"LRUPFOPN";
/// The opening format version.
pub const OPENING_VERSION: u16 = 1;
/// The opening file's length.
pub const OPENING_LEN: usize = 8 + 2 + 4 + 8 * SALT_LEN;

/// The secret opening of a `--zk` proof's formula commitment (module docs): `n` and the salt.
/// The formula root is recomputed from the CNF by whoever checks it. **Secret**: its `Debug`
/// prints nothing of it.
#[derive(Clone, PartialEq, Eq)]
pub struct FormulaOpening {
    pub n: u32,
    pub salt: Salt,
}

impl fmt::Debug for FormulaOpening {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("FormulaOpening { <secret> }")
    }
}

impl FormulaOpening {
    /// The commitment this opening opens for `formula_root`.
    pub fn commitment(&self, formula_root: &[F; DIGEST]) -> [F; DIGEST] {
        formula_commitment(formula_root, self.n, &self.salt)
    }

    /// The file bytes (module docs).
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(OPENING_LEN);
        out.extend(OPENING_MAGIC);
        out.extend(OPENING_VERSION.to_le_bytes());
        out.extend(self.n.to_le_bytes());
        for s in &self.salt {
            out.extend(s.as_canonical_u64().to_le_bytes());
        }
        debug_assert_eq!(out.len(), OPENING_LEN);
        out
    }

    /// Decode an opening file strictly: exact length, magic, version, canonical salt elements.
    pub fn decode(bytes: &[u8]) -> Result<Self, FormulaError> {
        let bad = |e: &str| Err(FormulaError::Opening(e.to_owned()));
        if bytes.len() != OPENING_LEN {
            return Err(FormulaError::Opening(format!(
                "{} bytes, an opening has {OPENING_LEN}",
                bytes.len()
            )));
        }
        if bytes[..8] != OPENING_MAGIC {
            return bad("not a formula opening (bad magic)");
        }
        let version = u16::from_le_bytes([bytes[8], bytes[9]]);
        if version != OPENING_VERSION {
            return Err(FormulaError::Opening(format!(
                "opening version {version} (this checker reads {OPENING_VERSION})"
            )));
        }
        let n = u32::from_le_bytes(bytes[10..14].try_into().unwrap());
        let mut salt = [F::ZERO; SALT_LEN];
        for (i, s) in salt.iter_mut().enumerate() {
            let at = 14 + 8 * i;
            let v = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
            if v >= F::ORDER_U64 {
                return bad("a salt element is not a canonical field element");
            }
            *s = F::from_u64(v);
        }
        Ok(Self { n, salt })
    }

    /// Write the opening to `path` atomically with mode 0600 (a 0600 temporary file next to it,
    /// `fsync`, `rename`). An existing file at `path` is replaced.
    pub fn write(&self, path: &Path) -> Result<(), FormulaError> {
        let io = |p: &Path| {
            let p = p.to_owned();
            move |e: io::Error| FormulaError::Io(format!("{}: {e}", p.display()))
        };
        let mut tmp = path.as_os_str().to_owned();
        tmp.push(".tmp");
        let tmp = PathBuf::from(tmp);
        let _ = fs::remove_file(&tmp);
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&tmp)
            .map_err(io(&tmp))?;
        f.write_all(&self.encode()).map_err(io(&tmp))?;
        f.sync_all().map_err(io(&tmp))?;
        drop(f);
        fs::rename(&tmp, path).map_err(io(path))?;
        if let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
            File::open(dir)
                .and_then(|d| d.sync_all())
                .map_err(io(dir))?;
        }
        Ok(())
    }

    /// Read and decode an opening file (at most [`OPENING_LEN`] + 1 bytes are read).
    pub fn read(path: &Path) -> Result<Self, FormulaError> {
        use std::io::Read;
        let io = |e: io::Error| FormulaError::Io(format!("{}: {e}", path.display()));
        let mut bytes = Vec::with_capacity(OPENING_LEN + 1);
        File::open(path)
            .map_err(io)?
            .take(OPENING_LEN as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(io)?;
        Self::decode(&bytes)
    }
}

/// Where the prover writes the opening of the proof at `proof_path`: `<proof_path>.fopen`.
pub fn opening_path(proof_path: &Path) -> PathBuf {
    let mut p = proof_path.as_os_str().to_owned();
    p.push(".fopen");
    PathBuf::from(p)
}

/// Why a formula commitment or opening was refused, or could not be made.
#[derive(Debug)]
pub enum FormulaError {
    Io(String),
    /// The OS generator failed while drawing a salt.
    Entropy(String),
    /// The opening file is malformed (its message).
    Opening(String),
    /// The proof file did not decode.
    Format(FormatError),
    /// The proof file is a SNARK: its formula is public, there is nothing to open.
    NotZk,
    /// The CNF is malformed or not numbered from 1 (its message).
    Cnf(String),
    /// The CNF cannot be laid out as a private T_input.
    PrivateInput(PrivateInputError),
    /// The opening's `n` is not the CNF's clause count.
    ClauseCount { cnf: usize, opening: u32 },
    /// The CNF needs a taller private T_input than the proof's header declares.
    InputHeight { needed_bits: usize, header_bits: usize },
    /// Recomputing shard 0's private commitment at the header's degree bits failed.
    Commitment(String),
    /// The CNF, `n` and salt hash to another commitment than the proof's.
    Mismatch,
}

impl fmt::Display for FormulaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "{e}"),
            Self::Entropy(e) => write!(f, "drawing the salt from the OS generator: {e}"),
            Self::Opening(e) => write!(f, "malformed formula opening: {e}"),
            Self::Format(e) => write!(f, "malformed proof file: {e}"),
            Self::NotZk => write!(
                f,
                "the proof file is a SNARK: its formula is public (verify it with the CNF)"
            ),
            Self::Cnf(e) => write!(f, "CNF: {e}"),
            Self::PrivateInput(e) => write!(f, "the CNF is not a private-mode formula: {e}"),
            Self::ClauseCount { cnf, opening } => write!(
                f,
                "the opening is for a formula of {opening} clauses; the CNF has {cnf}"
            ),
            Self::InputHeight {
                needed_bits,
                header_bits,
            } => write!(
                f,
                "the CNF needs a private T_input of 2^{needed_bits} rows; the proof's has \
                 2^{header_bits}: a different formula"
            ),
            Self::Commitment(e) => write!(f, "recomputing the formula commitment: {e}"),
            Self::Mismatch => write!(
                f,
                "the CNF with this opening does not hash to the proof's formula commitment: \
                 a different formula (or the opening of another proof)"
            ),
        }
    }
}

impl std::error::Error for FormulaError {}

impl From<FormatError> for FormulaError {
    fn from(e: FormatError) -> Self {
        Self::Format(e)
    }
}

impl From<PrivateInputError> for FormulaError {
    fn from(e: PrivateInputError) -> Self {
        Self::PrivateInput(e)
    }
}

/// Shard 0's private-mode preprocessed root of `clauses` (ids `1..=n`) at T_input degree bits
/// `input_degree_bits` and shard 0's line-table degree bits (lrup's `private_formula_commitment`;
/// the line tables carry no preprocessed column, so only their validity matters). Refuses a
/// formula whose private T_input does not fit `2^input_degree_bits` rows.
pub fn private_formula_root(
    clauses: &[Vec<i32>],
    input_degree_bits: usize,
    shard0_line_bits: [usize; 3],
) -> Result<[F; DIGEST], FormulaError> {
    crate::keys::check_input_degree_bits(input_degree_bits)
        .map_err(|e| FormulaError::Commitment(e.to_string()))?;
    let rows = validate_clauses(clauses)?;
    let needed = private_input_height(rows, None)?;
    let needed_bits = needed.trailing_zeros() as usize;
    if needed_bits > input_degree_bits {
        return Err(FormulaError::InputHeight {
            needed_bits,
            header_bits: input_degree_bits,
        });
    }
    let [d, h, c] = shard0_line_bits;
    let bits = [input_degree_bits, d, h, c, RANGE_BITS];
    let cap = private_formula_commitment(clauses, &bits)
        .map_err(|e| FormulaError::Commitment(e.to_string()))?;
    match cap.roots() {
        [root] => Ok(*root),
        roots => Err(FormulaError::Commitment(format!(
            "{} cap roots, not 1",
            roots.len()
        ))),
    }
}

/// What [`check_formula`] established.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormulaCheck {
    pub statement: ZkStatement,
    /// The CNF's clause count (the opening's `n`).
    pub n: usize,
}

/// Check that the `--zk` proof file `file_bytes` commits to the formula `cnf`, with the opening
/// `opening` (module docs): shard 0's private preprocessed root is recomputed from the CNF at the
/// header's degree bits ([`private_formula_root`]) and hashed with the opening's `n` (which must
/// be the CNF's clause count) and salt; the result must be the proof's `formula_commitment`.
///
/// This checks the opening only, **not the proof**: verify the proof with
/// [`crate::verify::verify_zk`] (which needs no CNF).
///
/// Cost: linear in the formula, unlike verifying. It recomputes the real commitment (the
/// skeleton at the header's T_input height and T_range's 2^20 rows, with their LDE and Merkle
/// tree), which is what a holder of the CNF checks. The CNF must list the clauses exactly as
/// the refutation did (same order, same literal order), numbered from 1.
pub fn check_formula(
    cnf: &VerifierInput,
    opening: &FormulaOpening,
    file_bytes: &[u8],
) -> Result<FormulaCheck, FormulaError> {
    let ProofFile::Zk {
        header, statement, ..
    } = decode(file_bytes)?
    else {
        return Err(FormulaError::NotZk);
    };
    let n = cnf.clauses.len();
    if n == 0 || cnf.id_start as usize != n + 1 {
        return Err(FormulaError::Cnf(format!(
            "{n} input clauses with first derived id {}: a formula numbered from 1 is needed",
            cnf.id_start
        )));
    }
    if u32::try_from(n).ok() != Some(opening.n) {
        return Err(FormulaError::ClauseCount {
            cnf: n,
            opening: opening.n,
        });
    }
    let s0 = header.tower.shard0;
    let root = private_formula_root(
        &cnf.clauses,
        header.input_degree_bits,
        [s0.derived, s0.hint, s0.conflict],
    )?;
    if opening.commitment(&root) != statement.formula_commitment {
        return Err(FormulaError::Mismatch);
    }
    Ok(FormulaCheck { statement, n })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root(seed: u64) -> [F; DIGEST] {
        core::array::from_fn(|i| F::from_u64(seed.wrapping_mul(0x9E37_79B9).wrapping_add(i as u64)))
    }

    /// The native commitment: deterministic; sensitive to every input (root, `n`, each salt
    /// element); domain-separated (not the plain sponge of the same elements without the tag,
    /// nor with another version); fresh salts differ and are canonical.
    #[test]
    fn commitment_mirror_is_salted_and_domain_separated() {
        let salt: Salt = core::array::from_fn(|i| F::from_u64(1000 + i as u64));
        let r = root(7);
        let c = formula_commitment(&r, 42, &salt);
        assert_eq!(c, formula_commitment(&r, 42, &salt));
        assert_eq!(c, FormulaOpening { n: 42, salt }.commitment(&r));
        assert_ne!(c, formula_commitment(&root(8), 42, &salt));
        assert_ne!(c, formula_commitment(&r, 43, &salt));
        for i in 0..SALT_LEN {
            let mut s = salt;
            s[i] += F::ONE;
            assert_ne!(c, formula_commitment(&r, 42, &s), "salt element {i}");
        }
        // Domain separation: the untagged and the other-version inputs hash elsewhere.
        let hash = |v: Vec<F>| MyHash::new(poseidon_perm()).hash_iter(v);
        let input = commitment_input(&r, 42, &salt);
        assert_eq!(input.len(), COMMITMENT_INPUT_LEN);
        assert_eq!(hash(input.clone()), c);
        assert_ne!(hash(input[2..].to_vec()), c);
        let mut other = input.clone();
        other[1] = F::from_u64(COMMITMENT_VERSION + 1);
        assert_ne!(hash(other), c);
        assert_eq!(F::from_u64(COMMITMENT_TAG).as_canonical_u64(), COMMITMENT_TAG);

        let (a, b) = (fresh_salt().unwrap(), fresh_salt().unwrap());
        assert_ne!(a, b, "two OS salts collide");
        assert_ne!(formula_commitment(&r, 42, &a), formula_commitment(&r, 42, &b));
    }

    /// The opening round-trips through its bytes and a 0600 file, its `Debug` is redacted, and
    /// malformed bytes are refused.
    #[test]
    fn opening_round_trip_and_rejections() {
        let o = FormulaOpening {
            n: 739_198,
            salt: fresh_salt().unwrap(),
        };
        let bytes = o.encode();
        assert_eq!(bytes.len(), OPENING_LEN);
        assert_eq!(FormulaOpening::decode(&bytes).unwrap(), o);
        assert_eq!(format!("{o:?}"), "FormulaOpening { <secret> }");

        let mut long = bytes.clone();
        long.push(0);
        assert!(FormulaOpening::decode(&long).is_err());
        assert!(FormulaOpening::decode(&bytes[..OPENING_LEN - 1]).is_err());
        let mut magic = bytes.clone();
        magic[0] ^= 1;
        assert!(FormulaOpening::decode(&magic).is_err());
        let mut version = bytes.clone();
        version[8] = 2;
        assert!(FormulaOpening::decode(&version).is_err());
        let mut salt = bytes.clone();
        salt[14..22].copy_from_slice(&F::ORDER_U64.to_le_bytes());
        assert!(FormulaOpening::decode(&salt).is_err());

        let dir = std::env::temp_dir().join(format!("lrr-fopen-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let proof = dir.join("out.proof");
        let path = opening_path(&proof);
        assert_eq!(path, dir.join("out.proof.fopen"));
        o.write(&path).unwrap();
        o.write(&path).unwrap(); // an existing opening is replaced
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        assert_eq!(FormulaOpening::read(&path).unwrap(), o);
        fs::remove_dir_all(&dir).unwrap();
    }

    /// The opening side (shard 0's private commitment recomputed from a CNF; no proving, one
    /// T_range commitment) accepts any nonzero literal, a variable index far above 2^20 included,
    /// binds it, and refuses a zero literal.
    #[test]
    fn private_root_accepts_large_variables() {
        let clauses = |big: i32| -> Vec<Vec<i32>> {
            vec![vec![1, -2], vec![2, big], vec![-1, 3], vec![-3_000_001]]
        };
        let bits = 4; // 7 literals + 1 pad row = 8 rows; 16 is room to spare.
        let root = |c: &[Vec<i32>]| private_formula_root(c, bits, [4, 4, 4]);
        let big = root(&clauses(3_000_001)).unwrap();
        assert_ne!(big, root(&clauses(3)).unwrap());
        assert_ne!(big, root(&clauses(-3_000_001)).unwrap());
        assert!(matches!(
            root(&clauses(0)),
            Err(FormulaError::PrivateInput(PrivateInputError::ZeroLiteral { id: 2 }))
        ));
        assert!(matches!(
            private_formula_root(&clauses(5), 2, [4, 4, 4]),
            Err(FormulaError::InputHeight { needed_bits: 3, header_bits: 2 })
        ));
    }

    #[test]
    fn zk_statement_round_trip() {
        let s = ZkStatement {
            formula_commitment: root(3),
            num_shards: 176,
        };
        let v = s.to_statement();
        assert_eq!(v.len(), ZkStatement::LEN);
        assert_eq!(ZkStatement::from_statement(&v), Some(s.clone()));
        assert_eq!(ZkStatement::from_statement(&v[1..]), None);
        let mut big = v;
        big[DIGEST] = F::from_u64(1 << 32);
        assert_eq!(ZkStatement::from_statement(&big), None);
        assert_eq!(s.commitment_hex().split(':').count(), DIGEST);
    }
}
