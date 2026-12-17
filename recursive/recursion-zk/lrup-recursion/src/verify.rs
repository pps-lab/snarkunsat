//! The native outer verifier: check a proof file ([`crate::proof_file`]), a SNARK
//! against a CNF, a `--zk` proof without one.
//!
//! # SNARK steps ([`verify_with`])
//!
//! 1. Decode the file strictly ([`decode`]).
//! 2. With `require_zk`, refuse a SNARK (a caller who needs hiding is never handed a non-hiding
//!    proof); refuse a ZK file in any case (it is verified without a CNF, [`verify_zk`]).
//! 3. Check the statement against the CNF and the header, cheapest first:
//!    - `n` equals the CNF's input-clause count (`id_start - 1`, as the root computes it);
//!    - the statement's `K` equals the header's;
//!    - `formula_root` equals the formula commitment recomputed from the CNF: shard 0's
//!      preprocessed commitment (T_input at the CNF's minimum height, T_range), computed by
//!      lrup's own verifier code ([`lrup_backend_p3::formula_commitment`]) at shard 0's degree
//!      bits (T_input's from the CNF, the line tables' from the header).
//! 4. Derive the verifying keys from the header and the CNF's T_input height
//!    ([`KeyTower::derive`]; the header is validated there before any circuit is built).
//! 5. Verify the root proof against exactly the statement's public values (formula root ‖ n ‖ K).
//!
//! Only then is the statement accepted: a proof that the sharded certificate of the CNF whose
//! commitment is `formula_root` verifies, with `n` input clauses and `K` shards.
//!
//! # ZK steps ([`verify_zk_with`]; no CNF)
//!
//! 1. Decode the file strictly; refuse anything but a ZK file ([`VerifyError::NotZk`]).
//! 2. The statement's `K` equals the header's.
//! 3. Derive every key from the ZK header alone ([`KeyTower::derive_in`] in the private formula
//!    mode, T_input's degree bits from the header; then the wrap's key, [`WrapVerifier`]).
//! 4. Verify the wrap proof against exactly `formula_commitment ‖ K` ([`ZkStatement`]).
//!
//! Accepting means: **the formula committed in `formula_commitment` is UNSAT**, refuted by a
//! sharded lrup certificate of `K` shards (private formula mode: shard 0's T_input is a
//! well-formed CNF with ids `1..=n`, nonempty clauses and nonzero literals, the derived ids
//! start at `n + 1`). Which formula that is, only the holder of the opening can show
//! ([`crate::formula::check_formula`]). A ZK file never verifies under SNARK keys or the reverse:
//! the layouts, proof types, statements and key towers all differ.
//!
//! The recursion layers' FRI parameters are not in the file: the verifier uses its own
//! ([`VerifyParams`]), and a proof made under others fails (its keys differ).

use std::fmt;
use std::path::Path;
use std::time::{Duration, Instant};

use lrup_air::range::RANGE_BITS;
use lrup_core::VerifierInput;

use p3_circuit_prover::BatchStarkProof;

use crate::config::{D3Config, FriParams};
use crate::formula::ZkStatement;
use crate::keys::{KeyError, KeyTower, Retain, TowerHeader, ZkHeader, formula_input_degree_bits};
use crate::node::{ChildKey, RootOutputs};
use crate::outer_zk::{OuterZkConfig, WrapError, WrapProof, WrapVerifier};
use crate::proof_file::{FormatError, MAX_FILE_BYTES, ProofFile, decode};
use crate::{FormulaMode, OutputMode};

/// The parameters a verifier fixes (they are not read from the file).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyParams {
    /// The recursion layers' FRI parameters (leaf, node, root).
    pub layer: FriParams,
    /// The outer wrap's hiding config.
    pub outer: OuterZkConfig,
}

impl VerifyParams {
    /// The production parameters: [`FriParams::RECURSION_PROVISIONAL`] (2/175/22, the chosen
    /// recursion blowup) and [`OuterZkConfig::PRODUCTION`].
    pub const PRODUCTION: Self = Self {
        layer: FriParams::RECURSION_PROVISIONAL,
        outer: OuterZkConfig::PRODUCTION,
    };

    /// [`Self::PRODUCTION`] with the layer preset named by `LRUP_RECURSION_PRESET`, if set
    /// ([`FriParams::recursion_from_env`], as the prover's measurement tests choose it).
    pub fn from_env() -> Self {
        Self {
            layer: FriParams::recursion_from_env(),
            ..Self::PRODUCTION
        }
    }
}

/// An accepted SNARK file: its mode ([`OutputMode::Snark`]) and the statement it proves.
#[derive(Clone, Debug)]
pub struct Verified {
    pub mode: OutputMode,
    pub statement: RootOutputs,
    pub header: TowerHeader,
    /// Decoding the file and checking the statement against the CNF (dominated by the formula
    /// commitment, which commits T_range's 2^20 rows).
    pub checks_time: Duration,
    /// Deriving the keys (the root's, and the wrap's for ZK).
    pub keys_time: Duration,
    /// Verifying the proof.
    pub proof_time: Duration,
}

/// An accepted ZK file: the formula committed in `statement.formula_commitment` is UNSAT, with
/// `statement.num_shards` shards (module docs).
#[derive(Clone, Debug)]
pub struct VerifiedZk {
    pub statement: ZkStatement,
    pub header: ZkHeader,
    /// Decoding the file and the statement checks.
    pub checks_time: Duration,
    /// Deriving the keys (every layer of the private tower, then the wrap's).
    pub keys_time: Duration,
    /// Verifying the wrap proof.
    pub proof_time: Duration,
}

/// Why a proof file was not accepted.
#[derive(Debug)]
pub enum VerifyError {
    /// Reading a file (its path and the error).
    Io(String),
    /// The CNF is malformed (the parser's message).
    Cnf(String),
    /// The file did not decode.
    Format(FormatError),
    /// `--zk` was required but the file is a SNARK.
    NotZk,
    /// A ZK file was given to the CNF verifier: its formula is hidden; it is verified without a
    /// CNF ([`verify_zk`]) and its formula checked with its opening.
    ZkWithCnf,
    /// `n` differs from the CNF's input-clause count.
    ClauseCount {
        cnf: u64,
        statement: u32,
    },
    /// The statement's `K` differs from the header's.
    ShardCount {
        header: usize,
        statement: u32,
    },
    /// The formula commitment could not be recomputed at the header's shard-0 degree bits.
    FormulaCommitment(String),
    /// `formula_root` is not the CNF's commitment.
    FormulaRoot,
    /// The keys could not be derived from the header.
    Keys(KeyError),
    /// [`Keys::verify`] was given a file (or CNF) its keys were not derived for.
    KeysMismatch,
    /// The recursion-layer or wrap config was refused.
    Config(String),
    WrapKey(WrapError),
    /// The proof does not verify against the derived key and the statement.
    Proof(String),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "{e}"),
            Self::Cnf(e) => write!(f, "malformed CNF: {e}"),
            Self::Format(e) => write!(f, "malformed proof file: {e}"),
            Self::NotZk => write!(
                f,
                "--zk requires a zero-knowledge (ZK-tagged) proof; this file is a SNARK, which \
                 is not hiding"
            ),
            Self::ZkWithCnf => write!(
                f,
                "this is a --zk proof, whose formula is hidden: verify it without a CNF \
                 (--verify --zk <proof>), and check a formula against it with its opening \
                 (--check-formula <cnf> <opening> <proof>)"
            ),
            Self::ClauseCount { cnf, statement } => write!(
                f,
                "the proof is about {statement} input clauses; the CNF has {cnf}"
            ),
            Self::ShardCount { header, statement } => write!(
                f,
                "the statement says K = {statement}, the header K = {header}"
            ),
            Self::FormulaCommitment(e) => {
                write!(f, "recomputing the formula commitment: {e}")
            }
            Self::FormulaRoot => write!(
                f,
                "the proof's formula commitment is not this CNF's (a different formula)"
            ),
            Self::Keys(e) => write!(f, "deriving the verifying keys: {e}"),
            Self::KeysMismatch => write!(
                f,
                "the keys were derived for another header or formula height"
            ),
            Self::Config(e) => write!(f, "config: {e}"),
            Self::WrapKey(e) => write!(f, "deriving the wrap key: {e}"),
            Self::Proof(e) => write!(f, "the proof does not verify: {e}"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<FormatError> for VerifyError {
    fn from(e: FormatError) -> Self {
        Self::Format(e)
    }
}

/// Verify the SNARK file `file_bytes` against `cnf` under [`VerifyParams::PRODUCTION`] (module
/// docs). `cnf.id_end` is not read: the root does not expose where the refutation ends.
pub fn verify(
    cnf: &VerifierInput,
    file_bytes: &[u8],
    require_zk: bool,
) -> Result<Verified, VerifyError> {
    verify_with(cnf, file_bytes, require_zk, &VerifyParams::PRODUCTION)
}

/// [`verify`] under `params`. With `require_zk` every file is refused: a SNARK is not hiding
/// ([`VerifyError::NotZk`]), and a ZK file is verified without a CNF ([`verify_zk_with`];
/// [`VerifyError::ZkWithCnf`]).
pub fn verify_with(
    cnf: &VerifierInput,
    file_bytes: &[u8],
    require_zk: bool,
    params: &VerifyParams,
) -> Result<Verified, VerifyError> {
    let start = Instant::now();
    let file = decode(file_bytes)?;
    check_statement(cnf, &file, require_zk)?;
    let checks_time = start.elapsed();
    let keys = Keys::derive(cnf, file.tower_header(), params)?;
    keys.verify_proof(&file, checks_time)
}

/// Verify the ZK file `file_bytes` under [`VerifyParams::PRODUCTION`], without a CNF (module
/// docs, "ZK steps").
pub fn verify_zk(file_bytes: &[u8]) -> Result<VerifiedZk, VerifyError> {
    verify_zk_with(file_bytes, &VerifyParams::PRODUCTION)
}

/// [`verify_zk`] under `params`.
pub fn verify_zk_with(file_bytes: &[u8], params: &VerifyParams) -> Result<VerifiedZk, VerifyError> {
    let start = Instant::now();
    let file = decode(file_bytes)?;
    let (header, _, _) = zk_parts(&file)?;
    let checks_time = start.elapsed();
    let keys = ZkKeys::derive(header, params)?;
    keys.verify_proof(&file, checks_time)
}

/// The ZK file's header, statement and proof, after checking the statement's `K` against the
/// header's; [`VerifyError::NotZk`] for a SNARK.
fn zk_parts(file: &ProofFile) -> Result<(&ZkHeader, &ZkStatement, &WrapProof), VerifyError> {
    let ProofFile::Zk {
        header,
        statement,
        proof,
    } = file
    else {
        return Err(VerifyError::NotZk);
    };
    if usize::try_from(statement.num_shards).ok() != Some(header.tower.num_shards) {
        return Err(VerifyError::ShardCount {
            header: header.tower.num_shards,
            statement: statement.num_shards,
        });
    }
    Ok((header, statement, proof))
}

/// Read a DIMACS CNF as verifier input. lrup's parser panics on malformed input; the panic is
/// caught and returned as [`VerifyError::Cnf`].
pub fn load_cnf(path: &Path) -> Result<VerifierInput, VerifyError> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| VerifyError::Io(format!("reading {}: {e}", path.display())))?;
    std::panic::catch_unwind(|| lrup_core::parse_dimacs(&text, 0)).map_err(|p| {
        let msg = p
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| p.downcast_ref::<&str>().map(|s| (*s).to_owned()))
            .unwrap_or_else(|| "parser panicked".into());
        VerifyError::Cnf(format!("{}: {msg}", path.display()))
    })
}

/// Read a proof file, refusing one over [`MAX_FILE_BYTES`] before reading it.
pub fn read_proof_file(path: &Path) -> Result<Vec<u8>, VerifyError> {
    use std::io::Read;
    let io = |e: std::io::Error| VerifyError::Io(format!("reading {}: {e}", path.display()));
    let file = std::fs::File::open(path).map_err(io)?;
    let mut bytes = Vec::new();
    file.take(MAX_FILE_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(io)?;
    if bytes.len() > MAX_FILE_BYTES {
        return Err(FormatError::TooLarge {
            len: bytes.len() as u64,
        }
        .into());
    }
    Ok(bytes)
}

/// The CNF's input-clause count as the root computes `n` (`id_start - 1`), after checking the
/// input is well formed.
fn cnf_clause_count(cnf: &VerifierInput) -> Result<u64, VerifyError> {
    if cnf.clauses.is_empty() {
        return Err(VerifyError::Cnf("no input clauses".into()));
    }
    if (cnf.id_start as usize) <= cnf.clauses.len() {
        return Err(VerifyError::Cnf(format!(
            "first derived id {} with {} input clauses",
            cnf.id_start,
            cnf.clauses.len()
        )));
    }
    Ok(u64::from(cnf.id_start) - 1)
}

/// SNARK steps 2 and 3 (module docs): everything checked before any key is derived.
pub fn check_statement(
    cnf: &VerifierInput,
    file: &ProofFile,
    require_zk: bool,
) -> Result<(), VerifyError> {
    let (header, st) = match file {
        ProofFile::Snark {
            header, statement, ..
        } if !require_zk => (header, statement),
        ProofFile::Snark { .. } => return Err(VerifyError::NotZk),
        ProofFile::Zk { .. } => return Err(VerifyError::ZkWithCnf),
    };
    let n = cnf_clause_count(cnf)?;
    if u64::from(st.n) != n {
        return Err(VerifyError::ClauseCount {
            cnf: n,
            statement: st.n,
        });
    }
    if usize::try_from(st.num_shards).ok() != Some(header.num_shards) {
        return Err(VerifyError::ShardCount {
            header: header.num_shards,
            statement: st.num_shards,
        });
    }
    let s0 = header.shard0;
    let bits = [
        formula_input_degree_bits(cnf),
        s0.derived,
        s0.hint,
        s0.conflict,
        RANGE_BITS,
    ];
    let cap = lrup_backend_p3::formula_commitment(cnf, &bits)
        .map_err(|e| VerifyError::FormulaCommitment(e.to_string()))?;
    match cap.roots() {
        [root] if *root == st.formula_root => Ok(()),
        _ => Err(VerifyError::FormulaRoot),
    }
}

/// The keys a SNARK file is verified against (step 4), derived from a header and the CNF.
/// Reusable for several files with the same header.
pub struct Keys {
    header: TowerHeader,
    input_degree_bits: usize,
    root: ChildKey,
    /// Deriving these keys.
    pub time: Duration,
}

impl Keys {
    /// Derive the root key (public formula mode) for `header` and `cnf`'s T_input height.
    pub fn derive(
        cnf: &VerifierInput,
        header: &TowerHeader,
        params: &VerifyParams,
    ) -> Result<Self, VerifyError> {
        cnf_clause_count(cnf)?;
        let start = Instant::now();
        let layer = D3Config::recursion_layer(params.layer)
            .map_err(|e| VerifyError::Config(e.to_string()))?;
        let input_degree_bits = formula_input_degree_bits(cnf);
        let tower = KeyTower::derive(header, input_degree_bits, &layer, Retain::KeysOnly)
            .map_err(VerifyError::Keys)?;
        Ok(Self {
            header: *header,
            input_degree_bits,
            root: tower.root_key().clone(),
            time: start.elapsed(),
        })
    }

    pub const fn header(&self) -> &TowerHeader {
        &self.header
    }

    pub const fn root_key(&self) -> &ChildKey {
        &self.root
    }

    /// Every check of [`verify_with`] with these keys: refuses a file whose header (or a CNF
    /// whose T_input height) differs from the one the keys were derived for.
    pub fn verify(
        &self,
        cnf: &VerifierInput,
        file_bytes: &[u8],
        require_zk: bool,
    ) -> Result<Verified, VerifyError> {
        let start = Instant::now();
        let file = decode(file_bytes)?;
        check_statement(cnf, &file, require_zk)?;
        let checks_time = start.elapsed();
        if file.tower_header() != &self.header
            || formula_input_degree_bits(cnf) != self.input_degree_bits
        {
            return Err(VerifyError::KeysMismatch);
        }
        self.verify_proof(&file, checks_time)
    }

    /// Step 5: verify the root proof against exactly the statement (the checks before it are
    /// the caller's).
    fn verify_proof(
        &self,
        file: &ProofFile,
        checks_time: Duration,
    ) -> Result<Verified, VerifyError> {
        let ProofFile::Snark {
            header,
            statement,
            proof,
        } = file
        else {
            return Err(VerifyError::ZkWithCnf);
        };
        let start = Instant::now();
        verify_root(&self.root, proof, statement)?;
        Ok(Verified {
            mode: OutputMode::Snark,
            statement: statement.clone(),
            header: *header,
            checks_time,
            keys_time: self.time,
            proof_time: start.elapsed(),
        })
    }
}

fn verify_root(
    root: &ChildKey,
    proof: &BatchStarkProof<D3Config>,
    statement: &RootOutputs,
) -> Result<(), VerifyError> {
    root.verifier()
        .verify(proof, &statement.to_statement())
        .map_err(|e| VerifyError::Proof(e.to_string()))
}

/// The keys a ZK file is verified against (ZK step 3): the private-formula tower's root key and
/// the wrap's, derived from the ZK header alone. Reusable for several files with the same header.
pub struct ZkKeys {
    header: ZkHeader,
    root: ChildKey,
    wrap: WrapVerifier,
    /// Deriving these keys.
    pub time: Duration,
}

impl ZkKeys {
    /// Derive the private-formula tower for `header` (T_input's degree bits included) and the
    /// wrap's key from its root.
    pub fn derive(header: &ZkHeader, params: &VerifyParams) -> Result<Self, VerifyError> {
        let start = Instant::now();
        let layer = D3Config::recursion_layer(params.layer)
            .map_err(|e| VerifyError::Config(e.to_string()))?;
        let tower = KeyTower::derive_in(
            FormulaMode::Private,
            &header.tower,
            header.input_degree_bits,
            &layer,
            Retain::KeysOnly,
        )
        .map_err(VerifyError::Keys)?;
        let wrap = tower
            .wrap_verifier(&params.outer)
            .map_err(VerifyError::WrapKey)?;
        Ok(Self {
            header: *header,
            root: tower.root_key().clone(),
            wrap,
            time: start.elapsed(),
        })
    }

    pub const fn header(&self) -> &ZkHeader {
        &self.header
    }

    /// The private tower's root key (the wrap verifies proofs of this circuit).
    pub const fn root_key(&self) -> &ChildKey {
        &self.root
    }

    pub const fn wrap(&self) -> &WrapVerifier {
        &self.wrap
    }

    /// Every check of [`verify_zk_with`] with these keys: refuses a file whose header differs
    /// from the one the keys were derived for.
    pub fn verify(&self, file_bytes: &[u8]) -> Result<VerifiedZk, VerifyError> {
        let start = Instant::now();
        let file = decode(file_bytes)?;
        let (header, _, _) = zk_parts(&file)?;
        if header != &self.header {
            return Err(VerifyError::KeysMismatch);
        }
        let checks_time = start.elapsed();
        self.verify_proof(&file, checks_time)
    }

    /// ZK step 4: verify the wrap proof against exactly the statement.
    fn verify_proof(
        &self,
        file: &ProofFile,
        checks_time: Duration,
    ) -> Result<VerifiedZk, VerifyError> {
        let (header, statement, proof) = zk_parts(file)?;
        let start = Instant::now();
        self.wrap
            .verify(proof, statement)
            .map_err(|e| VerifyError::Proof(e.to_string()))?;
        Ok(VerifiedZk {
            statement: statement.clone(),
            header: *header,
            checks_time,
            keys_time: self.time,
            proof_time: start.elapsed(),
        })
    }
}
