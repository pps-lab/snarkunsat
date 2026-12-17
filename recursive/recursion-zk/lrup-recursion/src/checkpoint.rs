//! Checkpoints of the streaming prover: a run spanning hours resumes after a crash.
//!
//! # What a checkpoint holds
//!
//! A caller-chosen directory with, at any time:
//! - `phase-a.bin`: the Phase A output ([`PhaseA`]): the shard ends and caps, every shard's
//!   binding (shape numbers, degree bits, main commitment, public values, preprocessed
//!   commitment), the binding digests, their RFC 6962 root `B`, `(α, β)` and the grinding
//!   witness. The bus layout (no serde in the fork) is rebuilt from the formula.
//! - `state.bin`: the progress manifest ([`State`]): the next shard to prove and the pending
//!   stack's `(start, len)` entries.
//! - `subtree-<start>-<len>.bin`: one per pending entry ([`SubtreeRecord`]): its layer proof and
//!   statement.
//!
//! Every file starts with a magic and version and carries the **run digest** ([`run_digest`]):
//! BLAKE3 over the input refutation ([`proof_digest`]), the output mode, the recursion-layer and
//! outer parameters and the shard layout. The output mode fixes the formula mode (`--zk` proves
//! shard 0 with the private formula from Phase A on, [`crate::FormulaMode`]): a `--zk` digest also
//! absorbs the formula mode and the T_input cap, so a checkpoint of one mode (or of the earlier
//! public-formula `--zk`) is refused by a run of the other, never resumed into it. (Resuming also
//! re-derives each binding's public values from the run's own statement, which differ between
//! the modes in shard 0.) `state.bin` and the subtree files also carry the
//! **tower digest** ([`tower_digest`]): the run digest, the tower header (`K` and the leaf
//! variants' degree bits), T_input's degree bits and `B`, so they belong to exactly one Phase A.
//!
//! # Privacy
//!
//! **Intermediate proofs are private witnesses of the `--zk` output**: the leaves and
//! nodes are not hiding, and reveal the per-shard ids, digests, `(α, β)` and terminal sums that
//! the wrap hides. Never share, upload or back up a checkpoint directory. The directory is
//! created with mode 0700 (an existing one must not be accessible by group or others) and every
//! file is written with mode 0600. The pipeline deletes the files once the run succeeds.
//!
//! # Resume
//!
//! Nothing loaded is trusted ([`crate::pipeline`] does the checks): files can be corrupted or
//! swapped. A checkpoint whose run digest differs (another refutation, mode, parameter set or
//! layout) is refused, never overwritten. Phase A is re-derived from its own record: every
//! binding digest is recomputed, `B` from them, `(α, β)` and the witness from `B`, and each
//! binding's public values from the formula; Phase B's recommit check then ties each remaining
//! shard's binding to its trace. Each pending subtree must sit where the binary counter puts it
//! after `next_shard` leaves, its proof must verify natively against its tower key, and its
//! statement must equal what Phase A predicts (binding-digest subtree root, `(α, β)`, ids,
//! flags, preprocessed root).
//!
//! Writes are atomic (a 0600 temporary file, `fsync`, `rename`, then the directory `fsync`), and
//! the manifest is written after the subtree files it lists and before stale ones are removed,
//! so a crash at any point leaves a resumable checkpoint. Two processes must not share one
//! directory.

use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};

use lrup_backend_p3::binding_tree::BindingHasher;
use lrup_backend_p3::{
    Cap, Challenge, Digest, MyConfig, Padding, ShardSpec, ShardedSetup, Val, make_config,
};
use lrup_core::Proof;
use lrup_shard::ShardCaps;
use p3_batch_stark::{BatchShape, BusLayout, ShardBinding, sample_shared_lookup_challenges};
use p3_circuit_prover::BatchStarkProof;
use p3_field::PrimeField64;
use serde::{Deserialize, Serialize};

use crate::OutputMode;
use crate::config::{D3Config, F, FriParams};
use crate::keys::TowerHeader;
use crate::outer_zk::OuterZkConfig;

const MAGIC: [u8; 8] = *b"LRRCKPT\0";
const VERSION: u32 = 1;
const PHASE_A: &str = "phase-a.bin";
const STATE: &str = "state.bin";

/// A 32-byte BLAKE3 digest.
pub type Digest32 = [u8; 32];

/// Why a checkpoint could not be written, read or used.
#[derive(Debug)]
pub enum CheckpointError {
    Io(PathBuf, io::Error),
    /// The directory is accessible by group or others.
    Permissions(PathBuf, u32),
    /// A file does not decode, or has the wrong magic or version.
    Format(String),
    /// The checkpoint belongs to another run (refutation, mode, parameters or layout).
    OtherRun(String),
    /// A loaded value contradicts what it must equal.
    Invalid(String),
}

impl fmt::Display for CheckpointError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(p, e) => write!(f, "{}: {e}", p.display()),
            Self::Permissions(p, mode) => write!(
                f,
                "{}: mode {mode:o} lets group or others in; checkpoints hold private witnesses \
                 (chmod 700)",
                p.display()
            ),
            Self::Format(e) => write!(f, "malformed checkpoint: {e}"),
            Self::OtherRun(e) => write!(
                f,
                "the checkpoint belongs to another run ({e}); use another directory or remove it"
            ),
            Self::Invalid(e) => write!(f, "invalid checkpoint: {e}"),
        }
    }
}

impl std::error::Error for CheckpointError {}

// ---------------------------------------------------------------------------------------------
// Digests

/// BLAKE3 over the refutation: header counts, every input clause (id, literals) and every derived
/// line (id, literals, hints), length-prefixed.
pub fn proof_digest(proof: &Proof) -> Digest32 {
    let mut h = blake3::Hasher::new();
    h.update(b"lrup-recursion/proof/v1");
    let mut put = |x: u64| {
        h.update(&x.to_le_bytes());
    };
    put(proof.inputs.len() as u64);
    put(proof.lrup_lines.len() as u64);
    let ints = |h: &mut blake3::Hasher, xs: &[i32]| {
        h.update(&(xs.len() as u64).to_le_bytes());
        for x in xs {
            h.update(&x.to_le_bytes());
        }
    };
    for c in &proof.inputs {
        h.update(&u64::from(c.id).to_le_bytes());
        ints(&mut h, &c.lits);
    }
    for l in &proof.lrup_lines {
        h.update(&u64::from(l.id).to_le_bytes());
        ints(&mut h, &l.clause_lits);
        h.update(&(l.hints.len() as u64).to_le_bytes());
        for x in &l.hints {
            h.update(&x.to_le_bytes());
        }
    }
    *h.finalize().as_bytes()
}

fn fri_bytes(h: &mut blake3::Hasher, p: &FriParams) {
    for x in [
        p.log_blowup,
        p.num_queries,
        p.query_pow_bits,
        p.max_log_arity,
        p.log_final_poly_len,
        p.cap_height,
        p.batch_pow_bits,
        p.commit_pow_bits,
    ] {
        h.update(&(x as u64).to_le_bytes());
    }
}

/// The run digest (module docs): what a checkpoint must have been made for.
pub fn run_digest(
    proof: &Digest32,
    mode: OutputMode,
    input_cap: Option<usize>,
    layer: &FriParams,
    outer: &OuterZkConfig,
    caps: &ShardCaps,
    id_ends: &[u32],
) -> Digest32 {
    let mut h = blake3::Hasher::new();
    h.update(b"lrup-recursion/checkpoint-run/v1");
    h.update(proof);
    h.update(&[u8::from(mode.is_zk())]);
    fri_bytes(&mut h, layer);
    h.update(format!("{:?}", outer.params()).as_bytes());
    for c in [caps.derived, caps.hint, caps.conflict] {
        h.update(&c.to_le_bytes());
    }
    h.update(&(id_ends.len() as u64).to_le_bytes());
    for e in id_ends {
        h.update(&e.to_le_bytes());
    }
    // The formula mode (`--zk` only, so a SNARK digest appends nothing for it).
    if mode.formula_mode().is_private() {
        h.update(b"formula/private/v1");
        h.update(&input_cap.map_or(0, |c| c as u64).to_le_bytes());
    }
    *h.finalize().as_bytes()
}

/// The tower digest (module docs).
pub fn tower_digest(
    run: &Digest32,
    header: &TowerHeader,
    input_degree_bits: usize,
    bindings_root: &Digest,
) -> Digest32 {
    let mut h = blake3::Hasher::new();
    h.update(b"lrup-recursion/checkpoint-tower/v1");
    h.update(run);
    let mut put = |x: u64| {
        h.update(&x.to_le_bytes());
    };
    put(header.num_shards as u64);
    put(input_degree_bits as u64);
    for v in std::iter::once(Some(header.shard0)).chain([header.middle]) {
        match v {
            None => put(u64::MAX),
            Some(b) => {
                put(b.derived as u64);
                put(b.hint as u64);
                put(b.conflict as u64);
            }
        }
    }
    for x in bindings_root {
        put(x.as_canonical_u64());
    }
    *h.finalize().as_bytes()
}

// ---------------------------------------------------------------------------------------------
// The directory

/// A checkpoint directory (module docs).
pub struct CheckpointDir {
    dir: PathBuf,
}

impl CheckpointDir {
    /// Open `dir`, creating it with mode 0700; refuse an existing one that group or others can
    /// access.
    pub fn open(dir: &Path) -> Result<Self, CheckpointError> {
        let io = |e| CheckpointError::Io(dir.to_owned(), e);
        if !dir.exists() {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(dir)
                .map_err(io)?;
        }
        let meta = fs::metadata(dir).map_err(io)?;
        if !meta.is_dir() {
            return Err(io(io::Error::other("not a directory")));
        }
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(CheckpointError::Permissions(dir.to_owned(), mode));
        }
        Ok(Self {
            dir: dir.to_owned(),
        })
    }

    pub fn path(&self) -> &Path {
        &self.dir
    }

    fn file(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }

    /// Write `name` atomically with mode 0600.
    fn write(&self, name: &str, bytes: &[u8]) -> Result<(), CheckpointError> {
        let path = self.file(name);
        let tmp = self.file(&format!("{name}.tmp"));
        let io = |p: &Path| {
            let p = p.to_owned();
            move |e| CheckpointError::Io(p, e)
        };
        let _ = fs::remove_file(&tmp);
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&tmp)
            .map_err(io(&tmp))?;
        f.write_all(bytes).map_err(io(&tmp))?;
        f.sync_all().map_err(io(&tmp))?;
        drop(f);
        fs::rename(&tmp, &path).map_err(io(&path))?;
        File::open(&self.dir)
            .and_then(|d| d.sync_all())
            .map_err(io(&self.dir))
    }

    fn read(&self, name: &str) -> Result<Option<Vec<u8>>, CheckpointError> {
        let path = self.file(name);
        match fs::read(&path) {
            Ok(b) => Ok(Some(b)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(CheckpointError::Io(path, e)),
        }
    }

    fn remove(&self, name: &str) -> Result<(), CheckpointError> {
        match fs::remove_file(self.file(name)) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(CheckpointError::Io(self.file(name), e)),
        }
    }

    /// Whether the directory holds a Phase A record (a run to resume).
    pub fn has_phase_a(&self) -> bool {
        self.file(PHASE_A).exists()
    }

    /// Remove every checkpoint file (after a successful run). The directory stays.
    pub fn clear(&self) -> Result<(), CheckpointError> {
        let entries =
            fs::read_dir(&self.dir).map_err(|e| CheckpointError::Io(self.dir.clone(), e))?;
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name == PHASE_A
                || name == STATE
                || (name.starts_with("subtree-") && name.ends_with(".bin"))
                || name.ends_with(".bin.tmp")
            {
                self.remove(&name)?;
            }
        }
        Ok(())
    }

    // -- Phase A --

    pub fn save_phase_a(&self, phase_a: &PhaseA) -> Result<(), CheckpointError> {
        self.write(PHASE_A, &encode(&Envelope::new(phase_a))?)
    }

    /// The Phase A record, if any, after checking it belongs to `run`.
    pub fn load_phase_a(&self, run: &Digest32) -> Result<Option<PhaseA>, CheckpointError> {
        let Some(bytes) = self.read(PHASE_A)? else {
            return Ok(None);
        };
        let p: PhaseA = decode(&bytes, PHASE_A)?;
        if &p.run != run {
            return Err(CheckpointError::OtherRun(
                "phase-a.bin was made for another refutation, mode, parameter set or layout".into(),
            ));
        }
        Ok(Some(p))
    }

    // -- state and subtrees --

    pub fn save_state(&self, state: &State) -> Result<(), CheckpointError> {
        self.write(STATE, &encode(&Envelope::new(state))?)
    }

    pub fn load_state(&self, tower: &Digest32) -> Result<Option<State>, CheckpointError> {
        let Some(bytes) = self.read(STATE)? else {
            return Ok(None);
        };
        let s: State = decode(&bytes, STATE)?;
        if &s.tower != tower {
            return Err(CheckpointError::OtherRun(
                "state.bin was made for another Phase A".into(),
            ));
        }
        Ok(Some(s))
    }

    fn subtree_name(start: usize, len: usize) -> String {
        format!("subtree-{start}-{len}.bin")
    }

    /// The subtree record at `(start, len)`, checked to belong to `tower` and to sit there.
    pub fn load_subtree(
        &self,
        tower: &Digest32,
        start: usize,
        len: usize,
    ) -> Result<SubtreeRecord, CheckpointError> {
        let name = Self::subtree_name(start, len);
        let bytes = self
            .read(&name)?
            .ok_or_else(|| CheckpointError::Invalid(format!("{name} is missing")))?;
        let r: SubtreeRecord = decode(&bytes, &name)?;
        if &r.tower != tower {
            return Err(CheckpointError::OtherRun(format!(
                "{name} was made for another Phase A"
            )));
        }
        if (r.start, r.len) != (start, len) {
            return Err(CheckpointError::Invalid(format!(
                "{name} holds subtree ({}, {})",
                r.start, r.len
            )));
        }
        Ok(r)
    }

    pub fn remove_subtree(&self, start: usize, len: usize) -> Result<(), CheckpointError> {
        self.remove(&Self::subtree_name(start, len))
    }
}

/// Every file: magic and version, then the record.
#[derive(Serialize, Deserialize)]
struct Envelope<T> {
    magic: [u8; 8],
    version: u32,
    record: T,
}

impl<T> Envelope<T> {
    const fn new(record: T) -> Self {
        Self {
            magic: MAGIC,
            version: VERSION,
            record,
        }
    }
}

fn encode<T: Serialize>(record: &Envelope<&T>) -> Result<Vec<u8>, CheckpointError> {
    bincode::serialize(record).map_err(|e| CheckpointError::Format(e.to_string()))
}

fn decode<T: for<'de> Deserialize<'de>>(bytes: &[u8], name: &str) -> Result<T, CheckpointError> {
    use bincode::Options;
    // `bincode::deserialize`'s encoding, with no allocation beyond the file's own size (a
    // corrupted length prefix must not exhaust memory).
    let e: Envelope<T> = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .allow_trailing_bytes()
        .with_limit(bytes.len() as u64)
        .deserialize(bytes)
        .map_err(|e| CheckpointError::Format(format!("{name}: {e}")))?;
    if e.magic != MAGIC || e.version != VERSION {
        return Err(CheckpointError::Format(format!(
            "{name}: not a version-{VERSION} checkpoint file"
        )));
    }
    Ok(e.record)
}

// ---------------------------------------------------------------------------------------------
// Records

/// One shard binding, field by field (`ShardBinding` and `BatchShape` have no serde).
#[derive(Clone, Serialize, Deserialize)]
pub struct BindingRecord {
    trace_widths: Vec<usize>,
    public_value_counts: Vec<usize>,
    preprocessed_widths: Vec<usize>,
    has_preprocessed_commitment: bool,
    num_lookup_instances: usize,
    lookup_pow_bits: usize,
    has_randomization_commitment: bool,
    ood_pow_bits: usize,
    degree_bits: Vec<usize>,
    main_commitment: Cap,
    public_values: Vec<Vec<Val>>,
    preprocessed_commitment: Option<Cap>,
}

impl BindingRecord {
    fn of(b: &ShardBinding<MyConfig>) -> Self {
        let s = &b.shape;
        Self {
            trace_widths: s.trace_widths.clone(),
            public_value_counts: s.public_value_counts.clone(),
            preprocessed_widths: s.preprocessed_widths.clone(),
            has_preprocessed_commitment: s.has_preprocessed_commitment,
            num_lookup_instances: s.num_lookup_instances,
            lookup_pow_bits: s.lookup_pow_bits,
            has_randomization_commitment: s.has_randomization_commitment,
            ood_pow_bits: s.ood_pow_bits,
            degree_bits: b.degree_bits.clone(),
            main_commitment: b.main_commitment.clone(),
            public_values: b.public_values.clone(),
            preprocessed_commitment: b.preprocessed_commitment.clone(),
        }
    }

    fn binding(self) -> ShardBinding<MyConfig> {
        ShardBinding {
            shape: BatchShape {
                trace_widths: self.trace_widths,
                public_value_counts: self.public_value_counts,
                preprocessed_widths: self.preprocessed_widths,
                has_preprocessed_commitment: self.has_preprocessed_commitment,
                num_lookup_instances: self.num_lookup_instances,
                lookup_pow_bits: self.lookup_pow_bits,
                has_randomization_commitment: self.has_randomization_commitment,
                ood_pow_bits: self.ood_pow_bits,
            },
            degree_bits: self.degree_bits,
            main_commitment: self.main_commitment,
            public_values: self.public_values,
            preprocessed_commitment: self.preprocessed_commitment,
        }
    }
}

/// The Phase A record (module docs).
#[derive(Serialize, Deserialize)]
pub struct PhaseA {
    pub run: Digest32,
    pub id_ends: Vec<u32>,
    pub caps: (u64, u64, u64),
    bindings: Vec<BindingRecord>,
    binding_digests: Vec<Digest>,
    bindings_root: Digest,
    alpha: Challenge,
    beta: Challenge,
    lookup_pow_witness: Val,
}

impl PhaseA {
    /// The record of `setup`, made under `caps` for `run`.
    pub fn of(run: Digest32, caps: &ShardCaps, setup: &ShardedSetup) -> Self {
        Self {
            run,
            id_ends: setup.specs.iter().map(|s| s.id_end).collect(),
            caps: (caps.derived, caps.hint, caps.conflict),
            bindings: setup.bindings.iter().map(BindingRecord::of).collect(),
            binding_digests: setup.binding_digests.clone(),
            bindings_root: setup.bindings_root,
            alpha: setup.alpha(),
            beta: setup.beta(),
            lookup_pow_witness: setup.lookup_pow_witness,
        }
    }

    /// Rebuild the setup, re-deriving everything checkable (module docs): `specs` are the
    /// layout's (from the formula and the plan, not from the record), `bus_layout` the formula's,
    /// and `public_values` each shard's statement's public values.
    pub fn into_setup(
        self,
        specs: Vec<ShardSpec>,
        caps: &ShardCaps,
        bus_layout: BusLayout,
        public_values: impl Fn(&ShardSpec) -> Vec<Vec<Val>>,
    ) -> Result<ShardedSetup, CheckpointError> {
        let bad = |e: String| Err(CheckpointError::Invalid(e));
        let k = specs.len();
        if self.id_ends != specs.iter().map(|s| s.id_end).collect::<Vec<_>>()
            || self.caps != (caps.derived, caps.hint, caps.conflict)
        {
            return bad("Phase A's layout differs from the plan".into());
        }
        if self.bindings.len() != k || self.binding_digests.len() != k {
            return bad(format!(
                "{} bindings and {} digests for {k} shards",
                self.bindings.len(),
                self.binding_digests.len()
            ));
        }
        let hasher = BindingHasher::new();
        let bindings: Vec<ShardBinding<MyConfig>> = self
            .bindings
            .into_iter()
            .map(BindingRecord::binding)
            .collect();
        for (i, (b, spec)) in bindings.iter().zip(&specs).enumerate() {
            if hasher.binding_digest(b) != self.binding_digests[i] {
                return bad(format!(
                    "shard {i}'s binding digest does not match its binding"
                ));
            }
            if b.public_values != public_values(spec) {
                return bad(format!("shard {i}'s public values are not its statement's"));
            }
        }
        if hasher.root(&self.binding_digests) != Some(self.bindings_root) {
            return bad("the bindings root does not match the digests".into());
        }
        let (shared, witness) =
            sample_shared_lookup_challenges(&make_config(), k, &self.bindings_root, bus_layout);
        if (shared.alpha, shared.beta, witness) != (self.alpha, self.beta, self.lookup_pow_witness)
        {
            return bad("(α, β) are not the ones the bindings root yields".into());
        }
        Ok(ShardedSetup {
            specs,
            padding: Padding::Caps(*caps),
            bindings,
            binding_digests: self.binding_digests,
            bindings_root: self.bindings_root,
            shared,
            lookup_pow_witness: witness,
        })
    }
}

/// The progress manifest (module docs).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct State {
    pub tower: Digest32,
    /// Shards `0..next_shard` have leaves inside the pending stack.
    pub next_shard: usize,
    /// The pending stack, bottom first: `(start, len)`.
    pub stack: Vec<(usize, usize)>,
}

/// One pending subtree (module docs). **A private witness in `--zk` mode.**
#[derive(Serialize, Deserialize)]
pub struct SubtreeRecord {
    pub tower: Digest32,
    pub start: usize,
    pub len: usize,
    pub statement: Vec<F>,
    pub proof: BatchStarkProof<D3Config>,
}

/// A borrowed [`SubtreeRecord`] for writing (layer proofs are not `Clone`).
#[derive(Serialize)]
pub struct SubtreeRecordRef<'a> {
    pub tower: &'a Digest32,
    pub start: usize,
    pub len: usize,
    pub statement: &'a [F],
    pub proof: &'a BatchStarkProof<D3Config>,
}

impl CheckpointDir {
    /// [`Self::save_subtree`] from borrowed parts (the encoding is the same).
    pub fn save_subtree_ref(&self, record: &SubtreeRecordRef<'_>) -> Result<(), CheckpointError> {
        self.write(
            &Self::subtree_name(record.start, record.len),
            &encode(&Envelope::new(record))?,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The run digest records the mode: SNARK, `--zk` and `--zk` with a T_input cap give three
    /// digests, and the SNARK digest has no formula-mode bytes (the base layout hashed, nothing
    /// appended).
    #[test]
    fn run_digest_records_the_mode() {
        let layer = FriParams::RECURSION_PROVISIONAL;
        let outer = OuterZkConfig::PRODUCTION;
        let caps = ShardCaps::from_log2(14, 17, 13);
        let ends = [100, 200];
        let d = |mode, cap| run_digest(&[3; 32], mode, cap, &layer, &outer, &caps, &ends);
        let snark = d(OutputMode::Snark, None);
        let zk = d(OutputMode::Zk, None);
        let zk_cap = d(OutputMode::Zk, Some(1 << 12));
        assert_ne!(snark, zk);
        assert_ne!(zk, zk_cap);
        assert_ne!(snark, zk_cap);
        // The digest without the formula-mode bytes, for both modes: SNARK equal, `--zk` not.
        let legacy = |mode: OutputMode| {
            let mut h = blake3::Hasher::new();
            h.update(b"lrup-recursion/checkpoint-run/v1");
            h.update(&[3; 32]);
            h.update(&[u8::from(mode.is_zk())]);
            fri_bytes(&mut h, &layer);
            h.update(format!("{:?}", outer.params()).as_bytes());
            for c in [caps.derived, caps.hint, caps.conflict] {
                h.update(&c.to_le_bytes());
            }
            h.update(&(ends.len() as u64).to_le_bytes());
            for e in ends {
                h.update(&e.to_le_bytes());
            }
            *h.finalize().as_bytes()
        };
        assert_eq!(snark, legacy(OutputMode::Snark));
        assert_ne!(zk, legacy(OutputMode::Zk));
    }

    #[test]
    fn directory_permissions_and_atomic_writes() {
        let base = std::env::temp_dir().join(format!("lrr-ckpt-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let dir = CheckpointDir::open(&base).unwrap();
        assert_eq!(
            fs::metadata(&base).unwrap().permissions().mode() & 0o777,
            0o700
        );
        let state = State {
            tower: [7; 32],
            next_shard: 3,
            stack: vec![(0, 2), (2, 1)],
        };
        dir.save_state(&state).unwrap();
        let mode = fs::metadata(base.join(STATE)).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        assert_eq!(dir.load_state(&[7; 32]).unwrap(), Some(state));
        assert!(matches!(
            dir.load_state(&[8; 32]),
            Err(CheckpointError::OtherRun(_))
        ));
        // A corrupted file is refused.
        let mut bytes = fs::read(base.join(STATE)).unwrap();
        bytes[0] ^= 1;
        fs::write(base.join(STATE), &bytes).unwrap();
        assert!(matches!(
            dir.load_state(&[7; 32]),
            Err(CheckpointError::Format(_))
        ));
        dir.clear().unwrap();
        assert!(fs::read_dir(&base).unwrap().next().is_none());
        // An open directory is refused.
        fs::set_permissions(&base, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(matches!(
            CheckpointDir::open(&base),
            Err(CheckpointError::Permissions(..))
        ));
        fs::remove_dir_all(&base).unwrap();
    }
}
