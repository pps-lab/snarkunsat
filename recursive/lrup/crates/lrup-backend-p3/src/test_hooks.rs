//! Test-only hooks (feature `test-hooks`, enabled by this crate's own
//! dev-dependency; never in a release build of the CLI).
//!
//! [`CapPadMmcs`] wraps every MMCS of both configs. Disarmed it is a pure
//! pass-through. Armed with [`pad_commits`], it appends one extra digest to
//! the cap of selected `commit` calls *before* the prover observes them, so
//! prover and verifier transcripts agree on the padded cap — the only way to
//! build a certificate that exercises the cap-size gap (appending a root to a
//! finished certificate changes every later challenge and fails anyway).
//!
//! Cap checks can be switched off in two steps: [`without_backend_cap_check`]
//! disables only this crate's `caps.rs` (p3 0.9's own `check_cap_size` in
//! the MMCS then still runs), and [`without_cap_check`] also makes the MMCS
//! open against the cap's first root only, which is exactly what p3 0.6.3's
//! `MerkleTreeMmcs::verify_batch` did at cap height 0.
//!
//! [`with_shard_count`] makes the sharded verifier absorb a different shard
//! count `K` into the cross-shard transcript than the certificate has.
//!
//! [`with_private_skeleton_edits`] overwrites cells of every private-formula
//! T_input skeleton built meanwhile (`LrupProofAir::PrivateInput`'s
//! preprocessed trace): a prover committing a malformed formula.
//!
//! The hook state is process-global, so test binaries that arm it must run
//! their tests serially (see `tests/cap_size.rs`).

use std::collections::BTreeSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use p3_commit::{BatchOpening, BatchOpeningRef, Mmcs};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{Dimensions, Matrix};

use crate::config::{Cap, Val};

/// A commitment root.
pub use crate::config::Digest;

enum Mode {
    Off,
    Record(Vec<Digest>),
    Pad(BTreeSet<usize>),
}

struct Hook {
    mode: Mode,
    calls: usize,
}

static HOOK: Mutex<Hook> = Mutex::new(Hook {
    mode: Mode::Off,
    calls: 0,
});

static CAP_CHECK_DISABLED: AtomicBool = AtomicBool::new(false);
static LEGACY_MMCS: AtomicBool = AtomicBool::new(false);
/// 0: no override.
static SHARD_COUNT: AtomicUsize = AtomicUsize::new(0);

fn set_mode(mode: Mode) -> Mode {
    let mut hook = HOOK.lock().unwrap();
    hook.calls = 0;
    std::mem::replace(&mut hook.mode, mode)
}

/// Run `f`, returning the first root of every MMCS `commit` it made, in call
/// order.
pub fn record_commits<R>(f: impl FnOnce() -> R) -> (R, Vec<Digest>) {
    set_mode(Mode::Record(Vec::new()));
    let r = f();
    match set_mode(Mode::Off) {
        Mode::Record(roots) => (r, roots),
        _ => unreachable!(),
    }
}

/// Run `f` with one extra digest appended to the cap of each `commit` call
/// whose 0-based index is in `calls`.
pub fn pad_commits<R>(calls: &[usize], f: impl FnOnce() -> R) -> R {
    set_mode(Mode::Pad(calls.iter().copied().collect()));
    let r = f();
    set_mode(Mode::Off);
    r
}

/// Run `f` with every cap-size check switched off: `caps.rs`, and p3's own
/// MMCS check (the MMCS opens against root 0 only, as p3 0.6.3 did).
pub fn without_cap_check<R>(f: impl FnOnce() -> R) -> R {
    CAP_CHECK_DISABLED.store(true, Ordering::SeqCst);
    LEGACY_MMCS.store(true, Ordering::SeqCst);
    let r = f();
    LEGACY_MMCS.store(false, Ordering::SeqCst);
    CAP_CHECK_DISABLED.store(false, Ordering::SeqCst);
    r
}

/// Run `f` with `caps.rs` switched off, leaving p3's own MMCS cap check on.
pub fn without_backend_cap_check<R>(f: impl FnOnce() -> R) -> R {
    CAP_CHECK_DISABLED.store(true, Ordering::SeqCst);
    let r = f();
    CAP_CHECK_DISABLED.store(false, Ordering::SeqCst);
    r
}

pub(crate) fn cap_check_disabled() -> bool {
    CAP_CHECK_DISABLED.load(Ordering::SeqCst)
}

/// Run `f` with the sharded verifier absorbing `k` as the shard count.
pub fn with_shard_count<R>(k: usize, f: impl FnOnce() -> R) -> R {
    assert!(k > 0, "the transcript takes K >= 1");
    SHARD_COUNT.store(k, Ordering::SeqCst);
    let r = f();
    SHARD_COUNT.store(0, Ordering::SeqCst);
    r
}

pub(crate) fn shard_count_override() -> Option<usize> {
    match SHARD_COUNT.load(Ordering::SeqCst) {
        0 => None,
        k => Some(k),
    }
}

/// Cell edits `(row, column, value)` applied to every private T_input
/// skeleton (`LrupProofAir::PrivateInput`) built while armed.
static SKELETON_EDITS: Mutex<Vec<(usize, usize, i64)>> = Mutex::new(Vec::new());

/// Run `f` with every private T_input skeleton it builds (prover data,
/// recomputed commitments) overwritten at `edits`, `(row, column, value)`:
/// a prover committing a malformed skeleton.
pub fn with_private_skeleton_edits<R>(edits: &[(usize, usize, i64)], f: impl FnOnce() -> R) -> R {
    *SKELETON_EDITS.lock().unwrap() = edits.to_vec();
    let r = f();
    SKELETON_EDITS.lock().unwrap().clear();
    r
}

pub(crate) fn edit_private_skeleton<F: p3_field::Field>(m: &mut p3_matrix::dense::RowMajorMatrix<F>) {
    let w = m.width;
    for &(row, col, v) in SKELETON_EDITS.lock().unwrap().iter() {
        let x = F::from_u64(v.unsigned_abs());
        m.values[row * w + col] = if v < 0 { -x } else { x };
    }
}

/// The cap the MMCS opens against: the whole cap, or (under
/// [`without_cap_check`]) its first root alone.
fn opened_cap(commit: &Cap) -> Cap {
    if LEGACY_MMCS.load(Ordering::SeqCst) && commit.num_roots() > 1 {
        Cap::new(vec![commit.roots()[0]])
    } else {
        commit.clone()
    }
}

pub(crate) const fn wrap<M>(inner: M) -> CapPadMmcs<M> {
    CapPadMmcs(inner)
}

/// Pass-through MMCS whose `commit` can append an extra root (see module docs).
#[derive(Clone)]
pub struct CapPadMmcs<M>(M);

impl<M: Mmcs<Val, Commitment = Cap>> Mmcs<Val> for CapPadMmcs<M> {
    type ProverData<Mat> = M::ProverData<Mat>;
    type Commitment = Cap;
    type Proof = M::Proof;
    type MultiProof = M::MultiProof;
    type Error = M::Error;

    fn commit<Mat: Matrix<Val>>(&self, inputs: Vec<Mat>) -> (Cap, Self::ProverData<Mat>) {
        let (cap, data) = self.0.commit(inputs);
        let mut hook = HOOK.lock().unwrap();
        let call = hook.calls;
        hook.calls += 1;
        let cap = match &mut hook.mode {
            Mode::Off => cap,
            Mode::Record(roots) => {
                roots.push(cap.roots()[0]);
                cap
            }
            Mode::Pad(calls) if calls.contains(&call) => {
                // Any digest works: the verifier never opens against it.
                let extra = cap.roots()[0].map(|x| x + Val::ONE);
                let mut roots = cap.into_roots();
                roots.push(extra);
                Cap::new(roots)
            }
            Mode::Pad(_) => cap,
        };
        (cap, data)
    }

    fn open_batch<Mat: Matrix<Val>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<Mat>,
    ) -> BatchOpening<Val, Self> {
        let (values, proof) = self.0.open_batch(index, prover_data).unpack();
        BatchOpening::new(values, proof)
    }

    fn get_matrices<'a, Mat: Matrix<Val>>(
        &self,
        prover_data: &'a Self::ProverData<Mat>,
    ) -> Vec<&'a Mat> {
        self.0.get_matrices(prover_data)
    }

    fn verify_batch(
        &self,
        commit: &Cap,
        dimensions: &[Dimensions],
        index: usize,
        batch_opening: BatchOpeningRef<'_, Val, Self>,
    ) -> Result<(), Self::Error> {
        let (values, proof) = batch_opening.unpack();
        self.0.verify_batch(
            &opened_cap(commit),
            dimensions,
            index,
            BatchOpeningRef::new(values, proof),
        )
    }

    fn open_multi_batch<Mat: Matrix<Val>>(
        &self,
        indices: &[usize],
        prover_data: &Self::ProverData<Mat>,
    ) -> (Vec<Vec<Vec<Val>>>, Self::MultiProof) {
        self.0.open_multi_batch(indices, prover_data)
    }

    fn verify_multi_batch<R: AsRef<[Val]> + PartialEq>(
        &self,
        commit: &Cap,
        dimensions: &[Dimensions],
        indices: &[usize],
        opened_values: &[Vec<R>],
        proof: &Self::MultiProof,
    ) -> Result<(), Self::Error> {
        self.0
            .verify_multi_batch(&opened_cap(commit), dimensions, indices, opened_values, proof)
    }
}
