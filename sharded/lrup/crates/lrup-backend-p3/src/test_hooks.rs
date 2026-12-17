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
//! [`with_logup_rows_bits`] lowers the sharded verifier's LogUp size cap.
//!
//! The hook state is process-global, so test binaries that arm it must run
//! their tests serially (see `tests/cap_size.rs`).

use std::collections::BTreeSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use p3_commit::{BatchOpening, BatchOpeningRef, Mmcs};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{Dimensions, Matrix};

use crate::config::{Cap, DIGEST_ELEMS, Val};

/// A commitment root.
pub type Digest = [Val; DIGEST_ELEMS];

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

/// `0`: no override (the real [`crate::LOGUP_ROWS_BITS`]).
static LOGUP_ROWS_BITS_OVERRIDE: AtomicU32 = AtomicU32::new(0);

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

/// Run `f` with the verifier's cap-size check switched off, as a verifier
/// without the check would run.
pub fn without_cap_check<R>(f: impl FnOnce() -> R) -> R {
    CAP_CHECK_DISABLED.store(true, Ordering::SeqCst);
    let r = f();
    CAP_CHECK_DISABLED.store(false, Ordering::SeqCst);
    r
}

pub(crate) fn cap_check_disabled() -> bool {
    CAP_CHECK_DISABLED.load(Ordering::SeqCst)
}

/// Run `f` with the LogUp size cap lowered to `2^bits`, so that a small
/// honest certificate can stand in for one past the real cap (2^55 lookup
/// occurrences is out of reach of any test). Process-global: a test binary
/// that uses it must not verify anything else concurrently.
pub fn with_logup_rows_bits<R>(bits: u32, f: impl FnOnce() -> R) -> R {
    assert!(bits > 0, "0 means no override");
    LOGUP_ROWS_BITS_OVERRIDE.store(bits, Ordering::SeqCst);
    let r = f();
    LOGUP_ROWS_BITS_OVERRIDE.store(0, Ordering::SeqCst);
    r
}

pub(crate) fn logup_rows_bits() -> u32 {
    match LOGUP_ROWS_BITS_OVERRIDE.load(Ordering::SeqCst) {
        0 => crate::LOGUP_ROWS_BITS,
        bits => bits,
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
        self.0
            .verify_batch(commit, dimensions, index, BatchOpeningRef::new(values, proof))
    }
}
