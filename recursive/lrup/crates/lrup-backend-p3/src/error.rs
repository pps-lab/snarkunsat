//! Verifier errors. Nothing reachable from certificate bytes panics: every
//! malformed certificate is one of these.

use std::fmt::{self, Debug, Display};

use p3_batch_stark::{BatchTranscriptFailure, BatchVerificationError, BusLayoutError};
use p3_lookup::LookupError;
use p3_uni_stark::{InvalidProofShapeError, VerificationError};

use lrup_air::input_private::PrivateInputError;

/// A certificate the verifier rejects before (or instead of) running the
/// STARK verifier on it: its claims do not fit the statement. `shard` is
/// `None` for a monolithic certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertificateError {
    /// The verifier input was parsed with a different `id_end` than the
    /// certificate claims.
    IdEndMismatch { input: u32, certificate: u32 },
    /// An `id_end` at or above the 2^29 id bound (spec §1, P1).
    IdEndOutOfRange { shard: Option<usize>, id_end: u32 },
    /// An `id_end` before the first id its proof covers: shards must be
    /// non-empty and contiguous from the first derived id.
    IdEndBeforeStart { shard: Option<usize>, id_start: u32, id_end: u32 },
    /// A sharded certificate with no shards.
    NoShards,
    /// A proof with the wrong number of AIR instances (`degree_bits`).
    InstanceCount { shard: Option<usize>, expected: usize, got: usize },
    /// A proof whose claimed height for a table with preprocessed columns
    /// (T_input; T_range at 2^RANGE_BITS) is not that table's fixed height.
    PreprocessedHeight {
        shard: Option<usize>,
        air: usize,
        expected_degree_bits: usize,
        got: usize,
    },
    /// The verifier's own recomputation of the preprocessed commitment failed.
    Preprocessing(String),
    /// The statement's buses cannot be laid out for shared challenges.
    BusLayout(BusLayoutError),
    /// Private-formula mode: the formula or T_input's declared height does
    /// not fit the private T_input (`lrup_air::input_private`).
    PrivateInput { shard: Option<usize>, error: PrivateInputError },
}

impl Display for CertificateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let at = |shard: &Option<usize>| match shard {
            Some(i) => format!("shard {i}: "),
            None => String::new(),
        };
        match self {
            Self::IdEndMismatch { input, certificate } => write!(
                f,
                "verifier input was parsed with id_end {input}, the certificate claims {certificate}"
            ),
            Self::IdEndOutOfRange { shard, id_end } => {
                write!(f, "{}id_end {id_end} exceeds 2^29 (spec §1, P1)", at(shard))
            }
            Self::IdEndBeforeStart { shard, id_start, id_end } => write!(
                f,
                "{}id_end {id_end} precedes its first id {id_start}",
                at(shard)
            ),
            Self::NoShards => write!(f, "a sharded certificate needs at least one shard"),
            Self::InstanceCount { shard, expected, got } => write!(
                f,
                "{}proof has {got} AIR instances, the statement {expected}",
                at(shard)
            ),
            Self::PreprocessedHeight { shard, air, expected_degree_bits, got } => write!(
                f,
                "{}instance {air}: degree bits {got}, its preprocessed table fixes {expected_degree_bits}",
                at(shard)
            ),
            Self::Preprocessing(e) => write!(f, "preprocessed commitment: {e}"),
            Self::BusLayout(e) => write!(f, "bus layout: {e}"),
            Self::PrivateInput { shard, error } => {
                write!(f, "{}private T_input: {error}", at(shard))
            }
        }
    }
}

impl std::error::Error for CertificateError {}

/// Why a certificate failed to verify.
#[derive(Debug)]
pub enum VerifyError<PcsErr: Debug> {
    /// The certificate's claims do not fit the statement.
    Certificate(CertificateError),
    /// The STARK verifier (or the cross-shard checks) rejected it.
    Batch(BatchVerificationError<PcsErr>),
}

impl<E: Debug> Display for VerifyError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Certificate(e) => write!(f, "malformed certificate: {e}"),
            Self::Batch(e) => write!(f, "{e:?}"),
        }
    }
}

impl<E: Debug> std::error::Error for VerifyError<E> {}

impl<E: Debug> From<CertificateError> for VerifyError<E> {
    fn from(e: CertificateError) -> Self {
        Self::Certificate(e)
    }
}

impl<E: Debug> From<BatchVerificationError<E>> for VerifyError<E> {
    fn from(e: BatchVerificationError<E>) -> Self {
        Self::Batch(e)
    }
}

impl<E: Debug> From<VerificationError<E>> for VerifyError<E> {
    fn from(e: VerificationError<E>) -> Self {
        Self::Batch(e.into())
    }
}

impl<E: Debug> From<InvalidProofShapeError> for VerifyError<E> {
    fn from(e: InvalidProofShapeError) -> Self {
        Self::Batch(e.into())
    }
}

impl<E: Debug> From<LookupError> for VerifyError<E> {
    fn from(e: LookupError) -> Self {
        Self::Batch(e.into())
    }
}

impl<E: Debug> From<BatchTranscriptFailure> for VerifyError<E> {
    fn from(e: BatchTranscriptFailure) -> Self {
        Self::Batch(e.into())
    }
}

impl<E: Debug> From<BusLayoutError> for VerifyError<E> {
    fn from(e: BusLayoutError) -> Self {
        Self::Certificate(CertificateError::BusLayout(e))
    }
}
