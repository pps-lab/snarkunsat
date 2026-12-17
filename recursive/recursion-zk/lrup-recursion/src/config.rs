//! Config types: the inner config (lrup's own `MyConfig`), the recursion-layer
//! config, and the conversions between lrup's proof types and this crate's.
//!
//! # The newtype
//!
//! The in-circuit verifier needs `FriRecursionConfig` (a `p3-recursion` trait) on the STARK
//! config of the proof it verifies. lrup's `MyConfig` is a foreign type (a `p3-uni-stark`
//! `StarkConfig`), so the orphan rule forbids implementing it here. [`D3Config`] is the
//! newtype, in the style of `p3-recursion`'s `BuiltinFriConfig`: it holds a `MyConfig` and
//! forwards [`StarkGenericConfig`] to it, so its `Pcs`, `Challenge` and `Challenger` are
//! exactly lrup's, and so are every proof type built from them. A `BatchProof<MyConfig>`
//! becomes a `BatchProof<D3Config>` by moving its fields ([`inner_proof`]).
//!
//! The same type serves every layer (as the fork's `D3RecursionConfig` test config does):
//! - [`D3Config::lrup_inner`] wraps the object lrup's `make_config()` returns, unchanged;
//! - [`D3Config::recursion_layer`] builds a config of the same type with recursion-layer FRI
//!   parameters ([`FriParams`]).
//!
//! `MyConfig` is also the fork's `GoldilocksD3W12Config`, type for type (a compile-time
//! assertion below). That holds only while `lrup-backend-p3` is built without its
//! `test-hooks` feature, which wraps every MMCS in a `CapPadMmcs`; nothing in this workspace
//! enables it, and the assertion fails to compile if anything does.
//!
//! # Mirrored FRI parameters
//!
//! `TwoAdicFriPcs` does not expose its MMCS or FRI parameters, and the circuit needs them
//! (the verifier parameters, and the per-query Merkle paths restored from the transcript). The
//! newtype therefore keeps its own copies, built exactly as `make_config` builds them (the
//! poseidon permutation has no `Debug`, so the copies cannot be compared structurally).
//! `tests/fixtures.rs` checks them behaviourally on `hole7.mono.cert`, produced by the shipped
//! binary under `make_config`: the fixture verifies under a `MyConfig` built from the mirrored
//! parameters, and its query paths restore under them, while one query fewer is rejected.

use std::fmt;
use std::sync::Arc;

use lrup_backend_p3::{MyCompress, MyConfig, MyHash, poseidon_perm};
use p3_batch_stark::common::GlobalPreprocessed;
use p3_batch_stark::{BatchProof, CommonData};
use p3_circuit::ops::{GoldilocksD3Width12, generate_poseidon2_trace, generate_recompose_trace};
use p3_circuit::{CircuitBuilder, CircuitRunner, NonPrimitiveOpId};
use p3_circuit_prover::config::{GoldilocksD3W12Config, GoldilocksD3W12ValMmcs};
use p3_commit::{ExtensionMmcs, Pcs};
use p3_dft::Radix2DitParallel;
use p3_field::extension::CubicTrinomialExtensionField;
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_goldilocks::{Goldilocks, Poseidon2Goldilocks};
use p3_lookup::logup::LogUpGadget;
use p3_recursion::pcs::{
    FriProofTargets, FriQueryPaths, InputProofTargets, MerkleCapTargets, RecExtensionValMmcs,
    RecValMmcs, Witness, restore_fri_query_paths, set_fri_mmcs_private_data,
};
use p3_recursion::shape_reference::{FriShapeParts, FriShapeRequest, merkle_fri_shape_parts};
use p3_recursion::traits::RecursivePcs;
use p3_recursion::{
    FriRecursionBackend, FriRecursionBackendForExt, FriRecursionConfig, FriVerifierParams,
    NativeFriParams, OpeningTranscript, Poseidon2Config, RecursionInput, RecursiveAir,
    VerificationError, observe_opened_values,
};
use p3_uni_stark::{StarkGenericConfig, Val};

/// The base field of every layer.
pub type F = Goldilocks;
/// The challenge field of every layer: F_p[x]/(x^3 - x - 1).
pub type EF = CubicTrinomialExtensionField<F>;
/// Poseidon2 width 12 with p3-goldilocks' reference constants.
pub type Perm = Poseidon2Goldilocks<WIDTH>;
/// The binary Merkle MMCS of every layer (cap height 0).
pub type ValMmcs = GoldilocksD3W12ValMmcs;
pub type ChallengeMmcs = ExtensionMmcs<F, EF, ValMmcs>;
pub type Dft = Radix2DitParallel<F>;
pub type NativePcs = TwoAdicFriPcs<F, Dft, ValMmcs, ChallengeMmcs>;
pub type Challenger = <MyConfig as StarkGenericConfig>::Challenger;

/// Circuit targets of the native proof types.
pub type Commitment = MerkleCapTargets<F, DIGEST>;
pub type InputProof = InputProofTargets<F, EF, RecValMmcs<F, DIGEST, MyHash, MyCompress>>;
pub type OpeningProof = FriProofTargets<
    F,
    EF,
    RecExtensionValMmcs<F, EF, DIGEST, RecValMmcs<F, DIGEST, MyHash, MyCompress>>,
    InputProof,
    Witness<F>,
>;

/// The degree-3 recursion backend for Poseidon2 W12.
pub type Backend = FriRecursionBackendForExt<D, WIDTH, RATE, Poseidon2Config>;

/// Extension degree.
pub const D: usize = 3;
/// Poseidon2 width, sponge rate and digest length (in base elements).
pub const WIDTH: usize = 12;
pub const RATE: usize = 6;
pub const DIGEST: usize = lrup_backend_p3::DIGEST_ELEMS;
/// The circuit's Poseidon2 configuration for this field and width.
pub const PERM: Poseidon2Config = Poseidon2Config::GOLDILOCKS_D3_W12;

/// lrup's `MyConfig` is the fork's `GoldilocksD3W12Config`: same PCS, MMCS, hash, compression,
/// challenge field and challenger. Fails to compile if `lrup-backend-p3`'s `test-hooks` feature
/// (which changes the MMCS type) is ever enabled in this workspace.
const _: fn(MyConfig) -> GoldilocksD3W12Config = |c| c;
/// lrup's AIR enum gets `RecursiveAir` from `p3-recursion`'s blanket impl over
/// `Air<InteractionSymbolicBuilder<F, EF>>`; no wrapper is needed.
const _: fn(&lrup_backend_p3::LrupProofAir) -> &dyn RecursiveAir<F, EF, LogUpGadget> = |a| a;

/// The FRI parameters of a layer. Everything else (field, hash, MMCS, challenger, no lookup or
/// out-of-domain grinding) is fixed to lrup's shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FriParams {
    pub log_blowup: usize,
    pub num_queries: usize,
    pub query_pow_bits: usize,
    pub max_log_arity: usize,
    pub log_final_poly_len: usize,
    /// Merkle cap height of every commitment. The circuit's commitment targets and the leaf
    /// shape assume 0; [`D3Config::recursion_layer`] rejects anything else.
    pub cap_height: usize,
    pub batch_pow_bits: usize,
    pub commit_pow_bits: usize,
}

impl FriParams {
    /// lrup's inner config exactly (`lrup-backend-p3` `make_config`): rate 1/2, 285 queries and
    /// 22 bits of query grinding (140.29 proven bits under unique decoding), arity up to 8.
    pub const LRUP_INNER: Self = Self {
        log_blowup: 1,
        num_queries: 285,
        query_pow_bits: 22,
        max_log_arity: 3,
        log_final_poly_len: 0,
        cap_height: 0,
        batch_pow_bits: 0,
        commit_pow_bits: 0,
    };

    /// The recursion-layer parameters, the default: rate
    /// 1/4, 175 queries and 22 bits of query grinding (140.66 proven bits under unique
    /// decoding), arity up to 8, a constant final polynomial, cap height 0, no batch or commit
    /// grinding.
    pub const RECURSION_PROVISIONAL: Self = Self {
        log_blowup: 2,
        num_queries: 175,
        query_pow_bits: 22,
        max_log_arity: 3,
        log_final_poly_len: 0,
        cap_height: 0,
        batch_pow_bits: 0,
        commit_pow_bits: 0,
    };

    /// The candidate recursion-layer parameters at rate 1/8: 143 queries and 22 bits
    /// of query grinding (140.70 proven bits under unique decoding), otherwise as
    /// [`Self::RECURSION_PROVISIONAL`]. Fewer queries make the next layer's verifier smaller, at
    /// twice this layer's LDE.
    pub const RECURSION_RATE_1_8: Self = Self {
        log_blowup: 3,
        num_queries: 143,
        ..Self::RECURSION_PROVISIONAL
    };

    /// Every recursion-layer preset, by name. The error ledger (`tests/ledger.rs`) checks each.
    pub const RECURSION_PRESETS: [(&'static str, Self); 2] = [
        ("provisional", Self::RECURSION_PROVISIONAL),
        ("rate-1/8", Self::RECURSION_RATE_1_8),
    ];

    /// The recursion-layer preset the measurement tests use: `RECURSION_PROVISIONAL`, or the
    /// preset named by the `LRUP_RECURSION_PRESET` environment variable (one of
    /// [`Self::RECURSION_PRESETS`]; panics on an unknown name).
    pub fn recursion_from_env() -> Self {
        match std::env::var("LRUP_RECURSION_PRESET") {
            Err(_) => Self::RECURSION_PROVISIONAL,
            Ok(name) => Self::RECURSION_PRESETS
                .iter()
                .find(|(n, _)| *n == name)
                .map(|(_, p)| *p)
                .unwrap_or_else(|| panic!("unknown LRUP_RECURSION_PRESET {name:?}")),
        }
    }

    /// Cheap parameters in the same shape, for fast tests only. Not sound.
    pub const TEST: Self = Self {
        log_blowup: 1,
        num_queries: 8,
        query_pow_bits: 4,
        max_log_arity: 3,
        log_final_poly_len: 0,
        cap_height: 0,
        batch_pow_bits: 0,
        commit_pow_bits: 0,
    };

    fn native(&self, mmcs: ChallengeMmcs) -> FriParameters<ChallengeMmcs> {
        FriParameters {
            log_blowup: self.log_blowup,
            log_final_poly_len: self.log_final_poly_len,
            max_log_arity: self.max_log_arity,
            num_queries: self.num_queries,
            batch_proof_of_work_bits: self.batch_pow_bits,
            commit_proof_of_work_bits: self.commit_pow_bits,
            query_proof_of_work_bits: self.query_pow_bits,
            mmcs,
        }
    }
}

/// Why a [`FriParams`] cannot be used for a recursion layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConfigError {
    /// Only cap height 0 is supported (the circuit's commitment shape).
    CapHeight(usize),
    /// The recursive FRI verifier refuses these native parameters.
    Fri(String),
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CapHeight(h) => write!(f, "cap height {h} is not supported (only 0)"),
            Self::Fri(e) => write!(
                f,
                "FRI parameters not supported by the recursive verifier: {e}"
            ),
        }
    }
}

impl std::error::Error for ConfigError {}

/// lrup's STARK config, or a recursion-layer config of the same type, with what the in-circuit
/// verifier needs. See the module docs.
#[derive(Clone)]
pub struct D3Config {
    config: Arc<MyConfig>,
    params: FriParams,
    fri_verifier_params: FriVerifierParams,
    native_fri_params: NativeFriParams,
    /// Copies of the MMCS and FRI parameters inside `config`'s PCS.
    val_mmcs: ValMmcs,
    fri_params: FriParameters<ChallengeMmcs>,
}

impl fmt::Debug for D3Config {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("D3Config")
            .field("params", &self.params)
            .finish_non_exhaustive()
    }
}

fn val_mmcs(cap_height: usize) -> ValMmcs {
    let perm = poseidon_perm();
    ValMmcs::new(MyHash::new(perm.clone()), MyCompress::new(perm), cap_height)
}

impl D3Config {
    /// lrup's inner config: the object `lrup_backend_p3::make_config()` returns.
    pub fn lrup_inner() -> Self {
        Self::wrap(lrup_backend_p3::make_config(), FriParams::LRUP_INNER)
            .expect("lrup's inner FRI parameters are recursion-compatible")
    }

    /// A recursion-layer config: lrup's shape with `params`.
    pub fn recursion_layer(params: FriParams) -> Result<Self, ConfigError> {
        let val_mmcs = val_mmcs(params.cap_height);
        let pcs = NativePcs::new(
            Dft::default(),
            val_mmcs.clone(),
            params.native(ChallengeMmcs::new(val_mmcs)),
        );
        let config = MyConfig::new(pcs, Challenger::new(poseidon_perm()))
            .with_lookup_proof_of_work_bits(0)
            .with_ood_proof_of_work_bits(0);
        Self::wrap(config, params)
    }

    fn wrap(config: MyConfig, params: FriParams) -> Result<Self, ConfigError> {
        if params.cap_height != 0 {
            return Err(ConfigError::CapHeight(params.cap_height));
        }
        let val_mmcs = val_mmcs(params.cap_height);
        let fri_params = params.native(ChallengeMmcs::new(val_mmcs.clone()));
        let native_fri_params = NativeFriParams::try_from_native::<F, _>(&fri_params)
            .map_err(|e| ConfigError::Fri(format!("{e:?}")))?;
        let fri_verifier_params = FriVerifierParams::with_mmcs(
            native_fri_params.log_blowup(),
            native_fri_params.log_final_poly_len(),
            native_fri_params.max_log_arity(),
            native_fri_params.commit_pow_bits(),
            native_fri_params.query_pow_bits(),
            native_fri_params.num_queries(),
            PERM,
        );
        Ok(Self {
            config: Arc::new(config),
            params,
            fri_verifier_params,
            native_fri_params,
            val_mmcs,
            fri_params,
        })
    }

    pub const fn params(&self) -> FriParams {
        self.params
    }

    /// The wrapped `StarkConfig`.
    pub fn inner(&self) -> &MyConfig {
        &self.config
    }

    /// The per-query Merkle paths of a FRI proof, restored from its replayed transcript. This
    /// also checks the query proof of work and the commit-phase folding.
    pub fn try_query_paths(
        &self,
        opening_proof: &<NativePcs as Pcs<EF, Challenger>>::Proof,
        transcript: OpeningTranscript<Self>,
    ) -> Result<Vec<FriQueryPaths<F, DIGEST>>, String> {
        let OpeningTranscript {
            mut challenger,
            commitments_with_opening_points,
        } = transcript;
        observe_opened_values::<Self>(
            &mut challenger,
            &commitments_with_opening_points,
            self.fri_params.batch_proof_of_work_bits,
        );
        let claims: Vec<_> = commitments_with_opening_points
            .into_iter()
            .map(Into::into)
            .collect();
        restore_fri_query_paths(
            &self.fri_params,
            &self.val_mmcs,
            &self.val_mmcs,
            opening_proof,
            &mut challenger,
            &claims,
        )
        .map_err(|error| format!("{error:?}"))
    }
}

impl StarkGenericConfig for D3Config {
    type Challenge = EF;
    type Challenger = Challenger;
    type Pcs = NativePcs;

    fn pcs(&self) -> &NativePcs {
        self.config.pcs()
    }

    fn initialise_challenger(&self) -> Challenger {
        self.config.initialise_challenger()
    }

    fn lookup_proof_of_work_bits(&self) -> usize {
        self.config.lookup_proof_of_work_bits()
    }

    fn ood_proof_of_work_bits(&self) -> usize {
        self.config.ood_proof_of_work_bits()
    }
}

impl FriRecursionConfig for D3Config
where
    NativePcs: RecursivePcs<
            Self,
            InputProof,
            OpeningProof,
            Commitment,
            <NativePcs as Pcs<EF, Challenger>>::Domain,
        >,
{
    type Commitment = Commitment;
    type InputProof = InputProof;
    type OpeningProof = OpeningProof;
    type RawOpeningProof = <NativePcs as Pcs<EF, Challenger>>::Proof;
    const DIGEST_ELEMS: usize = DIGEST;

    fn native_fri_validation_params(&self) -> Option<NativeFriParams> {
        Some(self.native_fri_params)
    }

    fn with_fri_opening_proof<'a, A, R>(
        prev: &RecursionInput<'a, Self, A>,
        f: impl FnOnce(&Self::RawOpeningProof) -> R,
    ) -> R
    where
        A: RecursiveAir<Val<Self>, Self::Challenge, LogUpGadget>,
    {
        match prev {
            RecursionInput::UniStark { proof, .. } => f(&proof.opening_proof),
            RecursionInput::BatchStark { proof, .. } => f(&proof.proof.opening_proof),
        }
    }

    fn prepare_circuit_for_verification(
        &self,
        circuit: &mut CircuitBuilder<EF>,
    ) -> Result<(), VerificationError> {
        circuit.enable_poseidon2_perm_width_12::<GoldilocksD3Width12, _>(
            generate_poseidon2_trace::<EF, GoldilocksD3Width12>,
            poseidon_perm(),
        );
        circuit.enable_recompose::<F>(generate_recompose_trace::<F, EF>);
        Ok(())
    }

    fn pcs_verifier_params(&self) -> &FriVerifierParams {
        &self.fri_verifier_params
    }

    fn set_fri_private_data(
        config: &Self,
        runner: &mut CircuitRunner<'_, EF>,
        op_ids: &[NonPrimitiveOpId],
        opening_proof: &Self::RawOpeningProof,
        transcript: OpeningTranscript<Self>,
    ) -> Result<(), &'static str> {
        let query_paths = config
            .try_query_paths(opening_proof, transcript)
            .map_err(|_| "the FRI proof's per-query Merkle paths do not restore")?;
        set_fri_mmcs_private_data::<F, EF, DIGEST>(runner, op_ids, &query_paths, PERM)
    }

    /// Zero caps (cap height 0, one root: `D3Config::wrap` refuses any other) and a zero FRI proof of
    /// `request`'s dimensions, for shape references (`crate::keys`).
    fn shape_reference_pcs(
        &self,
        request: &FriShapeRequest,
    ) -> Result<
        FriShapeParts<
            <NativePcs as Pcs<EF, Challenger>>::Commitment,
            <NativePcs as Pcs<EF, Challenger>>::Proof,
        >,
        VerificationError,
    > {
        Ok(merkle_fri_shape_parts::<
            F,
            EF,
            ValMmcs,
            ChallengeMmcs,
            DIGEST,
        >(request, 0))
    }
}

/// The D3 recursion backend (Poseidon2 W12 tables, recompose, D3 ALU).
pub fn backend() -> Backend {
    FriRecursionBackend::<WIDTH, RATE, _>::new(PERM).for_extension_degree::<D>()
}

/// An lrup batch proof as a proof under [`D3Config`]. The field types are identical (the
/// newtype forwards `Pcs`, `Challenge` and `Challenger`), so this only moves fields.
pub fn inner_proof(proof: BatchProof<MyConfig>) -> BatchProof<D3Config> {
    let BatchProof {
        commitments,
        opened_values,
        opening_proof,
        lookup_terminals,
        degree_bits,
        lookup_pow_witness,
        ood_pow_witness,
    } = proof;
    BatchProof {
        commitments,
        opened_values,
        opening_proof,
        lookup_terminals,
        degree_bits,
        lookup_pow_witness,
        ood_pow_witness,
    }
}

/// lrup's verifier common data (preprocessed commitment and lookups) under [`D3Config`].
pub fn inner_common(common: CommonData<MyConfig>) -> CommonData<D3Config> {
    let CommonData {
        preprocessed,
        lookups,
    } = common;
    let preprocessed = preprocessed.map(|p| {
        let GlobalPreprocessed {
            commitment,
            instances,
            matrix_to_instance,
        } = p;
        GlobalPreprocessed {
            commitment,
            instances,
            matrix_to_instance,
        }
    });
    CommonData {
        preprocessed,
        lookups,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inner_is_lrups_shape() {
        let inner = D3Config::lrup_inner();
        assert_eq!(inner.params(), FriParams::LRUP_INNER);
        assert_eq!(inner.lookup_proof_of_work_bits(), 0);
        assert_eq!(inner.ood_proof_of_work_bits(), 0);
    }

    #[test]
    fn nonzero_cap_height_is_refused() {
        let params = FriParams {
            cap_height: 1,
            ..FriParams::RECURSION_PROVISIONAL
        };
        assert_eq!(
            D3Config::recursion_layer(params).unwrap_err(),
            ConfigError::CapHeight(1)
        );
    }

    #[test]
    fn batch_pow_is_refused_by_the_recursive_verifier() {
        let params = FriParams {
            batch_pow_bits: 4,
            ..FriParams::RECURSION_PROVISIONAL
        };
        assert!(matches!(
            D3Config::recursion_layer(params),
            Err(ConfigError::Fri(_))
        ));
    }
}
