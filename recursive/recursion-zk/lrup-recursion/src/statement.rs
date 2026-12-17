//! The statement of a monolithic lrup certificate ([`MonoStatement`]) or of each shard of a
//! sharded one ([`shard_statements`], [`statement_bus_layout`]): AIRs and public values,
//! rebuilt from the formula exactly as lrup's verifiers rebuild them (`build_airs`,
//! `build_pvs`, `shard_airs`, `shard_pvs`; private there). The native-parity test in `tests/fixtures.rs` checks the
//! rebuild against the fixture through `p3_batch_stark::verify_batch`.

use lrup_air::conflict::ConflictAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::input::InputAir;
use lrup_air::range::RangeAir;
use lrup_backend_p3::{
    CertificateError, Challenge, LrupProofAir, MyConfig, PaddedInputAir, ShardSpec,
    ShardedCertificate, Val, shard_specs,
};
use lrup_core::VerifierInput;
use p3_batch_stark::{BusLayout, BusLayoutError, CommonData, ProverData};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::Lookups;

/// Number of public values per AIR, in batch order (input, derived, hint, conflict, range).
pub const PUBLIC_VALUE_COUNTS: [usize; 5] = [0, 3, 2, 2, 0];

/// A monolithic certificate's statement.
pub struct MonoStatement {
    pub airs: Vec<LrupProofAir>,
    pub public_values: Vec<Vec<Val>>,
    /// First derived id: one past the last input id, computed from the clause list.
    pub id_start: u32,
    pub id_end: u32,
}

impl MonoStatement {
    /// The statement `lrup_backend_p3::verify(input, cert)` checks: T_input at its minimum
    /// height, `is_final = 1`.
    pub fn new(input: &VerifierInput) -> Self {
        let input_id_start = input.id_start as usize - input.clauses.len();
        let id_start = (input_id_start + input.clauses.len()) as u32;
        let id_end = input.id_end;
        let air = InputAir {
            id_start: input_id_start,
            clauses: input.clauses.clone(),
        };
        let airs = vec![
            LrupProofAir::Input(PaddedInputAir::new(air)),
            LrupProofAir::Derived(DerivedAir),
            LrupProofAir::Hint(HintAir),
            LrupProofAir::Conflict(ConflictAir),
            LrupProofAir::Range(RangeAir),
        ];
        let is_final = true;
        let derived = vec![
            Val::from_u32(id_start),
            Val::from_u32(id_end),
            Val::from_bool(is_final),
        ];
        let other = vec![Val::from_u32(id_start), Val::from_u32(id_end)];
        let public_values = vec![vec![], derived, other.clone(), other, vec![]];
        debug_assert_eq!(
            public_values.iter().map(Vec::len).collect::<Vec<_>>(),
            PUBLIC_VALUE_COUNTS
        );
        Self {
            airs,
            public_values,
            id_start,
            id_end,
        }
    }

    /// The verifier's common data for `degree_bits` (transparent preprocessed commitment,
    /// lookups), as `lrup_backend_p3` rebuilds it. `degree_bits` must already be checked
    /// against the statement (lrup's `check_degree_bits`); this panics on a bad preprocessed
    /// height.
    pub fn common(&self, degree_bits: &[usize]) -> CommonData<MyConfig> {
        common_data(&self.airs, degree_bits)
    }
}

fn common_data(airs: &[LrupProofAir], degree_bits: &[usize]) -> CommonData<MyConfig> {
    ProverData::from_airs_and_degrees(&lrup_backend_p3::make_config(), airs, degree_bits)
        .expect("preprocessed commitment")
        .common
}

/// The five AIRs of the whole statement, in batch order (lrup-backend-p3 `build_airs`).
fn statement_airs(clauses: &[Vec<i32>], input_id_start: usize) -> Vec<LrupProofAir> {
    let air = InputAir {
        id_start: input_id_start,
        clauses: clauses.to_vec(),
    };
    vec![
        LrupProofAir::Input(PaddedInputAir::new(air)),
        LrupProofAir::Derived(DerivedAir),
        LrupProofAir::Hint(HintAir),
        LrupProofAir::Conflict(ConflictAir),
        LrupProofAir::Range(RangeAir),
    ]
}

/// One shard's statement: its AIRs and public values, rebuilt exactly as
/// `lrup_backend_p3::verify_sharded_parts` rebuilds them (`shard_airs`, `shard_pvs`; private
/// there). Shard 0 carries T_input; every other shard has the four line-indexed AIRs and
/// T_range. `tests/shard_leaf.rs` checks the rebuild against the fixtures through
/// `p3_batch_stark::verify_batch_shared`.
pub struct ShardStatement {
    pub spec: ShardSpec,
    pub airs: Vec<LrupProofAir>,
    pub public_values: Vec<Vec<Val>>,
}

impl ShardStatement {
    /// The verifier's common data for this shard and `degree_bits` (see
    /// [`MonoStatement::common`]; the same preconditions).
    pub fn common(&self, degree_bits: &[usize]) -> CommonData<MyConfig> {
        common_data(&self.airs, degree_bits)
    }

    /// Public values per AIR, in batch order.
    pub fn public_value_counts(&self) -> Vec<usize> {
        self.public_values.iter().map(Vec::len).collect()
    }
}

/// The statements of a sharded certificate's shards, laid out from the first derived id and
/// each shard's `id_end` (`lrup_backend_p3::shard_specs`). `input` must carry the last shard's
/// `id_end`, as for [`MonoStatement::new`].
pub fn shard_statements(
    input: &VerifierInput,
    cert: &ShardedCertificate,
) -> Result<Vec<ShardStatement>, CertificateError> {
    let input_id_start = input.id_start as usize - input.clauses.len();
    let id_start = input.id_start;
    let specs = shard_specs(id_start, &cert.id_ends())?;
    Ok(specs
        .into_iter()
        .map(|spec| {
            let clauses: &[Vec<i32>] = if spec.with_input { &input.clauses } else { &[] };
            let mut airs = statement_airs(clauses, input_id_start);
            let derived = vec![
                Val::from_u32(spec.id_start),
                Val::from_u32(spec.id_end),
                Val::from_bool(spec.is_final),
            ];
            let other = vec![Val::from_u32(spec.id_start), Val::from_u32(spec.id_end)];
            let mut public_values = vec![vec![], derived, other.clone(), other, vec![]];
            if !spec.with_input {
                airs.remove(0);
                public_values.remove(0);
            }
            ShardStatement {
                spec,
                airs,
                public_values,
            }
        })
        .collect())
}

/// The bus table every shard shares (`BusLayout`, buses numbered by sorted name), built from the
/// whole statement's five AIRs, never from proofs (lrup-backend-p3 `statement_bus_layout`).
pub fn statement_bus_layout(input: &VerifierInput) -> Result<BusLayout, BusLayoutError> {
    let input_id_start = input.id_start as usize - input.clauses.len();
    let airs = statement_airs(&input.clauses, input_id_start);
    let lookups: Vec<Lookups<Val>> = airs
        .iter()
        .map(Lookups::<Val>::from_air::<Challenge, _>)
        .collect();
    BusLayout::from_lookups(lookups.iter().flat_map(|l| l.iter()))
}
