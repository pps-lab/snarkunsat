//! Sharded proving with a **private formula** (the recursion's `--zk` mode).
//!
//! Identical to the public mode of the parent module except in shard 0:
//!
//! - T_input is [`LrupProofAir::PrivateInput`] ([`PrivateInputAir`]): the
//!   7-column skeleton with its own well-formedness constraints, committed at
//!   [`private_input_height`] (the last row reserved as padding, optionally
//!   raised to a caller's cap). Input ids are `1..=n`.
//! - T_input's public values are `[n]`, the input clause count; derived ids
//!   start at `n + 1`. Nothing in the batch proof ties `n` to the derived
//!   tables: whoever consumes the proof without the CNF (the recursion's leaf)
//!   must check `id_start = n + 1` itself.
//! - T_range is `LrupProofAir::PrivateRange` (`PrivateRangeAir`): the same
//!   table, with its value column constrained to `0..2^RANGE_BITS`
//!   (first row 0, step 1; height fixed by the degree bits). Its
//!   multiplicities are the public mode's: the private T_input has no RANGE
//!   lookup (literals are only checked nonzero).
//!
//! Shards `≥ 1` are exactly the public mode's. The bus layout is the public
//! statement's (same buses, same widths; `tests::bus_layout_is_the_public_one`).
//! The functions here mirror the public ones; the public ones are untouched.
//!
//! As in the public mode, shard 0's preprocessed commitment is one commitment
//! over T_input's skeleton **and** T_range's value column. In private mode
//! nobody recomputes it, so both are constrained in-circuit: the skeleton by
//! I1'-I8', the value column by `PrivateRangeAir`.

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use p3_batch_stark::{
    CommonData, ProverData, StarkGenericConfig, check_shared_multiplicity_height_bound,
    commit_main, prove_batch_shared, replay_shared_lookup_challenges, shard_binding,
    verify_batch_shared,
};
use p3_commit::UnivariateStarkPcs;
use p3_field::PrimeCharacteristicRing;
use p3_lookup::LookupError;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::validate_degree_bits;

use lrup_air::conflict::ConflictAir;
use lrup_air::derived::DerivedAir;
use lrup_air::hint::HintAir;
use lrup_air::input_private::{
    PrivateInputAir, PrivateInputError, private_input_height, validate_clauses,
};
use lrup_air::range::PrivateRangeAir;
use lrup_core::Proof;
use lrup_trace::{Trace, TraceSource};

use super::{
    ShardCertificate, ShardCommitment, ShardLayout, ShardSpec, ShardVerification,
    ShardedCertificate, ShardedProveError, ShardedSetup, ShardedVerification, commit_specs,
    finish_commit, instances, prove_shard, proving_error, shard_airs, shard_pvs, shard_specs,
    shard_traces, statement_bus_layout, trace_heights,
};
use crate::air::LrupProofAir;
use crate::binding_tree::BindingHasher;
use crate::caps::check_cap_sizes;
use crate::config::{Cap, Challenge, MyConfig, Val, make_config};
use crate::error::CertificateError;
use crate::{ProveVerifyError, TableHeights, check_degree_bits, validate_proof_shape, verifier_common};

/// The first input id: the private skeleton's ids are `1..=n`.
const INPUT_ID_START: usize = 1;

/// The five AIRs of a private-mode shard 0, in batch order: input
/// (`input`), derived, hint, conflict, range ([`PrivateRangeAir`]: its value
/// column is constrained, since shard 0's preprocessed commitment is not
/// recomputed by anyone).
fn private_airs(input: PrivateInputAir) -> Vec<LrupProofAir> {
    vec![
        LrupProofAir::PrivateInput(input),
        LrupProofAir::Derived(DerivedAir),
        LrupProofAir::Hint(HintAir),
        LrupProofAir::Conflict(ConflictAir),
        LrupProofAir::PrivateRange(PrivateRangeAir),
    ]
}

/// A private-mode shard's AIRs in batch order, T_input built from `clauses`
/// (ids `1..=n`) at `input_height` rows: `[private input,] derived, hint,
/// conflict, private range`. A shard without T_input gets the public mode's
/// four (plain `RangeAir`).
///
/// # Errors
///
/// When the clauses do not fit the private T_input at `input_height`.
pub fn private_shard_airs(
    clauses: &[Vec<i32>],
    input_height: usize,
    spec: &ShardSpec,
) -> Result<Vec<LrupProofAir>, PrivateInputError> {
    if !spec.with_input {
        return Ok(shard_airs(&[], INPUT_ID_START, spec));
    }
    Ok(private_airs(PrivateInputAir::with_height(clauses.to_vec(), input_height)?))
}

/// The five AIRs of a private-mode shard 0 with a clause-less T_input of
/// `input_height` rows (a power of two): the statement's shape, for circuit
/// shapes and verifier metadata. Its preprocessed commitment is that of an
/// all-zero skeleton and must be replaced by the real one. T_range is
/// [`PrivateRangeAir`]: these are shard 0's AIRs only; a shard without
/// T_input uses the public mode's four (plain `RangeAir`).
///
/// # Panics
///
/// When `input_height` is not a power of two.
pub fn private_statement_airs(input_height: usize) -> Vec<LrupProofAir> {
    private_airs(PrivateInputAir::shape(input_height))
}

/// A private-mode shard's public values, in batch order: shard 0's T_input
/// gets `[n]`; everything else as in the public mode.
pub fn private_shard_pvs(n: usize, spec: &ShardSpec) -> Vec<Vec<Val>> {
    let mut pvs = shard_pvs(spec);
    if spec.with_input {
        pvs[0] = vec![Val::from_usize(n)];
    }
    pvs
}

/// A private-mode shard's main traces, in batch order: the public mode's,
/// with T_input's `use` column at `input_height` (shard 0 only). T_input has
/// no RANGE lookup, so T_range's multiplicities are the public mode's too.
fn private_shard_traces(
    trace: &Trace,
    spec: &ShardSpec,
    mut heights: TableHeights,
    input_height: usize,
) -> Vec<RowMajorMatrix<Val>> {
    if spec.with_input {
        heights.input = input_height;
    }
    shard_traces(trace, spec, heights)
}

/// Whether a binding comes from a private-mode shard 0 (T_input declares
/// one public value; the public T_input none).
fn is_private_shard0(binding: &p3_batch_stark::ShardBinding<MyConfig>) -> bool {
    binding.public_values.first().map(Vec::len) == Some(lrup_air::input_private::pv::NUM)
}

/// Phase A for shard `index` of `layout`, private mode: as
/// [`super::commit_shard`], with T_input at
/// `private_input_height(rows, input_cap)`.
pub fn commit_shard_private(
    clauses: &[Vec<i32>],
    input_cap: Option<usize>,
    layout: &ShardLayout,
    index: usize,
    trace: &Trace,
) -> Result<ShardCommitment, ShardedProveError> {
    let specs = commit_specs(clauses, INPUT_ID_START, layout)?;
    let num_shards = specs.len();
    let spec = specs.get(index).ok_or(ShardedProveError::ShardIndex { index, num_shards })?;
    let input_height = private_input_height(validate_clauses(clauses)?, input_cap)?;
    let config = make_config();
    let airs = private_shard_airs(clauses, input_height, spec)?;
    let heights = layout.padding.heights(index, trace)?;
    let traces = private_shard_traces(trace, spec, heights, input_height);
    let pvs = private_shard_pvs(clauses.len(), spec);
    let instances = instances(&airs, &traces, &pvs);
    let prover_data =
        ProverData::from_instances(&config, &instances).map_err(proving_error(index))?;

    let binding = commit_main(&config, &instances, &prover_data).map_err(proving_error(index))?;
    let digest = BindingHasher::new().binding_digest(&binding);
    let heights = trace_heights(&config, &binding.degree_bits);
    Ok(ShardCommitment { index, binding, digest, heights, lookups: prover_data.common.lookups })
}

/// The end of Phase A, private mode: [`super::finish_commit`] (the bus
/// layout is the public statement's), after checking that shard 0 was
/// committed in private mode.
pub fn finish_commit_private(
    clauses: &[Vec<i32>],
    layout: &ShardLayout,
    commitments: Vec<ShardCommitment>,
) -> Result<ShardedSetup, ShardedProveError> {
    if let Some(c) = commitments.first()
        && c.index == 0
        && !is_private_shard0(&c.binding)
    {
        return Err(ShardedProveError::FormulaMode { shard: 0 });
    }
    finish_commit(clauses, INPUT_ID_START, layout, commitments)
}

/// Phase A over raw parts, private mode: [`commit_shard_private`] for each
/// shard in order, then [`finish_commit_private`].
pub fn commit_shards_private(
    clauses: &[Vec<i32>],
    input_cap: Option<usize>,
    layout: &ShardLayout,
    mut shard_trace: impl FnMut(&ShardSpec) -> Trace,
) -> Result<ShardedSetup, ShardedProveError> {
    let specs = commit_specs(clauses, INPUT_ID_START, layout)?;
    let n = specs.len();
    let mut commitments = Vec::with_capacity(n);
    for (i, spec) in specs.iter().enumerate() {
        let t = Instant::now();
        let trace = shard_trace(spec);
        commitments.push(commit_shard_private(clauses, input_cap, layout, i, &trace)?);
        println!(
            "  commit shard {}/{n} ({}..={}, private formula) in {:.3?}",
            i + 1,
            spec.id_start,
            spec.id_end,
            t.elapsed()
        );
    }
    finish_commit_private(clauses, layout, commitments)
}

/// Phase B, private mode: prove shard `index` of `setup` from its trace.
/// T_input's height is read from shard 0's Phase-A binding, so the cap is
/// not needed again. Shards `≥ 1` are proved exactly as in the public mode.
pub fn prove_shard_private(
    clauses: &[Vec<i32>],
    setup: &ShardedSetup,
    index: usize,
    trace: &Trace,
) -> Result<ShardCertificate, ShardedProveError> {
    let num_shards = setup.num_shards();
    let (Some(spec), Some(binding)) = (setup.specs.get(index), setup.bindings.get(index)) else {
        return Err(ShardedProveError::ShardIndex { index, num_shards });
    };
    if !spec.with_input {
        return prove_shard(clauses, INPUT_ID_START, setup, index, trace);
    }
    if !is_private_shard0(binding) {
        return Err(ShardedProveError::FormulaMode { shard: index });
    }
    let config = make_config();
    let input_height = trace_heights(&config, &binding.degree_bits)[0];
    let airs = private_shard_airs(clauses, input_height, spec)?;
    let heights = setup.padding.heights(index, trace)?;
    let traces = private_shard_traces(trace, spec, heights, input_height);
    let pvs = private_shard_pvs(clauses.len(), spec);
    let instances = instances(&airs, &traces, &pvs);
    let prover_data =
        ProverData::from_instances(&config, &instances).map_err(proving_error(index))?;
    if prover_data.common.preprocessed.as_ref().map(|p| &p.commitment)
        != binding.preprocessed_commitment.as_ref()
    {
        return Err(ShardedProveError::RecommitMismatch { shard: index });
    }

    let batch_proof = prove_batch_shared(&config, &instances, &prover_data, &setup.shared)
        .map_err(proving_error(index))?;
    if batch_proof.commitments.main != binding.main_commitment
        || batch_proof.degree_bits != binding.degree_bits
    {
        return Err(ShardedProveError::RecommitMismatch { shard: index });
    }
    Ok(ShardCertificate { batch_proof, id_end: spec.id_end })
}

/// The private-mode [`super::prove_sharded_layout`]: Phase A, then every
/// shard in order. `shard_trace` is called twice per shard.
pub fn prove_sharded_layout_private(
    clauses: &[Vec<i32>],
    input_cap: Option<usize>,
    layout: &ShardLayout,
    shard_trace: impl Fn(&ShardSpec) -> Trace,
) -> Result<(ShardedCertificate, Duration), ShardedProveError> {
    let t0 = Instant::now();
    let setup = commit_shards_private(clauses, input_cap, layout, &shard_trace)?;
    let shards = setup
        .specs
        .iter()
        .enumerate()
        .map(|(i, spec)| prove_shard_private(clauses, &setup, i, &shard_trace(spec)))
        .collect::<Result<_, _>>()?;
    let cert = ShardedCertificate { shards, lookup_pow_witness: setup.lookup_pow_witness };
    Ok((cert, t0.elapsed()))
}

/// The private-mode [`super::ShardedProver`]: Phase A on construction, then
/// any shard on demand, each shard's trace generated from the proof when
/// needed.
pub struct PrivateShardedProver<'p> {
    source: TraceSource<'p>,
    clauses: Vec<Vec<i32>>,
    setup: ShardedSetup,
    trace_nanos: AtomicU64,
}

impl<'p> PrivateShardedProver<'p> {
    /// Phase A: commit every shard of `layout` (T_input at
    /// `private_input_height(rows, input_cap)`) and draw the shared pair.
    ///
    /// # Panics
    ///
    /// When `proof` breaks the preprocessing contract (`validate_proof_shape`).
    pub fn commit(
        proof: &'p Proof,
        layout: &ShardLayout,
        input_cap: Option<usize>,
    ) -> Result<Self, ShardedProveError> {
        validate_proof_shape(proof);
        let first_id = proof.inputs[0].id;
        if first_id as usize != INPUT_ID_START {
            return Err(ShardedProveError::PrivateInputStart { first_id });
        }
        let terminal = proof.lrup_lines.last().unwrap().id;
        if layout.id_ends.last() != Some(&terminal) {
            return Err(ShardedProveError::LastShardNotTerminal {
                last_id_end: layout.id_ends.last().copied().unwrap_or(0),
                terminal,
            });
        }
        let clauses: Vec<Vec<i32>> = proof.inputs.iter().map(|c| c.lits.clone()).collect();
        validate_clauses(&clauses)?;
        let t = Instant::now();
        let source = TraceSource::new(proof);
        let trace_nanos = AtomicU64::new(t.elapsed().as_nanos() as u64);
        let setup = commit_shards_private(&clauses, input_cap, layout, |spec| {
            let t = Instant::now();
            let trace = source.shard(spec.id_start..=spec.id_end, spec.with_input);
            trace_nanos.fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
            trace
        })?;
        Ok(Self { source, clauses, setup, trace_nanos })
    }

    pub fn setup(&self) -> &ShardedSetup {
        &self.setup
    }

    pub fn num_shards(&self) -> usize {
        self.setup.num_shards()
    }

    /// Shard 0's preprocessed commitment (skeleton and T_range): what
    /// [`private_formula_commitment`] recomputes from the clauses.
    pub fn formula_commitment(&self) -> &Cap {
        self.setup.bindings[0]
            .preprocessed_commitment
            .as_ref()
            .expect("shard 0 has preprocessed tables")
    }

    /// Phase B: prove shard `index` alone.
    pub fn prove_shard(&self, index: usize) -> Result<ShardCertificate, ShardedProveError> {
        let spec = self.setup.specs.get(index).ok_or(ShardedProveError::ShardIndex {
            index,
            num_shards: self.num_shards(),
        })?;
        let t = Instant::now();
        let trace = self.source.shard(spec.id_start..=spec.id_end, spec.with_input);
        self.trace_nanos.fetch_add(t.elapsed().as_nanos() as u64, Ordering::Relaxed);
        prove_shard_private(&self.clauses, &self.setup, index, &trace)
    }

    /// Prove every shard, one at a time, and assemble the certificate.
    pub fn certificate(&self) -> Result<ShardedCertificate, ShardedProveError> {
        let shards = (0..self.num_shards())
            .map(|i| {
                let t = Instant::now();
                let shard = self.prove_shard(i);
                println!("  prove shard {}/{} in {:.3?}", i + 1, self.num_shards(), t.elapsed());
                shard
            })
            .collect::<Result<_, _>>()?;
        Ok(ShardedCertificate { shards, lookup_pow_witness: self.setup.lookup_pow_witness })
    }

    /// Time spent generating traces so far.
    pub fn trace_time(&self) -> Duration {
        Duration::from_nanos(self.trace_nanos.load(Ordering::Relaxed))
    }
}

/// The PCS's `log2` trace height bounds (as `crate::check_degree_bits` reads them).
fn pcs_height_bounds<SC: StarkGenericConfig>(config: &SC) -> (usize, usize) {
    let pcs = config.pcs();
    (pcs.log_min_trace_height(), pcs.log_max_trace_height())
}

/// Shard 0's private T_input at the height its `degree_bits[0]` declares:
/// from `clauses`, or clause-less (`None`). The degree bits are validated
/// before they are used.
fn private_input_air(
    config: &MyConfig,
    clauses: Option<&[Vec<i32>]>,
    degree_bits: &[usize],
) -> Result<PrivateInputAir, ProveVerifyError> {
    let &db = degree_bits.first().ok_or(CertificateError::InstanceCount {
        shard: Some(0),
        expected: 5,
        got: 0,
    })?;
    let (min, max) = pcs_height_bounds(config);
    let (base_db, _) = validate_degree_bits(Some(0), db, config.is_zk(), min, max)?;
    let height = 1usize << base_db;
    match clauses {
        Some(c) => PrivateInputAir::with_height(c.to_vec(), height)
            .map_err(|error| CertificateError::PrivateInput { shard: Some(0), error }.into()),
        None => Ok(PrivateInputAir::shape(height)),
    }
}

/// Shard 0's statement in private mode: AIRs, public values and common data.
/// With `clauses` the preprocessed commitment is recomputed from them; with
/// `committed` it is the given one (the AIRs are clause-less).
fn private_shard0_statement(
    config: &MyConfig,
    n: usize,
    shard0: Shard0<'_>,
    spec: &ShardSpec,
    degree_bits: &[usize],
) -> Result<(Vec<LrupProofAir>, Vec<Vec<Val>>, CommonData<MyConfig>), ProveVerifyError> {
    let clauses = match shard0 {
        Shard0::Clauses(c) => Some(c),
        Shard0::Committed(_) => None,
    };
    let airs = private_airs(private_input_air(config, clauses, degree_bits)?);
    check_degree_bits(config, &airs, degree_bits, Some(0))?;
    let mut common = verifier_common(config, &airs, degree_bits)?;
    if let Shard0::Committed(cap) = shard0 {
        common.preprocessed.as_mut().expect("T_input and T_range are preprocessed").commitment =
            cap.clone();
    }
    Ok((airs, private_shard_pvs(n, spec), common))
}

/// How the verifier learns shard 0's preprocessed commitment.
#[derive(Clone, Copy)]
enum Shard0<'a> {
    /// Recompute it from the formula.
    Clauses(&'a [Vec<i32>]),
    /// Take it as given (what the recursion's leaf does).
    Committed(&'a Cap),
}

/// Shard 0's preprocessed commitment in private mode (skeleton and T_range,
/// one Merkle cap), recomputed from `clauses` (ids `1..=n`) exactly as
/// [`verify_sharded_private`] recomputes it for a shard 0 whose proof has
/// `shard0_degree_bits` (batch order: input, derived, hint, conflict, range).
/// T_input's height is `2^shard0_degree_bits[0]` and must hold the formula
/// (the cap is whatever the prover chose). The degree bits are validated
/// first.
///
/// The private-mode counterpart of [`super::formula_commitment`]: an opening
/// of the commitment a private-mode proof exports.
pub fn private_formula_commitment(
    clauses: &[Vec<i32>],
    shard0_degree_bits: &[usize],
) -> Result<Cap, ProveVerifyError> {
    let config = make_config();
    let airs = private_airs(private_input_air(&config, Some(clauses), shard0_degree_bits)?);
    check_degree_bits(&config, &airs, shard0_degree_bits, Some(0))?;
    let common = verifier_common(&config, &airs, shard0_degree_bits)?;
    Ok(common
        .preprocessed
        .expect("T_input and T_range are preprocessed")
        .commitment)
}

/// Verify a private-mode sharded certificate against the formula `clauses`
/// (ids `1..=n`): shard 0's preprocessed commitment is recomputed from them
/// at the height the certificate declares. For tests and prover-side checks;
/// a verifier without the CNF uses [`verify_sharded_private_committed`].
pub fn verify_sharded_private(
    clauses: &[Vec<i32>],
    cert: &ShardedCertificate,
) -> Result<ShardedVerification, ProveVerifyError> {
    verify_private_inner(clauses.len(), Shard0::Clauses(clauses), cert)
}

/// Verify a private-mode sharded certificate given only the clause count `n`
/// and shard 0's preprocessed commitment, which is taken as is (never
/// recomputed): the native counterpart of a recursion leaf that exports the
/// commitment. Accepting means: the skeleton committed in `formula_commitment`
/// is a well-formed formula with `n` clauses (I1'–I8'), its T_range part is
/// the range table `0..2^RANGE_BITS` (`PrivateRangeAir`), and that formula is
/// refuted by derived ids `n + 1 ..= id_end`.
pub fn verify_sharded_private_committed(
    n: usize,
    formula_commitment: &Cap,
    cert: &ShardedCertificate,
) -> Result<ShardedVerification, ProveVerifyError> {
    verify_private_inner(n, Shard0::Committed(formula_commitment), cert)
}

/// [`super::verify_sharded_parts`] with shard 0 in private mode.
fn verify_private_inner(
    n: usize,
    shard0: Shard0<'_>,
    cert: &ShardedCertificate,
) -> Result<ShardedVerification, ProveVerifyError> {
    // An `n` beyond the id space leaves no valid `id_end` (shard_specs).
    let id_start = u32::try_from(INPUT_ID_START + n).unwrap_or(u32::MAX);
    let specs = shard_specs(id_start, &cert.id_ends())?;
    let config = make_config();
    let t0 = Instant::now();

    for shard in &cert.shards {
        check_cap_sizes(&shard.batch_proof.commitments, &shard.batch_proof.opening_proof)?;
    }

    let hasher = BindingHasher::new();
    let mut statements = Vec::with_capacity(specs.len());
    let mut digests = Vec::with_capacity(specs.len());
    for (i, (spec, shard)) in specs.iter().zip(&cert.shards).enumerate() {
        let degree_bits = &shard.batch_proof.degree_bits;
        let (airs, pvs, common) = if spec.with_input {
            private_shard0_statement(&config, n, shard0, spec, degree_bits)?
        } else {
            let airs = shard_airs(&[], INPUT_ID_START, spec);
            check_degree_bits(&config, &airs, degree_bits, Some(i))?;
            let common = verifier_common(&config, &airs, degree_bits)?;
            (airs, shard_pvs(spec), common)
        };
        let binding = shard_binding(&config, &airs, &shard.batch_proof, &pvs, &common)?;
        digests.push(hasher.binding_digest(&binding));
        statements.push((airs, pvs, common));
    }

    let heights: Vec<Vec<usize>> = cert
        .shards
        .iter()
        .map(|s| trace_heights(&config, &s.batch_proof.degree_bits))
        .collect();
    check_shared_multiplicity_height_bound(
        statements
            .iter()
            .zip(&heights)
            .map(|((_, _, common), h)| (common.lookups.as_slice(), h.as_slice())),
    )?;

    let bus_layout = statement_bus_layout(&[], INPUT_ID_START)?;
    let root = hasher.root(&digests).expect("shard_specs rejects an empty certificate");
    let num_shards = crate::test_hooks::shard_count_override().unwrap_or(specs.len());
    let shared = replay_shared_lookup_challenges(
        &config,
        num_shards,
        &root,
        bus_layout,
        cert.lookup_pow_witness,
    )?;

    let mut terminal_sum = Challenge::ZERO;
    let mut shards = Vec::with_capacity(specs.len());
    for (((airs, pvs, common), shard), (spec, digest)) in
        statements.iter().zip(&cert.shards).zip(specs.iter().zip(digests))
    {
        let t = verify_batch_shared(&config, airs, &shard.batch_proof, pvs, common, &shared)?;
        terminal_sum += t;
        shards.push(ShardVerification { spec: *spec, binding_digest: digest, terminal_sum: t });
    }
    if terminal_sum != Challenge::ZERO {
        return Err(LookupError::TerminalSumNonZero.into());
    }
    Ok(ShardedVerification {
        shards,
        bindings_root: root,
        alpha: shared.alpha,
        beta: shared.beta,
        elapsed: t0.elapsed(),
    })
}

#[cfg(test)]
mod tests {
    use p3_batch_stark::BusLayout;
    use p3_lookup::Lookups;

    use super::*;

    /// The private statement has the public statement's buses and widths, so
    /// the shared pair is drawn over the same layout in both modes.
    #[test]
    fn bus_layout_is_the_public_one() {
        let airs = private_statement_airs(8);
        let lookups: Vec<Lookups<Val>> =
            airs.iter().map(Lookups::<Val>::from_air::<Challenge, _>).collect();
        let private = BusLayout::from_lookups(lookups.iter().flat_map(|l| l.iter())).unwrap();
        assert_eq!(private, statement_bus_layout(&[vec![1, -2]], 1).unwrap());
    }
}
