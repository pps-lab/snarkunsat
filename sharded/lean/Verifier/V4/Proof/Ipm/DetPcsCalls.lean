import Verifier.V4.Proof.Ipm.DetDefs
import Verifier.V4.Proof.Ipm.DetPcsCallsAux

/-!
# Det step: the challenge calls of a shard's PCS check (`pcs_calls`)

Shard `k`'s PCS check (`pcsVerify (X.OC k) (X.pf k)` from
`X.c k`) continues the transcript's duplex chain: from any ghost state `ChInv π (X.c k) xsT bsT`
that has absorbed `X.encZ k` (with `xsT` in the trace), the calls of FRI's batching challenge,
of each folding challenge `β_r`, and of the proof of work extend `xsT`, absorb the claimed
values, the commit-phase roots, the final polynomial, the arities and the witness, and the
challenges `pcsChallenges` are read from them; the proof-of-work sample passes (the check
accepted); the query indices are the next samples; commit-phase root `r` is absorbed by a call
of `β_r`'s chain.

Ingredients: `obs_obsClaims` + `obs_sampleEF` (FRI `α`), `betaLoop_rounds` (the `β_r`; `betaLoop`
is a `forIn [:R]`, read as `List.range R`), `obs_qsObs`/`pow_round`, `sampleIdxs_stream`
(`PcsRounds.lean`); `pcsVerify_logs` (`PcsLogs.lean`: these calls are in `pcsLog`) with
`Ctx.pcsLog_inT`; `PcsAccepts.pow` (`pcsVerify_spec`) for the proof of work; `obsD_observeCommit`
and `chain_of_stream` (`ObsD.lean`) for the absorbed roots.  The `last` field (nonempty last
block) comes from `sample_first` (`Samples.lean`), as in `obs_sampleEF`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp

/-- **The challenge calls of shard `k`'s PCS check**, extending the ghost chain `xsT`. -/
structure PcsCalls (X : Ctx) (k : ℕ) (xsT : List St12) where
  fri : Call X.π X.t (X.encF k)
  beta : (r : ℕ) → r < X.nR k → Call X.π X.t (X.encB k r)
  pow : Call X.π X.t (X.encP k)
  fri_after : xsT <+: fri.xs
  beta_after : ∀ r (hr : r < X.nR k), fri.Before (beta r hr) ∧
    ∀ s (hs : s < r), (beta s (hs.trans hr)).Before (beta r hr)
  pow_after : fri.Before pow ∧ ∀ r (hr : r < X.nR k), (beta r hr).Before pow
  fri_eq : (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).alpha.toK3 =
    ofCoeffs3 fun i => sampleAt X.π fri.x (0 + i)
  beta_eq : ∀ r (hr : r < X.nR k),
    ((pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).betas.getD r EF3.zero).toK3 =
      ofCoeffs3 fun i => sampleAt X.π (beta r hr).x (0 + i)
  pow_eq : (sampleAt X.π pow.x 0).val % 2 ^ queryPowBits = 0
  idx_eq : ∀ j < numQueries, (pcsChallenges X.f (X.c k) (X.OC k) (X.pf k)).idxs.getD j 0 =
    (sampleAt X.π pow.x (j + 1)).val % 2 ^ logMaxOf (X.pf k)
  absFri : ∀ r (hr : r < X.nR k),
    Absorbs X.π (rootOf ((X.pf k).commitPhaseCommits.getD r #[])) (beta r hr)

/-- **Shard `k`'s PCS challenge calls.** -/
theorem pcs_calls (X : Ctx) {k : ℕ} (hk : k < X.n) {xsT : List St12} {bsT : List (List Fp)}
    (hinv : ChInv X.π (X.c k) xsT bsT) (htot : absorbedTotal (X.c k) bsT = X.encZ k)
    (hin : ∀ y ∈ xsT, y ∈ X.t.map inp) : Nonempty (PcsCalls X k xsT) := by
  have hcl : encClaims (X.OC k) ≠ [] := by
    intro h
    have hl := length_encClaims (shapeSizes_of (X.shape hk)) (X.ch k).zeta
    have hpos : 0 < cObs (X.sh k).spec.withInput := by
      have : 0 < cObs true ∧ 0 < cObs false := by decide
      cases (X.sh k).spec.withInput
      · exact this.2
      · exact this.1
    have h0 : (encClaims (X.OC k)).length = 0 := by rw [h]; rfl
    unfold Ctx.OC at h0
    omega
  have hcm : ∀ r < (X.pf k).commitPhaseCommits.size, ((X.pf k).commitPhaseCommits[r]!).size = 1 := by
    intro r hr
    have h := X.commits hk
    unfold commitsOK at h
    simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
    rw [getElem!_pos (X.pf k).commitPhaseCommits r hr]
    exact h.2 r hr
  obtain ⟨G⟩ := pcs_chain hinv htot (X.pcs_acc hk) hcl hcm
  have hM : ∀ y ∈ pcsM X.π (X.c k) (X.OC k) (X.pf k) xsT, y ∈ X.t.map inp := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hin y hy
    · exact mem_inputs_of_log (X.pcsLog_inT hk) hy
  let toC := fun {A : List Fp} (g : GCall X.π (pcsM X.π (X.c k) (X.OC k) (X.pf k) xsT) A) =>
    (⟨g.x, g.xs, g.bs, g.chain, fun y hy => hM y (g.inT y hy), g.flat, g.last⟩ : Call X.π X.t A)
  exact ⟨{
    fri := toC G.fri
    beta := fun r hr => toC (G.beta r hr)
    pow := toC G.pow
    fri_after := G.fri_after
    beta_after := G.beta_after
    pow_after := G.pow_after
    fri_eq := G.fri_eq
    beta_eq := G.beta_eq
    pow_eq := G.pow_eq
    idx_eq := G.idx_eq
    absFri := G.absFri }⟩

end Verifier.V4.Ipm
