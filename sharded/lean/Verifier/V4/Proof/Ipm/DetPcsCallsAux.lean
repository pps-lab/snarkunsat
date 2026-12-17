import Verifier.V4.Proof.Ipm.ObsD
import Verifier.V4.Proof.Ipm.Star

/-!
# The duplex chain of a PCS check (generic in the challenger state)

Helpers for `pcs_calls` (`DetPcsCalls.lean`).  `sample_first'`/`sampleEF_first'`: `sample_first`
/`sampleEF_first` keeping *where* the round's call sits on the ghost chain (the ghost chain after
the round is the call's chain, and the call is new unless nothing was pending).  `obs_sampleEF'`,
`obs_sample'`: after a nonempty observation the round's call strictly extends the ghost chain.
`beta_chain`: the commit phase.  `pcs_chain`: all challenge calls
of an accepting `pcsVerify` from any ghost state (`PcsG`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Verifier.V4.Challenger Verifier.V4.Pcs

variable {π : Equiv.Perm St12}

theorem sample_log_nil {c : Challenger} (hin : c.input.size = 0) (hout : c.output.size ≠ 0) :
    (sample.run c).log (liftPerm12 π) = [] := by
  apply sample_log_nodup
  have h1 : c.input.isEmpty = true := Array.isEmpty_iff_size_eq_zero.2 hin
  have h2 : c.output.isEmpty = false := by
    cases hh : c.output.isEmpty
    · rfl
    · exact absurd (Array.isEmpty_iff_size_eq_zero.1 hh) hout
  simp [h1, h2]

/-- Within a round (`0 < n < 6`), a sample makes no call. -/
theorem stream_log_nil {x : St12} {n : ℕ} {c : Challenger} {L : List St12}
    {bs : List (List Fp)} (h : Stream π x n c L bs) (h0 : 0 < n) (h6 : n < 6) :
    (sample.run c).log (liftPerm12 π) = [] := by
  obtain ⟨hc, hin, q, -, hq⟩ := h
  have hout := hc.2.2.1
  exact sample_log_nil hin (by omega)

/-- `sample_first`, keeping where the round's call sits on the ghost chain. -/
theorem sample_first' {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hc : ChInv π c xs bs) (hr : Ready c bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
      xs ++ ((sample.run c).log (liftPerm12 π)).map (·.1.toSt) = xs0 ++ [x] ∧
      (xs0 = xs ∨ (xs = xs0 ++ [x] ∧ c.input.size = 0)) ∧
      ((sample.run c).eval (liftPerm12 π)).1.toF = sampleAt π x 0 ∧
      ∃ bs', Stream π x 1 ((sample.run c).eval (liftPerm12 π)).2
        (xs ++ ((sample.run c).log (liftPerm12 π)).map (·.1.toSt)) (bs ++ bs') ∧
        (bs ++ bs').flatten = absorbedTotal c bs := by
  rcases hr with ⟨h0, hinp0⟩ | ⟨hin, h6, B0, bl, hB, hbl⟩
  · have hoe : c.output.isEmpty = true := Array.isEmpty_iff_size_eq_zero.2 h0
    have hcond : (!c.input.isEmpty || c.output.isEmpty) = true := by simp [hoe]
    obtain ⟨xs', bs', y, hc', hlog, -, hy, hlt, hv, hcase⟩ := sample_spec π hc
    have hsz := sample_out_size (liftPerm12 π) c
    rw [ite_eq_left hcond] at hsz
    rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, rfl, hinp⟩
    · exfalso
      have := sample_log_dup (liftPerm12 π) c hcond
      have h2 := congrArg List.length hlog
      simp only [List.length_map, this, List.length_nil] at h2
      exact absurd h2 (by norm_num)
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hy
    subst hy
    obtain ⟨-, hs, -⟩ := id hc'
    rcases hs with ⟨h1, -, -⟩ | ⟨xs0, z, hxz, hdc, -⟩
    · simp at h1
    obtain ⟨rfl, hzz⟩ := List.append_inj' hxz rfl
    obtain rfl := (List.singleton_inj.1 hzz).symm
    rw [hlog]
    refine ⟨_, xs, bs ++ [c.input.toList.map FE.toF], hdc, by simp [absorbedTotal], ⟨bs, _, rfl, ?_⟩,
      rfl, Or.inl rfl, ?_, ?_⟩
    · intro he
      have := congrArg List.length he
      simp only [List.length_map, Array.length_toList, List.length_nil] at this; omega
    · rw [hv]; unfold sampleAt; simp only [hsz]; rfl
    · refine ⟨_, ⟨hc', by rw [hinp]; rfl, 0, by simp, ?_⟩, by simp [absorbedTotal]⟩
      rw [hsz]
  · have hc0 := hc
    obtain ⟨-, hs, -, hout⟩ := hc0
    rcases hout with h0 | ⟨x, hx, -⟩
    · omega
    rcases hs with ⟨rfl, -, -⟩ | ⟨xs0, z, rfl, hdc, -⟩
    · simp at hx
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hx
    subst hx
    have hst : Stream π z 0 c (xs0 ++ [z]) bs :=
      ⟨hc, hin, 0, by simp, by rw [h6]⟩
    obtain ⟨hv, bs', hst', hfl⟩ := sample_stream hst
    have hpend : c.input.toList.map FE.toF = [] := by simp [Array.size_eq_zero_iff.1 hin]
    have hnil : (sample.run c).log (liftPerm12 π) = [] := sample_log_nil hin (by omega)
    exact ⟨z, xs0, bs, hdc, by simp [absorbedTotal, hpend], ⟨B0, bl, hB, hbl⟩,
      by rw [hnil]; simp, Or.inr ⟨rfl, hin⟩, hv, bs', hst', by simp [absorbedTotal, hpend, hfl]⟩

/-- `sampleEF_first`, keeping where the round's call sits on the ghost chain. -/
theorem sampleEF_first' {c : Challenger} {xs : List St12} {bs : List (List Fp)}
    (hc : ChInv π c xs bs) (hr : Ready c bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
      xs ++ ((sampleEF.run c).log (liftPerm12 π)).map (·.1.toSt) = xs0 ++ [x] ∧
      (xs0 = xs ∨ (xs = xs0 ++ [x] ∧ c.input.size = 0)) ∧
      ((sampleEF.run c).eval (liftPerm12 π)).1.toK3 = ofCoeffs3 (fun i => sampleAt π x (0 + i)) ∧
      ∃ bs', Stream π x 3 ((sampleEF.run c).eval (liftPerm12 π)).2
        (xs ++ ((sampleEF.run c).log (liftPerm12 π)).map (·.1.toSt)) (bs ++ bs') ∧
        (bs ++ bs').flatten = absorbedTotal c bs := by
  obtain ⟨x, xs0, bs0, hdc, hflat, hlast, hpre, hcase, v1, b1, h1, f1⟩ := sample_first' hc hr
  have l2 := stream_log_nil h1 (by norm_num) (by norm_num)
  obtain ⟨v2, b2, h2, f2⟩ := sample_stream h1
  have l3 := stream_log_nil h2 (by norm_num) (by norm_num)
  obtain ⟨v3, b3, h3, f3⟩ := sample_stream h2
  refine ⟨x, xs0, bs0, hdc, hflat, hlast, ?_, hcase, ?_, ?_⟩
  · unfold sampleEF
    simp only [T.log_bind, T.log_pure, List.append_nil, l2, l3]
    exact hpre
  · unfold sampleEF
    simp only [T.eval_bind, T.eval_pure]
    exact toK3_of_samples _ _ _ (fun j => sampleAt π x (0 + j)) v1 v2 v3
  · unfold sampleEF
    simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil, List.map_append,
      List.append_assoc] at h3 ⊢
    refine ⟨b1 ++ b2 ++ b3, by simpa [List.append_assoc] using h3, ?_⟩
    rw [← f1]
    simp [f2, f3]

/-- After a nonempty observation from a ghost state, the next call is new. -/
theorem prefix_of_obs {c c1 : Challenger} {xs xs1 xs0 : List St12} {x : St12}
    {bs bs1 : List (List Fp)} {l : List Fp} (hc : ChInv π c xs bs)
    (h1 : ChInv π c1 (xs ++ xs1) (bs ++ bs1))
    (ha1 : absorbedTotal c1 (bs ++ bs1) = absorbedTotal c bs ++ l) (hl : l ≠ [])
    (hcase : xs0 = xs ++ xs1 ∨ (xs ++ xs1 = xs0 ++ [x] ∧ c1.input.size = 0)) : xs <+: xs0 := by
  rcases hcase with h | ⟨h, hin⟩
  · rw [h]; exact List.prefix_append _ _
  rcases List.eq_nil_or_concat xs1 with rfl | ⟨L, b, rfl⟩
  · exfalso
    have e0 := hc.length_eq
    have e1 := h1.length_eq
    simp only [List.append_nil, List.length_append] at e1
    have hb1 : bs1 = [] := List.length_eq_zero_iff.1 (by omega)
    subst hb1
    have hp : c1.input.toList.map FE.toF = [] := by simp [Array.size_eq_zero_iff.1 hin]
    have := congrArg List.length ha1
    simp only [absorbedTotal, hp, List.append_nil, List.length_append] at this
    exact hl (List.length_eq_zero_iff.1 (by omega))
  · rw [List.concat_eq_append, ← List.append_assoc] at h
    obtain ⟨h', -⟩ := List.append_inj' h rfl
    rw [← h']; exact List.prefix_append _ _

/-- **An observation, then a challenge**, with the round's call on the ghost chain. -/
theorem obs_sampleEF' {P : T PUnit} {l : List Fp} (hP : Obs π P l) (hl : l ≠ []) {c : Challenger}
    {xs : List St12} {bs : List (List Fp)} (hc : ChInv π c xs bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ++ l ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧ xs <+: xs0 ∧
      xs ++ (((P >>= fun _ => sampleEF).run c).log (liftPerm12 π)).map (·.1.toSt) = xs0 ++ [x] ∧
      (((P >>= fun _ => sampleEF).run c).eval (liftPerm12 π)).1.toK3 =
        ofCoeffs3 (fun i => sampleAt π x (0 + i)) ∧
      ∃ bs', ChInv π (((P >>= fun _ => sampleEF).run c).eval (liftPerm12 π)).2 (xs0 ++ [x])
        (bs ++ bs') ∧
        absorbedTotal (((P >>= fun _ => sampleEF).run c).eval (liftPerm12 π)).2 (bs ++ bs') =
          absorbedTotal c bs ++ l := by
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := hP c xs bs hc
  obtain ⟨x, xs0, bs0, hd, hf, hlb, hpre, hcase, hv, bs', hs, hf'⟩ := sampleEF_first' h1 (hn1 hl)
  rw [T.eval_bind, T.log_bind, List.map_append]
  refine ⟨x, xs0, bs0, hd, by rw [hf, ha1], hlb, ?_, ?_, hv, bs1 ++ bs', ?_, ?_⟩
  · refine prefix_of_obs hc h1 ha1 hl (x := x) ?_
    rcases hcase with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rw [← List.append_assoc, hl1, hpre]
  · rw [hpre] at hs
    simpa [List.append_assoc] using hs.1
  · have hin := hs.2.1
    have : ((((sampleEF.run ((P.run c).eval (liftPerm12 π)).2).eval (liftPerm12 π)).2.input.toList.map
        FE.toF)) = [] := by simp [Array.size_eq_zero_iff.1 hin]
    have e1 : absorbedTotal (((sampleEF.run ((P.run c).eval (liftPerm12 π)).2).eval
        (liftPerm12 π)).2) (bs ++ (bs1 ++ bs')) = (bs ++ bs1 ++ bs').flatten := by
      simp only [absorbedTotal, this, List.append_nil, List.append_assoc]
    rw [e1, hf', ha1]

/-- **An observation, then one sample**, with the round's call on the ghost chain. -/
theorem obs_sample' {P : T PUnit} {l : List Fp} (hP : Obs π P l) (hl : l ≠ []) {c : Challenger}
    {xs : List St12} {bs : List (List Fp)} (hc : ChInv π c xs bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ++ l ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧ xs <+: xs0 ∧
      xs ++ (((P.run c).log (liftPerm12 π)).map (·.1.toSt) ++
        ((sample.run ((P.run c).eval (liftPerm12 π)).2).log (liftPerm12 π)).map (·.1.toSt)) =
        xs0 ++ [x] ∧
      ((sample.run ((P.run c).eval (liftPerm12 π)).2).eval (liftPerm12 π)).1.toF =
        sampleAt π x 0 ∧
      ∃ xs' bs', Stream π x 1 ((sample.run ((P.run c).eval (liftPerm12 π)).2).eval
        (liftPerm12 π)).2 xs' bs' := by
  obtain ⟨xs1, bs1, h1, hl1, ha1, -, hn1⟩ := hP c xs bs hc
  obtain ⟨x, xs0, bs0, hd, hf, hlb, hpre, hcase, hv, bs', hs, -⟩ := sample_first' h1 (hn1 hl)
  refine ⟨x, xs0, bs0, hd, by rw [hf, ha1], hlb, ?_, ?_, hv, _, _, hs⟩
  · refine prefix_of_obs hc h1 ha1 hl (x := x) ?_
    rcases hcase with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rw [← List.append_assoc, hl1, hpre]

/-- **The commit phase**, each round's call on the ghost chain, the rounds' calls in order, and
each round's root absorbed by its chain. -/
theorem beta_chain (proof : FriProof) : ∀ (l : List ℕ),
    (∀ k ∈ l, encCommit proof.commitPhaseCommits[k]! ≠ []) →
    ∀ (betas : Array EF3) (c : Challenger) (xs : List St12) (bs : List (List Fp)),
    ChInv π c xs bs →
    (∀ j < betas.size, (((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).1[j]? =
        betas[j]?) ∧
    ∃ F : ℕ → St12 × List St12 × List (List Fp),
      (∀ j < l.length, DChain π (F j).2.1 (F j).1 (F j).2.2 ∧
        (F j).2.2.flatten = absorbedTotal c bs ++ (l.take (j + 1)).flatMap
          (fun k => encCommit proof.commitPhaseCommits[k]!) ∧
        (∃ B0 b, (F j).2.2 = B0 ++ [b] ∧ b ≠ []) ∧
        xs <+: (F j).2.1 ∧
        (F j).2.1 ++ [(F j).1] <+: xs ++ (((forIn l betas (betaBody proof)).run c).log
          (liftPerm12 π)).map (·.1.toSt) ∧
        ((((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).1.getD (betas.size + j)
          EF3.zero).toK3 = ofCoeffs3 (fun i => sampleAt π (F j).1 (0 + i)) ∧
        ∀ d ∈ (proof.commitPhaseCommits[l.getD j 0]!).toList, ∃ x' ys bs', DChain π ys x' bs' ∧
          DigestIn (digestBlk d) bs' ∧ ys ++ [x'] <+: (F j).2.1 ++ [(F j).1]) ∧
      (∀ i j, i < j → j < l.length → (F i).2.1 ++ [(F i).1] <+: (F j).2.1) ∧
      ∃ bs', ChInv π (((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).2
          (xs ++ (((forIn l betas (betaBody proof)).run c).log (liftPerm12 π)).map (·.1.toSt))
          (bs ++ bs') ∧
        absorbedTotal (((forIn l betas (betaBody proof)).run c).eval (liftPerm12 π)).2 (bs ++ bs') =
          absorbedTotal c bs ++ l.flatMap (fun k => encCommit proof.commitPhaseCommits[k]!)
  | [], _, betas, c, xs, bs, hc => by
    refine ⟨fun j _ => rfl, fun _ => (0, [], []), fun j hj => absurd hj (by simp),
      fun i j _ hj => absurd hj (by simp), [], ?_, ?_⟩
    · show ChInv π c (xs ++ []) (bs ++ [])
      simpa using hc
    · show absorbedTotal c (bs ++ []) = absorbedTotal c bs ++ []
      simp
  | k :: l, hne, betas, c, xs, bs, hc => by
    obtain ⟨x, xs0, bs0, hd, hf, hlb, hpre, heq, hv, bs1, hc1, ha1⟩ :=
      obs_sampleEF' (obs_observeCommit (π := π) proof.commitPhaseCommits[k]!)
        (hne k (List.mem_cons_self ..)) hc
    have habs := (obsD_observeCommit (π := π) proof.commitPhaseCommits[k]!).2 c xs bs hc sampleEF
      chSpec_sampleEF chCall_sampleEF
    rw [heq] at habs
    set Q := (observeCommit proof.commitPhaseCommits[k]! >>= fun _ => sampleEF : T EF3)
    set v := ((Q.run c).eval (liftPerm12 π)).1
    set c1 := ((Q.run c).eval (liftPerm12 π)).2
    have hbe : ((betaBody proof k betas).run c).eval (liftPerm12 π) =
        (ForInStep.yield (betas.push v), c1) := by
      rw [betaBody_eq, T.eval_bind]; rfl
    have hbl : ((betaBody proof k betas).run c).log (liftPerm12 π) =
        (Q.run c).log (liftPerm12 π) := by
      rw [betaBody_eq, T.log_bind, T.log_pure, List.append_nil]
    obtain ⟨i2, F', hF', hord', bs2, i4, i5⟩ := beta_chain proof l
      (fun k' hk' => hne k' (List.mem_cons_of_mem _ hk')) (betas.push v) c1 _ _ hc1
    have eE : ((forIn (k :: l) betas (betaBody proof)).run c).eval (liftPerm12 π) =
        ((forIn l (betas.push v) (betaBody proof)).run c1).eval (liftPerm12 π) := by
      rw [T.forIn_cons_eval, hbe]
    have eL : ((forIn (k :: l) betas (betaBody proof)).run c).log (liftPerm12 π) =
        (Q.run c).log (liftPerm12 π) ++
          ((forIn l (betas.push v) (betaBody proof)).run c1).log (liftPerm12 π) := by
      rw [T.forIn_cons_log, hbe, hbl]
    have eG : xs ++ (((forIn (k :: l) betas (betaBody proof)).run c).log (liftPerm12 π)).map
        (·.1.toSt) = xs0 ++ [x] ++ (((forIn l (betas.push v) (betaBody proof)).run c1).log
          (liftPerm12 π)).map (·.1.toSt) := by
      rw [eL, List.map_append, ← List.append_assoc, heq]
    rw [eE, eG]
    have hsz : (betas.push v).size = betas.size + 1 := Array.size_push _
    have hxs : xs <+: xs0 ++ [x] := hpre.trans (List.prefix_append _ _)
    refine ⟨fun j hj => ?_, fun j => match j with | 0 => (x, xs0, bs0) | j + 1 => F' j,
      fun j hj => ?_, fun i j hij hj => ?_, bs1 ++ bs2, ?_, ?_⟩
    · rw [i2 j (by omega), Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
    · rcases j with _ | j
      · refine ⟨hd, by rw [hf]; simp [encCommit], hlb, hpre, List.prefix_append _ _, ?_, habs⟩
        have h0 := i2 betas.size (by omega)
        rw [Array.getElem?_push_size] at h0
        show ((((forIn l (betas.push v) (betaBody proof)).run c1).eval (liftPerm12 π)).1.getD
          (betas.size + 0) EF3.zero).toK3 = _
        rw [Array.getD_eq_getD_getElem?, Nat.add_zero, h0]
        exact hv
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hF' j (by simp at hj; omega)
        refine ⟨a1, ?_, a3, hxs.trans a4, a5, ?_, a7⟩
        · show (F' j).2.2.flatten = _
          rw [a2, ha1]; simp [List.take_succ_cons, List.append_assoc, encCommit]
        · rw [hsz] at a6
          show ((((forIn l (betas.push v) (betaBody proof)).run c1).eval (liftPerm12 π)).1.getD
            (betas.size + (j + 1)) EF3.zero).toK3 = _
          rw [show betas.size + (j + 1) = betas.size + 1 + j by omega]
          exact a6
    · rcases i with _ | i <;> rcases j with _ | j
      · omega
      · exact (hF' j (by simp at hj; omega)).2.2.2.1
      · omega
      · exact hord' i j (by omega) (by simp at hj; omega)
    · simpa [List.append_assoc] using i4
    · rw [← List.append_assoc, i5, ha1]; simp [List.append_assoc, encCommit]

/-- A challenge call of a duplex chain whose calls are in `M` (`Call`, for any list of calls). -/
structure GCall (π : Equiv.Perm St12) (M : List St12) (A : List Fp) where
  x : St12
  xs : List St12
  bs : List (List Fp)
  chain : DChain π xs x bs
  inT : ∀ y ∈ xs ++ [x], y ∈ M
  flat : bs.flatten = A
  last : ∃ B0 b, bs = B0 ++ [b] ∧ b ≠ []

/-- The calls of a PCS check's run (after the ghost chain `xsT`). -/
abbrev pcsM (π : Equiv.Perm St12) (c : Challenger) (rounds : List RoundClaim) (proof : FriProof)
    (xsT : List St12) : List St12 :=
  xsT ++ (pcsLog (liftPerm12 π) c rounds proof).map (·.1.toSt)

/-- **The challenge calls of a PCS check** (`PcsCalls`, generic in the challenger state). -/
structure PcsG (π : Equiv.Perm St12) (c : Challenger) (rounds : List RoundClaim)
    (proof : FriProof) (xsT : List St12) (A0 : List Fp) where
  fri : GCall π (pcsM π c rounds proof xsT) (A0 ++ encClaims rounds)
  beta : (r : ℕ) → r < proof.commitPhaseCommits.size → GCall π (pcsM π c rounds proof xsT)
    (A0 ++ encClaims rounds ++ (List.range (r + 1)).flatMap fun j =>
      encCommit proof.commitPhaseCommits[j]!)
  pow : GCall π (pcsM π c rounds proof xsT) (A0 ++ encClaims rounds ++
    (List.range proof.commitPhaseCommits.size).flatMap (fun j =>
      encCommit proof.commitPhaseCommits[j]!) ++ encQs proof)
  fri_after : xsT <+: fri.xs
  beta_after : ∀ r (hr : r < proof.commitPhaseCommits.size), fri.xs ++ [fri.x] <+: (beta r hr).xs ∧
    ∀ s (hs : s < r), (beta s (hs.trans hr)).xs ++ [(beta s (hs.trans hr)).x] <+: (beta r hr).xs
  pow_after : fri.xs ++ [fri.x] <+: pow.xs ∧
    ∀ r (hr : r < proof.commitPhaseCommits.size), (beta r hr).xs ++ [(beta r hr).x] <+: pow.xs
  fri_eq : (pcsChallenges (liftPerm12 π) c rounds proof).alpha.toK3 =
    ofCoeffs3 fun i => sampleAt π fri.x (0 + i)
  beta_eq : ∀ r (hr : r < proof.commitPhaseCommits.size),
    ((pcsChallenges (liftPerm12 π) c rounds proof).betas.getD r EF3.zero).toK3 =
      ofCoeffs3 fun i => sampleAt π (beta r hr).x (0 + i)
  pow_eq : (sampleAt π pow.x 0).val % 2 ^ queryPowBits = 0
  idx_eq : ∀ j < numQueries, (pcsChallenges (liftPerm12 π) c rounds proof).idxs.getD j 0 =
    (sampleAt π pow.x (j + 1)).val % 2 ^ logMaxOf proof
  absFri : ∀ r (hr : r < proof.commitPhaseCommits.size),
    ∃ x' ys bs', DChain π ys x' bs' ∧ DigestIn (rootOf (proof.commitPhaseCommits.getD r #[])) bs' ∧
      ys ++ [x'] <+: (beta r hr).xs ++ [(beta r hr).x]

theorem betaLoop_range (proof : FriProof) : betaLoop proof =
    forIn (List.range proof.commitPhaseCommits.size) (#[] : Array EF3) (betaBody proof) := by
  rw [betaLoop_eq, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range_eq_range']

theorem encCommit_ne {cm : Array Digest} (h : cm.size = 1) : encCommit cm ≠ [] := by
  intro he
  unfold encCommit at he
  rw [List.flatMap_eq_nil_iff] at he
  have := he (cm[0]'(by omega)) (Array.getElem_mem_toList _)
  simp [Digest.toList] at this

/-- **The challenge calls of an accepting PCS check**, from any ghost state. -/
theorem pcs_chain {c : Challenger} {rounds : List RoundClaim} {proof : FriProof}
    {xsT : List St12} {bsT : List (List Fp)} {A0 : List Fp} (hinv : ChInv π c xsT bsT)
    (htot : absorbedTotal c bsT = A0)
    (hacc : (((pcsVerify rounds proof).run c).eval (liftPerm12 π)).1 = true)
    (hcl : encClaims rounds ≠ [])
    (hcm : ∀ r < proof.commitPhaseCommits.size, (proof.commitPhaseCommits[r]!).size = 1) :
    Nonempty (PcsG π c rounds proof xsT A0) := by
  subst htot
  have HL := pcsVerify_logs hacc
  have HA := pcsVerify_spec hacc
  have memM : ∀ {L : List (S12 × S12)}, (∀ e ∈ L, e ∈ pcsLog (liftPerm12 π) c rounds proof) →
      ∀ y ∈ L.map (·.1.toSt), y ∈ pcsM π c rounds proof xsT := by
    intro L hL y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact List.mem_append_right _ (List.mem_map.2 ⟨e, hL e he, rfl⟩)
  -- FRI's `α`
  obtain ⟨x1, xs1, bs1, hd1, hf1, hl1, hpre1, heq1, hv1, bsA, hinvA, habsA⟩ :=
    obs_sampleEF' (obs_obsClaims (π := π) rounds) hcl hinv
  have hmem1 : ∀ y ∈ xs1 ++ [x1], y ∈ pcsM π c rounds proof xsT := by
    rw [← heq1, T.log_bind, List.map_append]
    intro y hy
    simp only [List.mem_append] at hy
    rcases hy with hy | hy | hy
    · exact List.mem_append_left _ hy
    · exact memM HL.alpha1 y hy
    · exact memM HL.alpha2 y hy
  have eA : ((obsClaims rounds >>= fun _ => sampleEF).run c).eval (liftPerm12 π) =
      alphaRun (liftPerm12 π) c rounds := rfl
  rw [eA] at hv1 hinvA habsA
  -- the commit phase
  have hcne : ∀ k ∈ List.range proof.commitPhaseCommits.size,
      encCommit proof.commitPhaseCommits[k]! ≠ [] :=
    fun k hk => encCommit_ne (hcm k (List.mem_range.1 hk))
  obtain ⟨-, F, hF, hord, bsB, hinvB, habsB⟩ := beta_chain (π := π) proof _ hcne #[]
    (alphaRun (liftPerm12 π) c rounds).2 _ _ hinvA
  have eBr : ((forIn (List.range proof.commitPhaseCommits.size) (#[] : Array EF3)
      (betaBody proof)).run (alphaRun (liftPerm12 π) c rounds).2).eval (liftPerm12 π) =
      betaRun (liftPerm12 π) (alphaRun (liftPerm12 π) c rounds).2 proof := by
    unfold betaRun; rw [betaLoop_range]
  have eBl : ((forIn (List.range proof.commitPhaseCommits.size) (#[] : Array EF3)
      (betaBody proof)).run (alphaRun (liftPerm12 π) c rounds).2).log (liftPerm12 π) =
      ((betaLoop proof).run (alphaRun (liftPerm12 π) c rounds).2).log (liftPerm12 π) := by
    rw [betaLoop_range]
  rw [eBr, eBl] at hF hinvB
  rw [eBr] at habsB
  simp only [List.length_range] at hF hord
  have hmemB : ∀ y ∈ xs1 ++ [x1] ++ (((betaLoop proof).run (alphaRun (liftPerm12 π) c
      rounds).2).log (liftPerm12 π)).map (·.1.toSt), y ∈ pcsM π c rounds proof xsT := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hmem1 y hy
    · exact memM HL.beta y hy
  -- the proof of work
  obtain ⟨x3, xs3, bs3, hd3, hf3, hl3, hpre3, heq3, hv3, xsS, bsS, hS⟩ :=
    obs_sample' (obs_qsObs (π := π) proof) (by simp [encQs]) hinvB
  set cB := (betaRun (liftPerm12 π) (alphaRun (liftPerm12 π) c rounds).2 proof).2
  set cQ := (((qsObs proof).run cB).eval (liftPerm12 π)).2
  have eQ : ((queryStart proof).run cB).eval (liftPerm12 π) =
      ((((sample.run cQ).eval (liftPerm12 π)).1.canon.toNat % 2 ^ queryPowBits == 0),
        ((sample.run cQ).eval (liftPerm12 π)).2) := by
    rw [queryStart_eq]; simp only [T.eval_bind, T.eval_pure, sampleBits_eval]; rfl
  have eQl : ((queryStart proof).run cB).log (liftPerm12 π) =
      ((qsObs proof).run cB).log (liftPerm12 π) ++ (sample.run cQ).log (liftPerm12 π) := by
    rw [queryStart_eq]
    simp only [T.log_bind, T.log_pure, sampleBits_log, List.append_nil]
    rfl
  have hmem3 : ∀ y ∈ xs3 ++ [x3], y ∈ pcsM π c rounds proof xsT := by
    rw [← heq3, ← List.map_append, ← eQl]
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hmemB y hy
    · exact memM HL.qstart y hy
  have hpow := HA.pow
  rw [eQ] at hpow
  have hpow' : (sampleAt π x3 0).val % 2 ^ queryPowBits = 0 := by
    simp only [beq_iff_eq] at hpow
    rw [FE.canon_toNat, hv3] at hpow
    exact hpow
  have hbflat : ∀ r (hr : r < proof.commitPhaseCommits.size), (F r).2.2.flatten =
      absorbedTotal c bsT ++ encClaims rounds ++ (List.range (r + 1)).flatMap fun j =>
        encCommit proof.commitPhaseCommits[j]! := fun r hr => by
    rw [(hF r hr).2.1, habsA, List.take_range, Nat.min_eq_left (by omega)]
  have habs : ∀ r (hr : r < proof.commitPhaseCommits.size), ∃ x' ys bs', DChain π ys x' bs' ∧
      DigestIn (rootOf (proof.commitPhaseCommits.getD r #[])) bs' ∧
      ys ++ [x'] <+: (F r).2.1 ++ [(F r).1] := fun r hr => by
    have e1 : (List.range proof.commitPhaseCommits.size).getD r 0 = r := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hr]
    have e2 : proof.commitPhaseCommits.getD r #[] = proof.commitPhaseCommits[r]! := by
      simp [Array.getD, getElem!_pos, hr]
    have h1 := hcm r hr
    have hd := (hF r hr).2.2.2.2.2.2
    rw [e1] at hd
    obtain ⟨x', ys, bs', a1, a2, a3⟩ := hd _ (Array.getElem_mem_toList (i := 0) (by omega))
    refine ⟨x', ys, bs', a1, ?_, a3⟩
    rw [e2]
    unfold rootOf
    rw [Array.getElem?_eq_getElem (by omega)]
    exact a2
  exact ⟨{
    fri := ⟨x1, xs1, bs1, hd1, hmem1, hf1, hl1⟩
    beta := fun r hr => ⟨(F r).1, (F r).2.1, (F r).2.2, (hF r hr).1,
      fun y hy => hmemB y ((hF r hr).2.2.2.2.1.subset hy), hbflat r hr, (hF r hr).2.2.1⟩
    pow := ⟨x3, xs3, bs3, hd3, hmem3, by rw [hf3, habsB, habsA], hl3⟩
    fri_after := hpre1
    beta_after := fun r hr => ⟨(hF r hr).2.2.2.1, fun s hs => hord s r hs hr⟩
    pow_after := ⟨(List.prefix_append _ _).trans hpre3,
      fun r hr => (hF r hr).2.2.2.2.1.trans hpre3⟩
    fri_eq := hv1
    beta_eq := fun r hr => by
      have := (hF r hr).2.2.2.2.2.1
      simp only [List.size_toArray, List.length_nil, Nat.zero_add] at this
      exact this
    pow_eq := hpow'
    idx_eq := fun j hj => by
      show (sampleIdxs (liftPerm12 π) (logMaxOf proof) numQueries
        (((queryStart proof).run cB).eval (liftPerm12 π)).2).getD j 0 = _
      rw [eQ]
      exact sampleIdxs_stream hS _ hj
    absFri := habs }⟩

end Verifier.V4.Ipm
