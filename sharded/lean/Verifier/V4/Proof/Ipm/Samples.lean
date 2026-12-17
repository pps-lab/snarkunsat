import Verifier.V4.Proof.Ipm.Data
import Verifier.V4.Proof.Hash.Interface
import Verifier.V4.Proof.FieldSpec
import Verifier.V4.Proof.Pcs.Loops

/-!
# The samples of a challenge round

A challenge round starts at a duplex call `x` (or at a call whose whole output is still
buffered) and pops the output rate from the end; when it is exhausted the challenger calls `π`
again with no input.  So sample `n` of the round is `sampleAt π x n`, cell `5 − n % 6` of
`π^(n/6+1) x` — sample `n` of the chain `iterList π (π x) 42` (`sampleL_iterList`).

* `Stream π x n c xs bs`: the challenger after `n` samples of the round started by `x`;
* `sample_stream`: one more sample is `sampleAt π x n`;
* `sample_first`: from a `Ready` state the first sample starts a round at a call `x` that ends a
  duplex chain absorbing exactly everything absorbed so far;
* `sampleEF_stream`: three samples are `ofCoeffs3` of three consecutive `sampleAt`s.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Verifier.V4.Challenger

/-- Sample `n` of a challenge round started by the call `x`: cell `5 − n % 6` of
`π^(n/6 + 1) x`. -/
def sampleAt (π : Equiv.Perm St12) (x : St12) (n : ℕ) : Fp :=
  (π^[n / 6 + 1] x) ⟨5 - n % 6, by omega⟩

theorem iterList_getD (π : Equiv.Perm St12) (a : St12) :
    ∀ (k q : ℕ), q ≤ k → (iterList π a k).getD q 0 = π^[q] a
  | 0, 0, _ => rfl
  | k + 1, 0, _ => rfl
  | k + 1, q + 1, hq => by
    show (iterList π (π a) k).getD q 0 = _
    rw [iterList_getD π (π a) k q (by omega), Function.iterate_succ_apply]
  | 0, q + 1, hq => absurd hq (by omega)

theorem length_iterList (π : Equiv.Perm St12) (a : St12) : ∀ k, (iterList π a k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [iterList, length_iterList π _ k]

theorem sampleL_iterList (π : Equiv.Perm St12) (x : St12) {n : ℕ} (hn : n / 6 ≤ 42) :
    sampleL (iterList π (π x) 42) n = sampleAt π x n := by
  unfold sampleL sampleAt
  rw [dite_eq_left (by omega), iterList_getD π (π x) 42 (n / 6) hn, ← Function.iterate_succ_apply]

/-! ## The sample stream -/

/-- After `n` samples of the round started by `x`: no pending input, and the output buffer is
what is left of `π^(q+1) x`'s rate, the chain's last call being `π^q x`, `n + |out| = 6q + 6`. -/
def Stream (π : Equiv.Perm St12) (x : St12) (n : ℕ) (c : Challenger) (xs : List St12)
    (bs : List (List Fp)) : Prop :=
  ChInv π c xs bs ∧ c.input.size = 0 ∧ ∃ q, xs.getLast? = some (π^[q] x) ∧
    n + c.output.size = 6 * q + 6

theorem duplexing_eval (f : S12 → S12) (c : Challenger) :
    ∃ s : S12, (duplexing c).eval f = ⟨s, #[], #[s.x0, s.x1, s.x2, s.x3, s.x4, s.x5]⟩ :=
  ⟨_, rfl⟩

theorem sample_out_size (f : S12 → S12) (c : Challenger) :
    ((sample.run c).eval f).2.output.size =
      if (!c.input.isEmpty || c.output.isEmpty) = true then 5 else c.output.size - 1 := by
  cases hcond : (!c.input.isEmpty || c.output.isEmpty) with
  | true =>
    rw [sample_run_dup c hcond, Prog.eval_bind]
    obtain ⟨s, hs⟩ := duplexing_eval f c
    rw [hs]
    rfl
  | false =>
    rw [sample_run_nodup c hcond]
    show c.output.pop.size = c.output.size - 1
    exact Array.size_pop

theorem sample_log_dup (f : S12 → S12) (c : Challenger)
    (h : (!c.input.isEmpty || c.output.isEmpty) = true) :
    ((sample.run c).log f).length = 1 := by
  rw [sample_run_dup c h, Prog.log_bind]
  simp only [Prog.log_pure, List.append_nil]
  rfl

theorem sample_log_nodup (f : S12 → S12) (c : Challenger)
    (h : (!c.input.isEmpty || c.output.isEmpty) = false) :
    (sample.run c).log f = [] := by
  rw [sample_run_nodup c h]; rfl

theorem sample_stream {π : Equiv.Perm St12} {x : St12} {n : ℕ} {c : Challenger}
    {xs : List St12} {bs : List (List Fp)} (h : Stream π x n c xs bs) :
    ((sample.run c).eval (liftPerm12 π)).1.toF = sampleAt π x n ∧
      ∃ bs', Stream π x (n + 1) ((sample.run c).eval (liftPerm12 π)).2
        (xs ++ ((sample.run c).log (liftPerm12 π)).map (·.1.toSt)) (bs ++ bs') ∧
        bs'.flatten = [] := by
  obtain ⟨hc, hin, q, hlast, hn⟩ := h
  obtain ⟨xs', bs', y, hc', hlog, -, hy, hlt, hv, hcase⟩ := sample_spec π hc
  have hsz := sample_out_size (liftPerm12 π) c
  have hin' : c.input = #[] := Array.size_eq_zero_iff.1 hin
  have hie : c.input.isEmpty = true := by simp [hin']
  have hnil : c.input.toList.map FE.toF = [] := by simp [hin']
  rw [hlog]
  by_cases h0 : c.output.size = 0
  · -- the output is exhausted: a call with no input, on `π^(q+1) x`
    have hoe : c.output.isEmpty = true := Array.isEmpty_iff_size_eq_zero.2 h0
    have hcond : (!c.input.isEmpty || c.output.isEmpty) = true := by simp [hoe]
    rw [ite_eq_left hcond] at hsz
    rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, rfl, hinp⟩
    · exfalso
      have := sample_log_dup (liftPerm12 π) c hcond
      have h2 := congrArg List.length hlog
      simp only [List.length_map, this, List.length_nil] at h2
      exact absurd h2 (by norm_num)
    · rw [hnil, duplexIn_nil] at hy
      have hst : c.state.toSt = π (π^[q] x) := by
        obtain ⟨-, hs, -⟩ := hc
        rcases hs with ⟨rfl, -, -⟩ | ⟨xs0, z, rfl, -, hz⟩
        · simp at hlast
        · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.some.injEq] at hlast
          rw [← hlast]; exact hz
      rw [hst] at hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at hy
      subst hy
      refine ⟨?_, [c.input.toList.map FE.toF], ⟨hc', by rw [hinp]; rfl, q + 1, ?_, ?_⟩,
        by simp [hnil]⟩
      · rw [hv]
        unfold sampleAt
        have hq : n / 6 = q + 1 := by omega
        have hm : n % 6 = 0 := by omega
        simp only [hsz, hq, hm]
        rw [← Function.iterate_succ_apply' π, ← Function.iterate_succ_apply' π]
        rfl
      · rw [hst, hnil, duplexIn_nil]
        simp [Function.iterate_succ_apply']
      · rw [hsz]; omega
  · have hoe : c.output.isEmpty = false := by
      cases hh : c.output.isEmpty
      · rfl
      · exact absurd (Array.isEmpty_iff_size_eq_zero.1 hh) h0
    have hcond : (!c.input.isEmpty || c.output.isEmpty) = false := by simp [hoe, hie]
    rw [ite_eq_right (by simp [hcond])] at hsz
    rcases hcase with ⟨rfl, rfl, hinp⟩ | ⟨rfl, -, -⟩
    · simp only [List.append_nil] at hy
      rw [hlast] at hy
      obtain rfl := Option.some.inj hy
      refine ⟨?_, [], ⟨by simpa using hc', by rw [hinp]; exact hin, q, by simpa using hlast, ?_⟩,
        rfl⟩
      · rw [hv]
        unfold sampleAt
        have hq : n / 6 = q := by omega
        have hm : 5 - n % 6 = c.output.size - 1 := by omega
        simp only [hsz, hq, hm]
        rw [← Function.iterate_succ_apply' π]
        rfl
      · rw [hsz]; omega
    · exfalso
      have := sample_log_nodup (liftPerm12 π) c hcond
      rw [this] at hlog
      simp at hlog

/-- A state from which a challenge round starts: nothing buffered for output, or a whole fresh
output with nothing pending. -/
def Ready (c : Challenger) (bs : List (List Fp)) : Prop :=
  (c.output.size = 0 ∧ 0 < c.input.size) ∨
    (c.input.size = 0 ∧ c.output.size = 6 ∧ ∃ B0 b, bs = B0 ++ [b] ∧ b ≠ [])

theorem sample_first {π : Equiv.Perm St12} {c : Challenger} {xs : List St12}
    {bs : List (List Fp)} (hc : ChInv π c xs bs) (hr : Ready c bs) :
    ∃ x xs0 bs0, DChain π xs0 x bs0 ∧ bs0.flatten = absorbedTotal c bs ∧
      (∃ B0 b, bs0 = B0 ++ [b] ∧ b ≠ []) ∧
      xs0 ++ [x] <+: xs ++ ((sample.run c).log (liftPerm12 π)).map (·.1.toSt) ∧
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
    refine ⟨_, xs, _, hdc, by simp [absorbedTotal], ⟨bs, _, rfl, ?_⟩, List.prefix_refl _, ?_, ?_⟩
    · intro he
      have := congrArg List.length he
      simp only [List.length_map, Array.length_toList, List.length_nil] at this; omega
    · rw [hv]; unfold sampleAt; simp only [hsz]; rfl
    · refine ⟨_, ⟨hc', by rw [hinp]; rfl, 0, by simp, ?_⟩, by simp [absorbedTotal]⟩
      rw [hsz]
  · -- a whole fresh output: the round started with the chain's last call
    have hc0 := hc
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
    exact ⟨z, xs0, bs, hdc, by simp [absorbedTotal, hpend], ⟨B0, bl, hB, hbl⟩,
      List.prefix_append _ _, hv, bs', hst', by simp [absorbedTotal, hpend, hfl]⟩

theorem toK3_of_samples (a b c : FE) (s : ℕ → Fp) (h0 : a.toF = s 0) (h1 : b.toF = s 1)
    (h2 : c.toF = s 2) :
    (EF3.mk a b c).toK3 = ofCoeffs3 (fun i => s i) := by
  rw [EF3.toK3_eq_ofCoeffs3]
  congr 1
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

open Verifier.V4.Pcs in
theorem sampleEF_stream {π : Equiv.Perm St12} {x : St12} {n : ℕ} {c : Challenger}
    {xs : List St12} {bs : List (List Fp)} (h : Stream π x n c xs bs) :
    ((sampleEF.run c).eval (liftPerm12 π)).1.toK3 = ofCoeffs3 (fun i => sampleAt π x (n + i)) ∧
      ∃ bs', Stream π x (n + 3) ((sampleEF.run c).eval (liftPerm12 π)).2
        (xs ++ ((sampleEF.run c).log (liftPerm12 π)).map (·.1.toSt)) (bs ++ bs') ∧
        bs'.flatten = [] := by
  obtain ⟨v1, b1, h1, f1⟩ := sample_stream h
  obtain ⟨v2, b2, h2, f2⟩ := sample_stream h1
  obtain ⟨v3, b3, h3, f3⟩ := sample_stream h2
  unfold sampleEF
  simp only [T.eval_bind, T.log_bind, T.eval_pure, T.log_pure, List.append_nil, List.map_append,
    List.append_assoc] at h3 ⊢
  refine ⟨?_, b1 ++ b2 ++ b3, by simpa [List.append_assoc] using h3,
    by simp [f1, f2, f3]⟩
  have e1 : n + 1 + 1 = n + 2 := rfl
  rw [e1] at v3
  exact toK3_of_samples _ _ _ (fun j => sampleAt π x (n + j)) v1 v2 v3

theorem chalAt_iter (π : Equiv.Perm St12) (x : St12) {m o : ℕ} (hm : o + 3 ≤ m) (hm' : m ≤ 258) :
    chalAt (fun s : Fin m => sampleL (iterList π (π x) 42) s.val) o =
      ofCoeffs3 (fun i => sampleAt π x (o + i)) := by
  unfold chalAt
  congr 1
  funext i
  rw [dite_eq_left (by omega)]
  exact sampleL_iterList π x (by omega)

theorem chalOf_eq (π : Equiv.Perm St12) (x : St12) :
    chalOf (π x) = ofCoeffs3 (fun i => sampleAt π x (0 + i)) := by
  unfold chalOf
  congr 1
  funext i
  fin_cases i <;> rfl

end Verifier.V4.Ipm
