import Verifier.V4.Proof.Ipm.Star
import Verifier.V4.Proof.Ipm.Outs
import Verifier.V4.Proof.Ipm.NotBad

/-!
# Reading a round's data off the history: chains, outputs, committed rows

`dchain_unique`, `outAt_chain` (an earlier output of the chain is read correctly from a later
call's history), `leafRow_prefix`/`inputAt_prefix` (rows of roots created before the call are
the trace's), `batch_input_eq` (the batch data's committed rows are the shard's `cStar`).
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Verifier.V4.Pcs

theorem leafRow_prefix {h t : Hist 6} (hp : h <+: t) {root : Blk 6} (hr : ∃ i, rootIdx h root = some i)
    (dims : List (ℕ × ℕ)) (s b j : ℕ) : leafRow h root dims s b j = leafRow t root dims s b j := by
  obtain ⟨i, hi⟩ := hr
  have e : extractC h root dims = extractC t root dims :=
    funext fun idx => extractC_prefix hp hi dims idx
  unfold leafRow
  rw [e]

theorem inputAt_prefix {h t : Hist 6} (hp : h <+: t) (OC : List RoundClaim) (roots : ℕ → Blk 6)
    {a : ℕ} (hr : ∃ i, rootIdx h (roots a) = some i) :
    inputAt h OC roots a = inputAt t OC roots a := by
  funext b j
  unfold inputAt
  exact leafRow_prefix hp hr _ _ _ _

theorem inputAt_roots (h : Hist 6) (OC : List RoundClaim) {r1 r2 : ℕ → Blk 6} {a : ℕ}
    (he : r1 a = r2 a) : inputAt h OC r1 a = inputAt h OC r2 a := by
  funext b j; unfold inputAt; rw [he]

/-- **The batch data's committed rows are the shard's.** -/
theorem batch_input_eq {sh : Shard} {p : EF3 × EF3} {rest : List Fp}
    (S : ShapeSizes sh.spec sh.proof) (hc : sh.proof.mainCommit.size = 1) {h t : Hist 6}
    (hp : h <+: t) {bs : List (List Fp)} (hbs : bs.flatten = encPreAlpha sh p ++ rest)
    (zeta : EF3) {a : ℕ}
    (hroot : (batchData h bs).roots a = rootOf ((openingClaims sh zeta).getD a default).commit)
    (hr : ∃ i, rootIdx h (rootOf ((openingClaims sh zeta).getD a default).commit) = some i) :
    ((batchData h bs).C h).input a = (cStar t sh zeta).input a := by
  show inputAt h (batchData h bs).OC (batchData h bs).roots a =
    inputAt t (openingClaims sh zeta) (fun a => rootOf ((openingClaims sh zeta).getD a default).commit) a
  have hS := bd_S sh p rest hc h bs hbs S.db_size S.db_le
  have hw := bd_w sh p rest hc h bs hbs
  have hdb : bDb bs.flatten 0 = fun i => sh.proof.degreeBits[i]! := by
    have := congrArg ShardShape.db hS
    exact this
  have hOC : (batchData h bs).OC = skelClaims sh.spec.withInput (fun i => sh.proof.degreeBits[i]!)
      (batchData h bs).zeta := by
    show skelClaims (bW bs.flatten 0) (bDb bs.flatten 0) _ = _
    rw [hdb, show bW bs.flatten 0 = sh.spec.withInput from hw]
    rfl
  rw [hOC, inputAt_dimPart (dimPart_skel S _ zeta), inputAt_roots h _ (r2 := fun a => rootOf ((openingClaims sh zeta).getD a default).commit) hroot,
    inputAt_prefix hp _ _ hr]

section Trace

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **A call's chain is unique.** -/
theorem dchain_unique {xs xs' : List St12} {x : St12} {bs bs' : List (List Fp)}
    (h1 : DChain π xs x bs) (h2 : DChain π xs' x bs') (hin1 : ∀ y ∈ xs ++ [x], y ∈ t.map inp)
    (hin2 : ∀ y ∈ xs' ++ [x], y ∈ t.map inp) : bs = bs' := by
  have a1 := (duplex_timing ht hnc h1 hin1).2.2.2.2
  have a2 := (duplex_timing ht hnc h2 hin2).2.2.2.2
  rw [a1] at a2; exact Option.some.inj a2

omit ht hnc in
theorem mem_take_inp {y : St12} {m : ℕ} (hy : y ∈ t.map inp) (hlt : firstIdx t y < m) :
    y ∈ (t.take m).map inp := by
  have hl := firstIdx_lt hy
  refine List.mem_map.2 ⟨t[firstIdx t y], ?_, inp_firstIdx hy⟩
  exact List.mem_iff_getElem.2 ⟨firstIdx t y, by simp; omega, by simp⟩

/-- **An earlier output of a chain, read off the history of a later call.** -/
theorem outAt_chain {xs : List St12} {x : St12} {bs : List (List Fp)} (hc : DChain π xs x bs)
    (hin : ∀ y ∈ xs ++ [x], y ∈ t.map inp) {ys : List St12} {y : St12} {bs' : List (List Fp)}
    (hc' : DChain π ys y bs') (hpre : ys ++ [y] <+: xs) (hlast : ∃ B0 b, bs' = B0 ++ [b] ∧ b ≠ []) :
    outAt (t.take (firstIdx t x)) bs bs'.flatten.length = π y := by
  have hy : y ∈ xs := hpre.subset (by simp)
  have hinY : ∀ z ∈ ys ++ [y], z ∈ t.map inp := fun z hz =>
    hin z (List.mem_append_left _ (hpre.subset hz))
  -- the chain of `y` inside `x`'s
  obtain ⟨zs, cs, hzc, hzpre, hcs⟩ := dchain_prefix hc y (by simp [hy])
  have hzin : ∀ z ∈ zs ++ [y], z ∈ t.map inp := fun z hz => hin z (hzpre.subset hz)
  have hcs' : cs = bs' := dchain_unique ht hnc hzc hc' hzin hinY
  subst hcs'
  have hord := (duplex_timing ht hnc hc hin).2.2.2.1
  obtain ⟨B0, b, rfl, hb⟩ := hlast
  unfold outAt
  rw [prefixWithLen_eq hcs (by simp) (by simpa using hb)]
  simp only [Option.bind_some]
  rw [runH_dchain (fun e he => ht e (List.mem_of_mem_take he)) hzc (fun z hz => mem_take_inp
    (hzin z hz) (hord z ?_))]
  · rfl
  · -- every call of `y`'s chain is a call of `x`'s chain before `x`
    have hyx : y ≠ x := by
      intro he; subst he
      exact absurd (hord y hy) (lt_irrefl _)
    have hsub : zs ++ [y] <+: xs := by
      have hle := hzpre.length_le
      simp only [List.length_append, List.length_singleton] at hle
      rcases Nat.lt_or_ge zs.length xs.length with hlt | hge
      · exact List.prefix_of_prefix_length_le hzpre (List.prefix_append xs [x])
          (by simp only [List.length_append, List.length_singleton]; omega)
      · have heq : zs ++ [y] = xs ++ [x] :=
          hzpre.eq_of_length (by simp only [List.length_append, List.length_singleton]; omega)
        exact absurd (List.append_inj' heq rfl).2 (by simp [hyx])
    exact hsub.subset hz

end Trace

end Verifier.V4.Ipm
