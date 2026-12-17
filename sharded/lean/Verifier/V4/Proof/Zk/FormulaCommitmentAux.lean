import Verifier.V4.Proof.FormulaCommitment
import Verifier.V4.Proof.Hash.Root
import Verifier.V4.Proof.Zk.Model
import Verifier.V4.Proof.Zk.CommitmentFile

/-!
# Helpers for the ZK transfer lemmas

* `Outs Q R p`: every result of the program `p`, when every permutation call is answered by a
  state satisfying `Q`, satisfies `R`; closed under `bind`, `List.mapM`, `Array.mapM`,
  `List.foldlM` (`Outs.bind`, …);
* `merkleRoot_canon`: a Merkle root is canonical (`DCanon`: its words are below `p`) when the
  permutation's answers are, for they are digests of answers (or zero);
* `AllOut R x`: every result of the oracle algorithm `x` satisfies `R`; `allOut_runWith`: so
  is every result of a program run against the oracle, `eval_canon` the result against
  `liftPerm12 π`; `Bounded.bind_congr_of`: `Bounded.bind_congr` for the results only.
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Verifier Verifier.V4 OracleComp

/-! ## Results of a program -/

/-- Every result of `p`, every call answered by a state satisfying `Q`, satisfies `R`. -/
def Outs {α : Type} (Q : S12 → Prop) (R : α → Prop) : Prog α → Prop
  | .pure a => R a
  | .call _ k => ∀ y, Q y → Outs Q R (k y)

section Outs

variable {α β : Type} {Q : S12 → Prop}

theorem Outs.pure {R : α → Prop} {a : α} (h : R a) : Outs Q R (Pure.pure a : Prog α) := h

theorem Outs.bind {R : α → Prop} {S : β → Prop} {p : Prog α} {f : α → Prog β}
    (hp : Outs Q R p) (hf : ∀ a, R a → Outs Q S (f a)) : Outs Q S (p >>= f) := by
  induction p with
  | pure a => exact hf a hp
  | call s k ih => exact fun y hy => ih y (hp y hy)

theorem Outs.mono {R S : α → Prop} {p : Prog α} (hp : Outs Q R p) (h : ∀ a, R a → S a) :
    Outs Q S p := by
  induction p with
  | pure a => exact h a hp
  | call s k ih => exact fun y hy => ih y (hp y hy)

theorem Outs.perm (s : S12) : Outs Q Q (Prog.perm s) := fun _ hy => hy

theorem Outs.list_mapM {R : β → Prop} (g : α → Prog β) (l : List α)
    (h : ∀ a ∈ l, Outs Q R (g a)) : Outs Q (fun bs => ∀ b ∈ bs, R b) (l.mapM g) := by
  induction l with
  | nil => exact Outs.pure (by simp)
  | cons a l ih =>
    rw [List.mapM_cons]
    refine Outs.bind (h a List.mem_cons_self) fun b hb => ?_
    refine Outs.bind (ih fun x hx => h x (List.mem_cons_of_mem a hx)) fun bs hbs => ?_
    exact Outs.pure (by simpa [hb] using hbs)

theorem Outs.array_mapM {R : β → Prop} (g : α → Prog β) (arr : Array α)
    (h : ∀ a, Outs Q R (g a)) : Outs Q (fun bs => ∀ b ∈ bs, R b) (arr.mapM g) := by
  rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind]
  exact Outs.bind (Outs.list_mapM g _ fun a _ => h a) fun bs hbs =>
    Outs.pure (by simpa using hbs)

theorem Outs.list_foldlM {I : β → Prop} (f : β → α → Prog β) (l : List α) (b : β) (hb : I b)
    (h : ∀ b a, I b → Outs Q I (f b a)) : Outs Q I (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact Outs.bind (h b a hb) fun b' hb' => ih b' hb'

end Outs

/-! ## Canonical digests -/

/-- A digest whose words are canonical (`< p`). -/
def DCanon (d : Digest) : Prop := ∀ w ∈ d.words, w < P

/-- A state whose rate is a canonical digest. -/
def SCanon (s : S12) : Prop := DCanon s.digest

theorem dCanon_mk (a b c d e f : FE) (ha : a.v.toNat < P) (hb : b.v.toNat < P)
    (hc : c.v.toNat < P) (hd : d.v.toNat < P) (he : e.v.toNat < P) (hf : f.v.toNat < P) :
    DCanon ⟨a, b, c, d, e, f⟩ := by
  intro w hw
  simp only [Digest.words, Digest.toList, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem zero_lt_P : (0 : Nat) < P := by unfold P; omega

theorem dCanon_default : DCanon default :=
  dCanon_mk _ _ _ _ _ _ zero_lt_P zero_lt_P zero_lt_P zero_lt_P zero_lt_P zero_lt_P

theorem FE.zero_canon : FE.zero.v.toNat < P := by
  show (0 : UInt64).toNat < P
  exact zero_lt_P

theorem FE.ofF_canon (a : Fp) : (FE.ofF a).v.toNat < P := by
  show ((a.val % P).toUInt64).toNat < P
  have h1 : a.val % P < P := Nat.mod_lt _ (by unfold P; omega)
  have h2 : P < 2 ^ 64 := by unfold P; omega
  have h3 : a.val % P < UInt64.size := by unfold UInt64.size; omega
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' h3]
  exact h1

theorem sCanon_ofSt (y : St12) : SCanon (S12.ofSt y) :=
  dCanon_mk _ _ _ _ _ _ (FE.ofF_canon _) (FE.ofF_canon _) (FE.ofF_canon _) (FE.ofF_canon _)
    (FE.ofF_canon _) (FE.ofF_canon _)

theorem sCanon_zero : SCanon S12.zero :=
  dCanon_mk _ _ _ _ _ _ FE.zero_canon FE.zero_canon FE.zero_canon FE.zero_canon FE.zero_canon
    FE.zero_canon

theorem hashList_canon (xs : List FE) : Outs SCanon DCanon (hashList xs) := by
  unfold hashList
  exact Outs.bind (Outs.list_foldlM (I := SCanon) _ _ _ sCanon_zero fun _ _ _ => Outs.perm _)
    fun s hs => Outs.pure hs

theorem compress_canon (l r : Digest) : Outs SCanon DCanon (compress l r) := by
  unfold compress
  exact Outs.bind (Outs.perm _) fun s hs => Outs.pure hs

theorem getD_canon {l : Array Digest} (h : ∀ d ∈ l, DCanon d) (i : Nat) :
    DCanon (l.getD i default) := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < l.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (Array.getElem_mem hi)
  · rw [Array.getElem?_eq_none (by omega), Option.getD_none]
    exact dCanon_default

/-- **A Merkle root is canonical** when the permutation's answers are. -/
theorem merkleRoot_canon (mats : List (Array (Array FE))) :
    Outs SCanon DCanon (merkleRoot mats) := by
  rw [Hash.merkleRoot_eq]
  refine Outs.bind (R := fun st : Array Digest × ℕ => ∀ d ∈ st.1, DCanon d) ?_
    fun _ hst => Outs.pure (getD_canon hst 0)
  refine Outs.bind (Outs.array_mapM _ _ fun r => hashList_canon _) fun l0 hl0 => ?_
  refine Outs.list_foldlM _ _ _ hl0 fun st _ _ => ?_
  unfold Hash.mrStep
  refine Outs.bind (Outs.array_mapM _ _ fun i => ?_) fun l hl => Outs.pure hl
  refine Outs.bind (compress_canon _ _) fun d hd => ?_
  split
  · exact Outs.bind (hashList_canon _) fun g _ => compress_canon _ _
  · exact Outs.pure hd

/-! ## Against a function, against the oracle -/

theorem Outs.eval {α : Type} {Q : S12 → Prop} {R : α → Prop} {p : Prog α} (hp : Outs Q R p)
    (f : S12 → S12) (hf : ∀ s, Q (f s)) : R (p.eval f) := by
  induction p with
  | pure a => exact hp
  | call s k ih => exact ih (f s) (hp (f s) (hf s))

/-- Every result of the oracle algorithm satisfies `R`. -/
def AllOut {D α : Type} (R : α → Prop) : OracleComp D α → Prop
  | .pure a => R a
  | .query _ k => ∀ y, AllOut R (k y)

theorem Outs.allOut_runWith {α : Type} {R : α → Prop} {p : Prog α} (hp : Outs SCanon R p) :
    AllOut R (p.runWith oraclePerm12) := by
  induction p with
  | pure a => exact hp
  | call s k ih =>
    show AllOut R (OracleComp.query (.fwd s.toSt) fun y => (k (S12.ofSt y)).runWith oraclePerm12)
    exact fun y => ih _ (hp _ (sCanon_ofSt y))

/-- `Bounded.bind_congr`, passing from `f a` to `g a` only for the results `a` of `x`. -/
theorem Bounded.bind_congr_of {D α β : Type} {R : α → Prop} {x : OracleComp D α}
    {f g : α → OracleComp D β} {n : ℕ} (hx : AllOut R x)
    (hfg : ∀ a m, R a → (f a).Bounded m → (g a).Bounded m) (h : (x >>= f).Bounded n) :
    (x >>= g).Bounded n := by
  induction x generalizing n with
  | pure a => exact hfg a n hx h
  | query q k ih =>
    rw [bind_query'] at h ⊢
    match n, h with
    | 0, h => exact h.elim
    | n + 1, h => exact fun y => ih y (hx y) (h y)

/-- The commitment of an opening is canonical against `liftPerm12 π`. -/
theorem zkCommit_eval_canon (π : Equiv.Perm St12) (o : ZkOpening) :
    DCanon ((zkCommitProg o).eval (liftPerm12 π)) :=
  (merkleRoot_canon _).eval _ fun _ => sCanon_ofSt _

/-- Every root an oracle-answered commitment returns is canonical. -/
theorem zkCommit_allOut (o : ZkOpening) :
    AllOut DCanon ((zkCommitProg o).runWith oraclePerm12) :=
  (merkleRoot_canon _).allOut_runWith

/-! ## The calls of a commitment -/

theorem hashList_log_pos (f : S12 → S12) (xs : List FE) (h : xs ≠ []) :
    0 < ((hashList xs).log f).length := by
  unfold hashList
  rw [chunks]
  simp only [show ¬(6 = 0 ∨ xs = []) from by simp [h], dite_false, List.foldlM_cons,
    bind_assoc, Prog.log_bind, Prog.log_perm, List.length_append, List.length_cons]
  omega

/-- A Merkle root over `mats` makes a call per leaf, when every leaf row is nonempty. -/
theorem merkleRoot_log_ge (f : S12 → S12) (mats : List (Array (Array FE)))
    (h : ∀ r < Hash.mrMax mats, Hash.mrRows mats (Hash.mrMax mats) r ≠ []) :
    Hash.mrMax mats ≤ ((merkleRoot mats).log f).length := by
  rw [Hash.merkleRoot_eq, Prog.log_bind, Prog.log_bind, Hash.mrLeaves, Hash.range_mapM_log]
  simp only [List.length_append, List.length_flatMap]
  have := List.length_le_sum_of_one_le
    ((List.range (Hash.mrMax mats)).map fun r => ((hashList (Hash.mrRows mats (Hash.mrMax mats)
      r)).log f).length) (by
        intro i hi
        simp only [List.mem_map, List.mem_range] at hi
        obtain ⟨r, hr, rfl⟩ := hi
        exact hashList_log_pos f _ (h r hr))
  simp only [List.length_map, List.length_range] at this
  omega

theorem zkOpening_leaves_size (o : ZkOpening) : o.leaves.size = 2 ^ (o.logHeight + 2) := by
  simp [ZkOpening.leaves]

/-- **The commitment of an opening makes a call per leaf**: at least `2^(lh + 2)`. -/
theorem zkCommit_log_ge (f : S12 → S12) (o : ZkOpening) :
    2 ^ (o.logHeight + 2) ≤ ((zkCommitProg o).log f).length := by
  have hmax : Hash.mrMax [o.leaves] = 2 ^ (o.logHeight + 2) := by
    simp [Hash.mrMax, zkOpening_leaves_size]
  rw [← hmax]
  refine merkleRoot_log_ge f _ fun r hr => ?_
  rw [hmax] at hr ⊢
  have ht : Verifier.tallestFirst [2 ^ (o.logHeight + 2)] = [(0, 2 ^ (o.logHeight + 2))] := by
    simp [Verifier.tallestFirst]
  simp only [Hash.mrRows, List.map_cons, List.map_nil, zkOpening_leaves_size, ht]
  simp [ZkOpening.leaves, hr, ZkOpening.saltRow, saltElems]

end Verifier.V4.Zk
