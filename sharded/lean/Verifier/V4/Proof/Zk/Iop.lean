import Verifier.V4.Proof.Zk.Model

/-!
# The ZK AIRs as the IOP proof reads them

The ZK analogue of `V4/Proof/BridgeAirs.lean` and of the `polyAssign` facts of
`V4/Proof/Iop.lean`/`Counting.lean`, over `Zk/Model.lean`:

* the syntactic facts about the nine ZK AIRs (`zkShardAirs true ++ zkShardAirs false`) the IOP
  proof uses, each decided once and transported to a shard's instance positions: base
  constraints gated, every `zkConstraints` variable in range, lookups well formed, nonempty,
  unpacked (one tuple), tuple widths by bus (`zkBusLen`: ANCHOR 1, COPY 4, MEM 4, RANGE 1),
  `degMulZk ≤ 3` (with `mask` **heavy**), at most `40` constraints, main width `≥ 3`;
* `Var.heavyZk`/`Expr.degMulZk`: the degree count with `mask` heavy (`maskPolyK3` is a
  degree-`< 2n` polynomial), and `Expr.natDegree_eval_le_zk`;
* `polyAssignZk` agrees with `polyAssign` away from `mask` and `γ`, and reads neither the
  quotient chunks nor `α`, `ζ` (`polyAssignZk_round`).
-/

set_option autoImplicit false

namespace Verifier.V4.Zk

open Polynomial Soundness.Model Verifier Verifier.V4

/-! ## Degree count with `mask` heavy -/

/-- The variables whose polynomials carry degree in the ZK assignment: `Var.heavy` and
`mask`. -/
def _root_.Verifier.Var.heavyZk : Var → Bool
  | .main _ _ => true
  | .pre _ _ => true
  | .perm _ _ => true
  | .isFirst => true
  | .isLast => true
  | .isTrans => true
  | .mask => true
  | _ => false

/-- A syntactic degree multiple with `mask` heavy. -/
def _root_.Verifier.Expr.degMulZk : Expr → ℕ
  | .var v => if v.heavyZk then 1 else 0
  | .const _ => 0
  | .add a b => max a.degMulZk b.degMulZk
  | .sub a b => max a.degMulZk b.degMulZk
  | .mul a b => a.degMulZk + b.degMulZk
  | .neg a => a.degMulZk

theorem _root_.Verifier.Expr.natDegree_eval_le_zk {F : Type} [CommRing F] (ρ : Var → F[X]) (d : ℕ)
    (hρ : ∀ v, (ρ v).natDegree ≤ (if v.heavyZk then 1 else 0) * d) (e : Expr) :
    (e.eval ρ).natDegree ≤ e.degMulZk * d := by
  induction e with
  | var v => simpa [Expr.eval, Expr.degMulZk] using hρ v
  | const c => simp [Expr.eval, Expr.degMulZk]
  | add a b iha ihb =>
    simp only [Expr.eval, Expr.degMulZk]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact iha.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact ihb.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  | sub a b iha ihb =>
    simp only [Expr.eval, Expr.degMulZk]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact iha.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact ihb.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  | mul a b iha ihb =>
    simp only [Expr.eval, Expr.degMulZk, add_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add iha ihb)
  | neg a iha => simpa [Expr.eval, Expr.degMulZk] using iha

/-! ## Bus widths -/

/-- The tuple width of each ZK bus: ANCHOR `0` (1), COPY `1` (4), MEM `2` (4), RANGE `3` (1). -/
def zkBusLen : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 4
  | _ => 1

theorem zkBusLen_le (b : ℕ) : zkBusLen b ≤ 4 := by
  unfold zkBusLen; split <;> omega

/-! ## Decided facts over the nine ZK AIRs -/

/-- Every ZK AIR of a shard is one of the nine. -/
theorem iop_air_mem {w : Bool} {i : ℕ} (hi : i < (zkShardAirs w).length) :
    (zkShardAirs w).getD i default ∈ zkShardAirs true ++ zkShardAirs false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  cases w
  · exact List.mem_append_right _ (List.getElem_mem hi)
  · exact List.mem_append_left _ (List.getElem_mem hi)

theorem iop_all_base_gated : ∀ a ∈ zkShardAirs true ++ zkShardAirs false,
    ∀ C ∈ a.base, gatedOK C = true := by decide

theorem iop_all_valid : ∀ a ∈ zkShardAirs true ++ zkShardAirs false,
    ∀ C ∈ zkConstraints a, C.varsOK (validVar a) = true := by decide

theorem iop_all_lookups_wf : ∀ a ∈ zkShardAirs true ++ zkShardAirs false, ∀ l ∈ a.lookups,
    l.mults.length = l.tuples.length ∧ (∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK baseVar = true) ∧
      ∀ m ∈ l.mults, m.varsOK baseVar = true := by decide

theorem iop_all_lookups_nonempty : ∀ a ∈ zkShardAirs true ++ zkShardAirs false,
    a.lookups ≠ [] := by decide

theorem iop_all_lookups_small : ∀ a ∈ zkShardAirs true ++ zkShardAirs false, ∀ l ∈ a.lookups,
    l.tuples.length = 1 := by decide

theorem iop_all_tupleWidth : ∀ a ∈ zkShardAirs true ++ zkShardAirs false, ∀ l ∈ a.lookups,
    ∀ t ∈ l.tuples, l.bus ≤ 3 ∧ t.length = zkBusLen l.bus := by decide

theorem iop_all_degMulZk : ∀ a ∈ zkShardAirs true ++ zkShardAirs false,
    ∀ e ∈ zkConstraints a, e.degMulZk ≤ 3 := by decide

theorem iop_all_constraints_le : ∀ a ∈ zkShardAirs true ++ zkShardAirs false,
    (zkConstraints a).length ≤ 40 := by decide

theorem iop_all_mainWidth : ∀ a ∈ zkShardAirs true ++ zkShardAirs false,
    3 ≤ a.mainWidth := by decide

theorem iop_shardAirs_length_le (w : Bool) : (zkShardAirs w).length ≤ 5 := by
  cases w <;> decide

/-! ## The same at a shard's instance positions -/

section
variable {w : Bool} {i : ℕ} (hi : i < (zkShardAirs w).length)
include hi

theorem iop_base_gated : ∀ C ∈ ((zkShardAirs w).getD i default).base, gatedOK C = true :=
  iop_all_base_gated _ (iop_air_mem hi)

theorem iop_valid : ∀ C ∈ zkConstraints ((zkShardAirs w).getD i default),
    C.varsOK (validVar ((zkShardAirs w).getD i default)) = true :=
  iop_all_valid _ (iop_air_mem hi)

theorem iop_lookups_wf : ∀ l ∈ ((zkShardAirs w).getD i default).lookups,
    l.mults.length = l.tuples.length ∧ (∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK baseVar = true) ∧
      ∀ m ∈ l.mults, m.varsOK baseVar = true :=
  iop_all_lookups_wf _ (iop_air_mem hi)

theorem iop_lookups_nonempty : ((zkShardAirs w).getD i default).lookups ≠ [] :=
  iop_all_lookups_nonempty _ (iop_air_mem hi)

theorem iop_lookups_small : ∀ l ∈ ((zkShardAirs w).getD i default).lookups,
    l.tuples.length = 1 :=
  iop_all_lookups_small _ (iop_air_mem hi)

theorem iop_tupleWidth : ∀ l ∈ ((zkShardAirs w).getD i default).lookups,
    ∀ t ∈ l.tuples, l.bus ≤ 3 ∧ t.length = zkBusLen l.bus :=
  iop_all_tupleWidth _ (iop_air_mem hi)

theorem iop_degMulZk : ∀ e ∈ zkConstraints ((zkShardAirs w).getD i default), e.degMulZk ≤ 3 :=
  iop_all_degMulZk _ (iop_air_mem hi)

theorem iop_constraints_le : (zkConstraints ((zkShardAirs w).getD i default)).length ≤ 40 :=
  iop_all_constraints_le _ (iop_air_mem hi)

theorem iop_mainWidth : 3 ≤ ((zkShardAirs w).getD i default).mainWidth :=
  iop_all_mainWidth _ (iop_air_mem hi)

end

/-! ## `polyAssignZk` -/

/-- Away from `mask` and `γ`, the ZK assignment is `polyAssign`. -/
theorem polyAssignZk_of_ne (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk)
    (i : ℕ) (v : Var) (hm : v ≠ .mask) (hg : v ≠ .gamma) :
    polyAssignZk O S τ ch i v = polyAssign O S τ ⟨ch.alphaL, ch.betaL, ch.alpha, ch.zeta⟩ i v := by
  cases v <;> first | rfl | exact absurd rfl hm | exact absurd rfl hg

/-- On base variables the ZK assignment is `polyAssign`. -/
theorem polyAssignZk_base (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk)
    (i : ℕ) (v : Var) (hv : baseVar v = true) :
    polyAssignZk O S τ ch i v = polyAssign O S τ ⟨ch.alphaL, ch.betaL, ch.alpha, ch.zeta⟩ i v :=
  polyAssignZk_of_ne O S τ ch i v (by rintro rfl; exact Bool.noConfusion hv)
    (by rintro rfl; exact Bool.noConfusion hv)

/-- The ZK AIR variables read neither the quotient chunks nor `α`, `ζ`. -/
theorem polyAssignZk_round (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3Zk)
    (i : ℕ) :
    polyAssignZk O S τ ch i =
      polyAssignZk ⟨O.main, O.pre, O.perm, fun _ _ _ => 0⟩ S τ
        ⟨ch.alphaL, ch.betaL, ch.gamma, 0, 0⟩ i := by
  funext v
  cases v <;> rfl

/-- The mask offset is a three-coordinate extension column of main columns. -/
theorem natDegree_maskPolyK3_le (O : Oracles) (S : ShardShape) (i d : ℕ)
    (hmain : ∀ c, (O.main i c).natDegree ≤ d) : (maskPolyK3 O S i).natDegree ≤ d :=
  natDegree_ext3_le (fun k => O.main i ((S.air i).mainWidth - 3 + k)) d fun _ => hmain _

/-- The ZK AIR variables at degree `≤ d` committed polynomials, `2^{db} ≤ d`
(selectors at the trace height `2^{db}`, columns and the mask at the committed degree `d`). -/
theorem natDegree_polyAssignZk_le (O : Oracles) (S : ShardShape) (τ : ℕ → K3)
    (ch : ChallengesK3Zk) (i d : ℕ) (hd : 2 ^ S.db i ≤ d)
    (hmain : ∀ c, (O.main i c).natDegree ≤ d) (hpre : ∀ c, (O.pre i c).natDegree ≤ d)
    (hperm : ∀ k, (O.perm i k).natDegree ≤ d) (v : Var) :
    (polyAssignZk O S τ ch i v).natDegree ≤ (if v.heavyZk then 1 else 0) * d := by
  have hpc : ∀ c, (permColK3 O i c).natDegree ≤ d := fun c =>
    natDegree_ext3_le _ _ fun k => hperm _
  cases v with
  | main nx c =>
    cases nx
    · simpa [polyAssignZk, polyAssign, Var.heavyZk] using
        (natDegree_liftK3_le _).trans (hmain c)
    · simpa [polyAssignZk, polyAssign, Var.heavyZk] using
        (natDegree_shiftK3_le _ _).trans ((natDegree_liftK3_le _).trans (hmain c))
  | pre nx c =>
    cases nx
    · simpa [polyAssignZk, polyAssign, Var.heavyZk] using
        (natDegree_liftK3_le _).trans (hpre c)
    · simpa [polyAssignZk, polyAssign, Var.heavyZk] using
        (natDegree_shiftK3_le _ _).trans ((natDegree_liftK3_le _).trans (hpre c))
  | perm nx c =>
    cases nx
    · simpa [polyAssignZk, polyAssign, Var.heavyZk] using hpc c
    · simpa [polyAssignZk, polyAssign, Var.heavyZk] using (natDegree_shiftK3_le _ _).trans (hpc c)
  | pub k => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | isFirst =>
    simpa [polyAssignZk, polyAssign, Var.heavyZk] using (natDegree_lagSel3_le _ _).trans hd
  | isLast =>
    simpa [polyAssignZk, polyAssign, Var.heavyZk] using (natDegree_lagSel3_le _ _).trans hd
  | isTrans =>
    exact (natDegree_X_sub_C_le (R := K3) _).trans
      (by simpa [Var.heavyZk] using Nat.one_le_two_pow.trans hd)
  | beta => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | busPrefix b => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | terminal => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | mask =>
    simpa [polyAssignZk, Var.heavyZk] using natDegree_maskPolyK3_le O S i d hmain
  | gamma => exact (natDegree_C _).le.trans (Nat.zero_le _)

end Verifier.V4.Zk
