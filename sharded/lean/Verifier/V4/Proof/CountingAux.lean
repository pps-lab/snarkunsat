import Verifier.V4.Proof.BridgeAirs
import Verifier.Proof.CountingAux

/-!
# Degree bounds for the v4 identity polynomial

The v4 copies of the degree lemmas of `Verifier/Proof/CountingAux.lean`, over `K3`: when
every committed polynomial of instance `i` has degree `≤ 2^{db i}` (`LowDegree`), every
AIR variable has degree `≤ 2^{db i}` (columns, three-coordinate extension columns, shifts,
selectors), every constraint has syntactic degree multiple `≤ 4` (decided per AIR), so
`numPoly` has degree `≤ 4·2^{db}`, and `quotPoly` (`≤ 2` chunks) `≤ 3·2^{db}`; hence
`natDegree (idPoly …) ≤ 4 · 2^{db}`.

The chunk-selector bounds are stated for every number of chunks `2^lc`
(`natDegree_zpPoly3_le_of_lt`: `(2^lc − 1)·2^db` for an index `c < 2^lc`;
`natDegree_zpPoly3_le_pow`: `2^lc·2^db` for any `c`; `natDegree_sum_zpPoly3_mul_le`,
`natDegree_quotPoly_le_gen`), with the ZK four-chunk instance
`natDegree_sum_zpPoly3_mul_le_four` (`≤ 5·2^db`); the non-ZK statements
(`natDegree_zpPoly3_le`, `lc ≤ 1`; `natDegree_quotPoly_le`) are corollaries.  The generic counting lemmas (`card_filter_*`,
`card_filter_le_natDegree`, `card_bad_fold_le`, `Expr.degMul`, …) are in `Verifier/Proof/`.
-/

namespace Verifier.V4

open Polynomial Soundness.Model Verifier

theorem natDegree_liftK3_le (p : Fp[X]) : (liftK3 p).natDegree ≤ p.natDegree :=
  natDegree_map_le

theorem natDegree_shiftK3_le (db : ℕ) (p : K3[X]) : (shiftK3 db p).natDegree ≤ p.natDegree := by
  unfold shiftK3
  refine natDegree_comp_le.trans ?_
  have : (C (ι3 (ωF db)) * X : K3[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc p.natDegree * (C (ι3 (ωF db)) * X : K3[X]).natDegree ≤ p.natDegree * 1 :=
        Nat.mul_le_mul_left _ this
    _ = p.natDegree := mul_one _

theorem natDegree_lagSel3_le (r : K3) (n : ℕ) : (lagSel3 r n).natDegree ≤ n := by
  unfold lagSel3
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hk).le

/-- A three-coordinate extension column has the degree of its coordinates. -/
theorem natDegree_ext3_le (q : ℕ → Fp[X]) (d : ℕ) (hq : ∀ k, (q k).natDegree ≤ d) :
    (∑ k ∈ Finset.range 3, liftK3 (q k) * C (ω3 ^ k)).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_mul_C_le _ _).trans ((natDegree_liftK3_le _).trans (hq k))

theorem natDegree_polyAssign_le (O : Oracles) (S : ShardShape) (τ : ℕ → K3) (ch : ChallengesK3)
    (i : ℕ) (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ S.db i)
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ S.db i)
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ S.db i) (v : Var) :
    (polyAssign O S τ ch i v).natDegree ≤ (if v.heavy then 1 else 0) * 2 ^ S.db i := by
  have hpc : ∀ c, (permColK3 O i c).natDegree ≤ 2 ^ S.db i := fun c =>
    natDegree_ext3_le _ _ fun k => hperm _
  cases v with
  | main nx c =>
    cases nx
    · simpa [polyAssign, Var.heavy] using (natDegree_liftK3_le _).trans (hmain c)
    · simpa [polyAssign, Var.heavy] using
        (natDegree_shiftK3_le _ _).trans ((natDegree_liftK3_le _).trans (hmain c))
  | pre nx c =>
    cases nx
    · simpa [polyAssign, Var.heavy] using (natDegree_liftK3_le _).trans (hpre c)
    · simpa [polyAssign, Var.heavy] using
        (natDegree_shiftK3_le _ _).trans ((natDegree_liftK3_le _).trans (hpre c))
  | perm nx c =>
    cases nx
    · simpa [polyAssign, Var.heavy] using hpc c
    · simpa [polyAssign, Var.heavy] using (natDegree_shiftK3_le _ _).trans (hpc c)
  | pub k => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | isFirst => simpa [polyAssign, Var.heavy] using natDegree_lagSel3_le _ _
  | isLast => simpa [polyAssign, Var.heavy] using natDegree_lagSel3_le _ _
  | isTrans =>
    exact (natDegree_X_sub_C_le (R := K3) _).trans (by simpa [Var.heavy] using Nat.one_le_two_pow)
  | beta => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | busPrefix b => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | terminal => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | mask => exact (natDegree_C _).le.trans (Nat.zero_le _)
  | gamma => exact (natDegree_C _).le.trans (Nat.zero_le _)

theorem natDegree_vanPoly3_le' (s : Fp) (db : ℕ) : (vanPoly3 s db).natDegree ≤ 2 ^ db := by
  unfold vanPoly3
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_pow_le.trans ?_
  have : (C (ι3 s⁻¹) * X : K3[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc 2 ^ db * (C (ι3 s⁻¹) * X : K3[X]).natDegree ≤ 2 ^ db * 1 := Nat.mul_le_mul_left _ this
    _ = 2 ^ db := mul_one _

/-- The chunk-selector polynomial `zp_c` is a product of `2^lc − 1` vanishing polynomials of
degree `2^db` when `c` is one of the `2^lc` chunk indices: `natDegree ≤ (2^lc − 1)·2^db`, for
every number of chunks (the ZK quotient has `lc = 2`, four chunks: `≤ 3·2^db`). -/
theorem natDegree_zpPoly3_le_of_lt (db lc c : ℕ) (hc : c < 2 ^ lc) :
    (zpPoly3 db lc c).natDegree ≤ (2 ^ lc - 1) * 2 ^ db := by
  unfold zpPoly3
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ (Finset.range (2 ^ lc)).erase c, (vanPoly3 (chunkShift db lc j) db *
        C ((vanPoly3 (chunkShift db lc j) db).eval (ι3 (chunkShift db lc c)))⁻¹).natDegree
      ≤ ∑ _j ∈ (Finset.range (2 ^ lc)).erase c, 2 ^ db :=
        Finset.sum_le_sum fun j _ =>
          (natDegree_mul_C_le _ _).trans (natDegree_vanPoly3_le' _ _)
    _ = ((Finset.range (2 ^ lc)).erase c).card * 2 ^ db := by simp
    _ = (2 ^ lc - 1) * 2 ^ db := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range]

/-- The chunk-selector polynomial for an arbitrary index `c` (in range or not):
`natDegree ≤ 2^lc · 2^db`. -/
theorem natDegree_zpPoly3_le_pow (db lc c : ℕ) :
    (zpPoly3 db lc c).natDegree ≤ 2 ^ lc * 2 ^ db := by
  unfold zpPoly3
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ (Finset.range (2 ^ lc)).erase c, (vanPoly3 (chunkShift db lc j) db *
        C ((vanPoly3 (chunkShift db lc j) db).eval (ι3 (chunkShift db lc c)))⁻¹).natDegree
      ≤ ∑ _j ∈ (Finset.range (2 ^ lc)).erase c, 2 ^ db :=
        Finset.sum_le_sum fun j _ =>
          (natDegree_mul_C_le _ _).trans (natDegree_vanPoly3_le' _ _)
    _ = ((Finset.range (2 ^ lc)).erase c).card * 2 ^ db := by simp
    _ ≤ 2 ^ lc * 2 ^ db := by
        refine Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans ?_)
        rw [Finset.card_range]

/-- The non-ZK statement (`lc ≤ 1`), a corollary of `natDegree_zpPoly3_le_pow`. -/
theorem natDegree_zpPoly3_le (db lc c : ℕ) (hlc : lc ≤ 1) :
    (zpPoly3 db lc c).natDegree ≤ 2 * 2 ^ db := by
  refine (natDegree_zpPoly3_le_pow db lc c).trans (Nat.mul_le_mul_right _ ?_)
  calc 2 ^ lc ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hlc
    _ = 2 := by norm_num

/-- **A quotient recomposed from `2^lc` chunks of degree `≤ D`** has degree
`≤ (2^lc − 1)·2^db + D`, for every `lc`. -/
theorem natDegree_sum_zpPoly3_mul_le (db lc : ℕ) (q : ℕ → K3[X]) (D : ℕ)
    (hq : ∀ c < 2 ^ lc, (q c).natDegree ≤ D) :
    (∑ c ∈ Finset.range (2 ^ lc), zpPoly3 db lc c * q c).natDegree ≤
      (2 ^ lc - 1) * 2 ^ db + D := by
  refine natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
  have hc' := Finset.mem_range.mp hc
  exact natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_zpPoly3_le_of_lt db lc c hc') (hq c hc'))

/-- The ZK instance (four chunks, `lc = 2`, each of degree `≤ 2·2^db`, `2^db` the trace
height): the recomposed quotient has degree `≤ 5·2^db`. -/
theorem natDegree_sum_zpPoly3_mul_le_four (db : ℕ) (q : ℕ → K3[X])
    (hq : ∀ c < 2 ^ 2, (q c).natDegree ≤ 2 * 2 ^ db) :
    (∑ c ∈ Finset.range (2 ^ 2), zpPoly3 db 2 c * q c).natDegree ≤ 5 * 2 ^ db := by
  have h := natDegree_sum_zpPoly3_mul_le db 2 q _ hq
  have h5 : (2 ^ 2 - 1) * 2 ^ db + 2 * 2 ^ db = 5 * 2 ^ db := by
    rw [show (2 : ℕ) ^ 2 - 1 = 3 by norm_num]; ring
  exact h5 ▸ h

/-- `quotPoly` for any number of chunks: `≤ (2^lc − 1)·2^db + D` for chunk coordinates of
degree `≤ D`, `lc` the AIR's `logChunks` (no AIR data used). -/
theorem natDegree_quotPoly_le_gen (O : Oracles) (S : ShardShape) (i D : ℕ)
    (hquot : ∀ c k, (O.quot i c k).natDegree ≤ D) :
    (quotPoly O S i).natDegree ≤ (2 ^ (S.air i).logChunks - 1) * 2 ^ S.db i + D := by
  unfold quotPoly
  exact natDegree_sum_zpPoly3_mul_le _ _ _ _ fun c _ =>
    natDegree_ext3_le (fun k => O.quot i c k) _ fun k => hquot c k

section
variable (O : Oracles) (S : ShardShape) {w : Bool} (hairs : S.airs = shardAirs w) (i : ℕ)
  (hi : i < S.airs.length)
include hairs hi

theorem natDegree_numPoly_le (τ : ℕ → K3) (ch : ChallengesK3)
    (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ S.db i)
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ S.db i)
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ S.db i) :
    (numPoly O S τ ch i).natDegree ≤ 4 * 2 ^ S.db i := by
  unfold numPoly
  refine natDegree_hornerFold_le _ _ _ fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  have hi' : i < (shardAirs w).length := hairs ▸ hi
  have h4 := degMul_le_four hi' e (by simpa [ShardShape.air, hairs] using he)
  exact (Expr.natDegree_eval_le _ _
    (natDegree_polyAssign_le O S τ ch i hmain hpre hperm) e).trans
    (Nat.mul_le_mul_right _ h4)

theorem natDegree_quotPoly_le (hquot : ∀ c k, (O.quot i c k).natDegree ≤ 2 ^ S.db i) :
    (quotPoly O S i).natDegree ≤ 3 * 2 ^ S.db i := by
  have hi' : i < (shardAirs w).length := hairs ▸ hi
  have hlc : (S.air i).logChunks ≤ 1 := by
    simpa [ShardShape.air, hairs] using logChunks_le_one hi'
  have h1 := natDegree_quotPoly_le_gen O S i _ hquot
  have h2 : 2 ^ (S.air i).logChunks ≤ 2 := by
    calc 2 ^ (S.air i).logChunks ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hlc
      _ = 2 := by norm_num
  have h3 : (2 ^ (S.air i).logChunks - 1) * 2 ^ S.db i ≤ 1 * 2 ^ S.db i :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem natDegree_idPoly_le (τ : ℕ → K3) (ch : ChallengesK3)
    (hmain : ∀ c, (O.main i c).natDegree ≤ 2 ^ S.db i)
    (hpre : ∀ c, (O.pre i c).natDegree ≤ 2 ^ S.db i)
    (hperm : ∀ k, (O.perm i k).natDegree ≤ 2 ^ S.db i)
    (hquot : ∀ c k, (O.quot i c k).natDegree ≤ 2 ^ S.db i) :
    (idPoly O S τ ch i).natDegree ≤ 4 * 2 ^ S.db i := by
  unfold idPoly
  refine (natDegree_sub_le _ _).trans
    (max_le (natDegree_numPoly_le O S hairs i hi τ ch hmain hpre hperm) ?_)
  refine natDegree_mul_le.trans ?_
  have h1 : (X ^ 2 ^ S.db i - 1 : K3[X]).natDegree ≤ 2 ^ S.db i :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have h2 := natDegree_quotPoly_le O S hairs i hi hquot
  omega

end

end Verifier.V4
