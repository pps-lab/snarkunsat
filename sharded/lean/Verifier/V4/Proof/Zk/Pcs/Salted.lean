import Verifier.V4.Exec.ZkOpening
import Verifier.V4.Proof.Hash.Interface
import Verifier.V4.Proof.Pcs.Main
import Verifier.V4.Proof.Zk.Ipm.Data

/-!
# Salted leaves: the hiding Merkle check

`hidingMerkleVerify` (`V4/Exec/ZkFri.lean`, `MerkleTreeHidingMmcs::verify_batch`) is a width
check on the salts followed by the **existing** `merkleVerify` on `row ‖ salt` at the widths
`w + 4` (`saltDims`, `saltRows`).  So:

* `hidingMerkleVerify_true`: it accepts iff the salt shape passes and `merkleVerify` accepts
  the salted rows; then it *is* that `merkleVerify` (same value, same calls);
* `hiding_extract`, `hiding_extract_all`: the Hash layer's `merkleVerify_extract` /
  `merkleVerify_extract_all` apply verbatim to the salted rows (`rowsF (saltRows rows salts)`
  at `saltDims dims`);
* `rowF_of_salted`: the opened (unsalted) row `b` is the first `w_b` entries of salted row `b`
  — the `Committed.Agrees` salted-row form: a committed row is `take w` of an extracted leaf;
* `hidingMerkleVerify_single_honest`: for a single-matrix tree (the preprocessed round), every
  leaf of `merkleRoot [L]` has an authentication path that the check accepts, against **any**
  `f`; `hidingMerkleVerify_zkCommit` is the instance at `com_F = zkCommit f o`;
* `merkleRoot_extract_all'`: without collision, the verifier-recomputed root of `[L]` extracts
  (from the whole trace) to `L`'s rows; `zkCommit_binding`: any leaf accepted against
  `com_F = zkCommit (liftPerm12 π) o` at index `idx` is the opening's LDE row and salt there,
  unless `¬ NoColl t` (the Hash layer's collision event).
-/

set_option linter.constructorNameAsVariable false

set_option autoImplicit false

namespace Verifier.V4.ZkPcs

open OracleComp Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs
open Verifier.V4.Zk (saltDims)
open Verifier.Hash (rowsF matDims honestRows mrMax mrRows log2_pow' isPow2_iff mgeom widthAt mshape
  mshape_eq assemble assemble_gen getD_steps matDims_heights mrMax_pow idx_lt row_lt rowsize
  length_mrRows mem_tallestFirst foldl_max_spec)

/-! ## The check, unfolded -/

/-- The salted rows: each opened row followed by its salt. -/
def saltRows (rows salts : Array (Array FE)) : Array (Array FE) := rows.zipWith (· ++ ·) salts

/-- The salt shape `hidingMerkleVerify` checks before any call. -/
def SaltShape (rows salts : Array (Array FE)) : Prop :=
  salts.size = rows.size ∧ ∀ s ∈ salts, s.size = saltElems

theorem hidingMerkleVerify_of_shape {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows salts : Array (Array FE)} {path : Array Digest} (h : SaltShape rows salts) :
    hidingMerkleVerify commit dims index rows salts path =
      merkleVerify commit (saltDims dims) index (saltRows rows salts) path := by
  unfold hidingMerkleVerify
  rw [ite_eq_right]
  · rfl
  · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_or, Decidable.not_not]
    refine ⟨h.1, ?_⟩
    simpa [Array.all_eq_true'] using fun x (hx : x < salts.size) => h.2 _ (Array.getElem_mem hx)

theorem hidingMerkleVerify_of_not_shape {commit : Array Digest} {dims : List (ℕ × ℕ)}
    {index : ℕ} {rows salts : Array (Array FE)} {path : Array Digest} (h : ¬ SaltShape rows salts) :
    hidingMerkleVerify commit dims index rows salts path = Pure.pure false := by
  unfold hidingMerkleVerify
  rw [ite_eq_left]
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  by_contra hc
  push Not at hc
  apply h
  refine ⟨hc.1, fun s hs => ?_⟩
  have := hc.2
  simp only [Bool.not_eq_false, Array.all_eq_true', beq_iff_eq] at this
  exact this s hs

/-- **The hiding Merkle check accepts iff** the salt shape passes and the existing
`merkleVerify` accepts `row ‖ salt` at the widths `w + 4`; it is then that `merkleVerify`. -/
theorem hidingMerkleVerify_true {f : S12 → S12} {commit : Array Digest} {dims : List (ℕ × ℕ)}
    {index : ℕ} {rows salts : Array (Array FE)} {path : Array Digest} :
    (hidingMerkleVerify commit dims index rows salts path).eval f = true ↔
      SaltShape rows salts ∧
        (merkleVerify commit (saltDims dims) index (saltRows rows salts) path).eval f = true := by
  by_cases h : SaltShape rows salts
  · rw [hidingMerkleVerify_of_shape h]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rw [hidingMerkleVerify_of_not_shape h]
    simp [h]

/-! ## Extraction of salted leaves -/

section Extract

variable {π : Equiv.Perm St12} {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **Merkle binding, salted**: an accepted hiding opening is the salted rows extracted from
the whole trace (no collision). -/
theorem hiding_extract_all {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows salts : Array (Array FE)} {path : Array Digest}
    (hacc : (hidingMerkleVerify commit dims index rows salts path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (hidingMerkleVerify commit dims index rows salts path).log (liftPerm12 π),
      logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root) :
    extractRows t (digestBlk root) (saltDims dims) index = some (rowsF (saltRows rows salts)) := by
  obtain ⟨hs, hm⟩ := hidingMerkleVerify_true.1 hacc
  rw [hidingMerkleVerify_of_shape hs] at hlog
  exact merkleVerify_extract_all ht hnc hm hlog hroot

/-- **Merkle timing, salted**: an accepted hiding opening against a root absorbed by the duplex
call `x'` is extracted from the history before `x'` first occurs. -/
theorem hiding_extract {commit : Array Digest} {dims : List (ℕ × ℕ)} {index : ℕ}
    {rows salts : Array (Array FE)} {path : Array Digest}
    (hacc : (hidingMerkleVerify commit dims index rows salts path).eval (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (hidingMerkleVerify commit dims index rows salts path).log (liftPerm12 π),
      logEntry12 e ∈ t)
    {root : Digest} (hroot : commit[0]? = some root) {x' : St12}
    (hx' : AbsorbedIn π t (digestBlk root) x') :
    extractRows (t.take (firstIdx t x')) (digestBlk root) (saltDims dims) index =
      some (rowsF (saltRows rows salts)) := by
  obtain ⟨hs, hm⟩ := hidingMerkleVerify_true.1 hacc
  rw [hidingMerkleVerify_of_shape hs] at hlog
  exact merkleVerify_extract ht hnc hm hlog hroot hx'

end Extract

/-! ## Opened rows from salted rows -/

theorem saltRows_size {rows salts : Array (Array FE)} (h : salts.size = rows.size) :
    (saltRows rows salts).size = rows.size := by
  simp [saltRows, h]

theorem saltRows_getD {rows salts : Array (Array FE)} (h : salts.size = rows.size) {b : ℕ}
    (hb : b < rows.size) :
    (saltRows rows salts).getD b #[] = rows.getD b #[] ++ salts.getD b #[] := by
  rw [getD_eq_getElem_arr (by rw [saltRows_size h]; exact hb), getD_eq_getElem_arr hb,
    getD_eq_getElem_arr (by rw [h]; exact hb)]
  simp [saltRows]

theorem rowF_append_take (r s : Array FE) : (Pcs.rowF (r ++ s)).take r.size = Pcs.rowF r := by
  simp [Pcs.rowF]

theorem rowsF_getD (rows : Array (Array FE)) (b : ℕ) :
    (rowsF rows).getD b [] = Pcs.rowF (rows.getD b #[]) := by
  by_cases hb : b < rows.size
  · rw [getD_eq_getElem_arr hb, List.getD_eq_getElem?_getD]
    simp [rowsF, Pcs.rowF, hb]
  · have h1 : rows.getD b #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rowsF]; omega)]; rfl

/-- **The `Committed.Agrees` salted-row form.**  If the hiding check accepts, the opened row `b`
is the first `w_b` entries of salted row `b` (`w_b` the width the verifier passes), and the
salt is the rest. -/
theorem rowF_of_salted {f : S12 → S12} {commit : Array Digest} {dims : List (ℕ × ℕ)}
    {index : ℕ} {rows salts : Array (Array FE)} {path : Array Digest}
    (hacc : (hidingMerkleVerify commit dims index rows salts path).eval f = true) :
    rows.size = dims.length ∧ ∀ b < rows.size,
      (rows.getD b #[]).size = (dims.getD b (0, 0)).1 ∧
      Pcs.rowF (rows.getD b #[]) =
        ((rowsF (saltRows rows salts)).getD b []).take (dims.getD b (0, 0)).1 ∧
      Pcs.rowF (salts.getD b #[]) =
        ((rowsF (saltRows rows salts)).getD b []).drop (dims.getD b (0, 0)).1 := by
  obtain ⟨⟨hs1, hs2⟩, hm⟩ := hidingMerkleVerify_true.1 hacc
  -- the width check of `merkleVerify`, read without the permutation
  have hw : (saltDims dims).length = (saltRows rows salts).size ∧
      ∀ p ∈ (saltDims dims).zip (saltRows rows salts).toList, p.1.1 = p.2.size := by
    unfold merkleVerify at hm
    dsimp only at hm
    obtain ⟨h1, hm⟩ := eval_ite_false hm
    obtain ⟨-, hm⟩ := eval_ite_false hm
    obtain ⟨-, hm⟩ := eval_ite_false hm
    obtain ⟨h4, -⟩ := eval_ite_false hm
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true', List.all_eq_false,
      not_exists, not_and, beq_iff_eq] at h1 h4
    refine ⟨h1, fun p hp => ?_⟩
    have := h4 p hp
    rcases p with ⟨d, r⟩
    simpa using this
  have hsz := saltRows_size hs1
  have hlen : rows.size = dims.length := by rw [← hsz, ← hw.1, saltDims, List.length_map]
  refine ⟨hlen, fun b hb => ?_⟩
  have hbd : b < dims.length := hlen ▸ hb
  have hsalt : (salts.getD b #[]).size = saltElems := by
    apply hs2; rw [getD_eq_getElem_arr (by rw [hs1]; exact hb)]; exact Array.getElem_mem _
  have hpw := hw.2 ((saltDims dims)[b]'(by simp [saltDims]; exact hbd),
    (saltRows rows salts)[b]'(by rw [hsz]; exact hb))
    (by
      rw [List.mem_iff_getElem]
      exact ⟨b, by simp [saltDims, hsz, hbd, hb], by simp⟩)
  have hrow := saltRows_getD hs1 hb
  rw [← getD_eq_getElem_arr (by rw [hsz]; exact hb) #[], hrow] at hpw
  have hdb : (saltDims dims)[b]'(by simp [saltDims]; exact hbd) =
      ((dims.getD b (0, 0)).1 + saltElems, (dims.getD b (0, 0)).2) := by
    simp [saltDims, List.getD_eq_getElem?_getD, hbd]
  rw [hdb] at hpw
  simp only [Array.size_append, hsalt] at hpw
  have hwb : (rows.getD b #[]).size = (dims.getD b (0, 0)).1 := by omega
  refine ⟨hwb, ?_, ?_⟩
  · rw [rowsF_getD, hrow, ← hwb, rowF_append_take]
  · rw [rowsF_getD, hrow, ← hwb]
    simp [Pcs.rowF]

/-! ## Single-matrix trees: the honest paths (any `f`) -/

section Single

variable (f : S12 → S12) (L : Array (Array FE))

/-- The `n`-th layer of `merkleRoot [L]`'s loop, against `f`. -/
def layer (n : ℕ) : Array Digest × ℕ :=
  (mrLeaves [L] >>= fun l0 =>
    (List.range n).foldlM (fun b _ => mrStep [L] b) (l0, mrMax [L])).eval f

theorem mrMax_single : mrMax [L] = L.size := by simp [mrMax]

theorem tallestFirst_single (h : ℕ) : Verifier.tallestFirst [h] = [(0, h)] := by
  simp [Verifier.tallestFirst]

theorem mrRows_single (h r : ℕ) :
    mrRows [L] h r = if L.size = h then (L.getD r #[]).toList else [] := by
  unfold mrRows
  rw [List.map_singleton, tallestFirst_single]
  split_ifs with hh <;> simp [hh]

theorem layer_zero : (layer f L 0).2 = L.size ∧ ∀ r < L.size,
    (layer f L 0).1.getD r default = (hashList (L.getD r #[]).toList).eval f := by
  simp only [layer, List.range_zero, List.foldlM_nil, Prog.eval_bind, Prog.eval_pure, mrLeaves,
    range_mapM_eval, mrMax_single]
  refine ⟨trivial, fun r hr => ?_⟩
  rw [getD_range_map _ hr, mrRows_single, ite_eq_left rfl]

theorem layer_succ (n : ℕ) :
    layer f L (n + 1) = (mrStep [L] (layer f L n)).eval f := by
  simp only [layer, List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
    bind_pure, ← bind_assoc, Prog.eval_bind]

theorem contains_single (a b : ℕ) : [a].contains b = (b == a) := by
  rw [List.contains_cons]; simp

theorem layer_two (n : ℕ) : (layer f L (n + 1)).2 = (layer f L n).2 / 2 := by
  rw [layer_succ]; simp only [mrStep, Prog.eval_bind, Prog.eval_pure]

theorem layer_node (n : ℕ) (hne : (layer f L n).2 / 2 ≠ L.size) {i : ℕ}
    (hi : i < (layer f L n).2 / 2) :
    (layer f L (n + 1)).1.getD i default =
      (compress ((layer f L n).1.getD (2 * i) default)
        ((layer f L n).1.getD (2 * i + 1) default)).eval f := by
  rw [layer_succ]
  simp only [mrStep, Prog.eval_bind, Prog.eval_pure, range_mapM_eval]
  rw [getD_range_map _ hi]
  have hc : (([L].map (·.size)).contains ((layer f L n).2 / 2)) = false := by
    simp only [List.map_cons, List.map_nil, contains_single, beq_eq_false_iff_ne]; exact hne
  simp only [hc, Bool.false_eq_true, ite_false, Prog.eval_pure]

theorem layer_size {k : ℕ} (hL : L.size = 2 ^ k) (n : ℕ) (hn : n ≤ k) :
    (layer f L n).2 = 2 ^ (k - n) := by
  induction n with
  | zero => rw [(layer_zero f L).1, hL]; rfl
  | succ n ih =>
    rw [layer_two, ih (by omega), show k - n = (k - (n + 1)) + 1 by omega, pow_succ,
      Nat.mul_div_cancel _ two_pos]

/-- The root is the top layer's first node. -/
theorem merkleRoot_single_eval :
    (merkleRoot [L]).eval f = (layer f L (log2 (mrMax [L]))).1.getD 0 default := by
  rw [merkleRoot_eq, Prog.eval_bind, Prog.eval_pure]; rfl

/-- The honest sibling path of leaf `idx`. -/
def honestPath (k idx : ℕ) : Array Digest :=
  (Array.range k).map fun n =>
    (layer f L n).1.getD (if idx / 2 ^ n % 2 = 0 then idx / 2 ^ n + 1 else idx / 2 ^ n - 1) default

theorem honestPath_size (k idx : ℕ) : (honestPath f L k idx).size = k := by
  simp [honestPath]

theorem honestPath_getD {k idx n : ℕ} (hn : n < k) :
    (honestPath f L k idx).getD n default = (layer f L n).1.getD
      (if idx / 2 ^ n % 2 = 0 then idx / 2 ^ n + 1 else idx / 2 ^ n - 1) default := by
  rw [getD_eq_getElem_arr (by rw [honestPath_size]; exact hn)]
  simp [honestPath]

theorem digest_beq_self (d : Digest) : Digest.beq d d = true := by
  simp [Digest.beq, Verifier.FE.beq_iff]

theorem mvRows_single (w h : ℕ) (row : Array FE) :
    Verifier.Hash.mvRows [(w, h)] #[row] h = row.toList := by
  simp [Verifier.Hash.mvRows, tallestFirst_single]

/-- The verifier's loop on the honest path of a single-matrix tree climbs the honest layers. -/
theorem mv_single_fold {k : ℕ} (hL : L.size = 2 ^ k) {idx : ℕ} (hidx : idx < 2 ^ k) (w : ℕ)
    (n : ℕ) (hn : n ≤ k) :
    (hashList (Verifier.Hash.mvRows [(w, 2 ^ k)] #[L.getD idx #[]] (2 ^ k)) >>= fun d0 =>
      (List.range n).foldlM (fun b j => mvStep [(w, 2 ^ k)] #[L.getD idx #[]]
        (honestPath f L k idx) j b) (d0, idx, 2 ^ k)).eval f =
      ((layer f L n).1.getD (idx / 2 ^ n) default, idx / 2 ^ n, 2 ^ k / 2 ^ n) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Prog.eval_bind, Prog.eval_pure, mvRows_single,
      pow_zero, Nat.div_one]
    rw [(layer_zero f L).2 idx (hL ▸ hidx)]
  | succ n ih =>
    have hP : (hashList (Verifier.Hash.mvRows [(w, 2 ^ k)] #[L.getD idx #[]] (2 ^ k)) >>= fun d0 =>
        (List.range (n + 1)).foldlM (fun b j => mvStep [(w, 2 ^ k)] #[L.getD idx #[]]
          (honestPath f L k idx) j b) (d0, idx, 2 ^ k)) =
        (hashList (Verifier.Hash.mvRows [(w, 2 ^ k)] #[L.getD idx #[]] (2 ^ k)) >>= fun d0 =>
          (List.range n).foldlM (fun b j => mvStep [(w, 2 ^ k)] #[L.getD idx #[]]
            (honestPath f L k idx) j b) (d0, idx, 2 ^ k)) >>=
          fun st => mvStep [(w, 2 ^ k)] #[L.getD idx #[]] (honestPath f L k idx) n st := by
      rw [bind_assoc]; congr 1; funext d0
      rw [List.range_succ, List.foldlM_append]
      simp
    rw [hP, Prog.eval_bind, ih (by omega)]
    have hkn : 2 ^ k / 2 ^ n = 2 ^ (k - n) := by
      rw [Nat.pow_div (by omega) (by norm_num)]
    have hsz := layer_size f L hL n (by omega)
    set j := idx / 2 ^ n with hj
    have hjlt : j < 2 ^ (k - n) := by
      rw [hj, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
      exact hidx
    have hhalf : 2 ^ (k - n) / 2 = 2 ^ (k - (n + 1)) := by
      rw [show k - n = (k - (n + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ two_pos]
    have hne : (layer f L n).2 / 2 ≠ L.size := by
      rw [hsz, hhalf, hL]
      intro h
      have := Nat.pow_right_injective (le_refl 2) h
      omega
    have hc : ([(w, 2 ^ k)].map (·.2)).contains (2 ^ k / 2 ^ n / 2) = false := by
      simp only [List.map_cons, List.map_nil, contains_single, beq_eq_false_iff_ne]
      rw [hkn, hhalf]
      intro h
      have := Nat.pow_right_injective (le_refl 2) h
      omega
    have hdiv : ∀ a, a / 2 ^ n / 2 = a / 2 ^ (n + 1) := fun a => by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    simp only [mvStep, hc, Bool.false_eq_true, ite_false,
      honestPath_getD f L (show n < k by omega), ← hj]
    have hi : j / 2 < (layer f L n).2 / 2 := by
      have : 2 ^ (k - n) = 2 * 2 ^ (k - (n + 1)) := by
        rw [show k - n = (k - (n + 1)) + 1 by omega, pow_succ]; ring
      rw [hsz, hhalf]; omega
    have hnode := layer_node f L n hne hi
    have hj2 : idx / 2 ^ (n + 1) = j / 2 := by rw [← hdiv]
    rw [hdiv, hj2]
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · have e1 : 2 * (j / 2) = j := by omega
      have e2 : 2 * (j / 2) + 1 = j + 1 := by omega
      rw [e2, e1] at hnode
      have hb : (j % 2 == 0) = true := by simp [h0]
      rw [ite_eq_left hb, ite_eq_left h0, Prog.eval_bind, Prog.eval_pure, ← hnode, hdiv (2 ^ k)]
    · have e1 : 2 * (j / 2) = j - 1 := by omega
      have e2 : 2 * (j / 2) + 1 = j := by omega
      rw [e2, e1] at hnode
      have hb : ¬ (j % 2 == 0) = true := by simp [h1]
      have hb' : ¬ j % 2 = 0 := by omega
      rw [ite_eq_right hb, ite_eq_right hb', Prog.eval_bind, Prog.eval_pure, ← hnode, hdiv (2 ^ k)]

/-- **Every leaf of a single-matrix tree has an accepted path**, against any `f`. -/
theorem merkleVerify_single_honest {k : ℕ} (hL : L.size = 2 ^ k) {w : ℕ}
    (hw : ∀ r ∈ L, r.size = w) {idx : ℕ} (hidx : idx < 2 ^ k) :
    (merkleVerify #[(merkleRoot [L]).eval f] [(w, 2 ^ k)] idx #[L.getD idx #[]]
      (honestPath f L k idx)).eval f = true := by
  have hpow : isPow2 (2 ^ k) = true := isPow2_iff.2 (by rw [log2_pow'])
  have hmax : ([(w, 2 ^ k)].map (·.2)).foldl max 0 = 2 ^ k := by simp
  have hrow : (L.getD idx #[]).size = w := by
    rw [getD_eq_getElem_arr (by omega)]; exact hw _ (Array.getElem_mem _)
  rw [merkleVerify_eq]
  rotate_left
  · simp
  · simp [hpow]
  · rw [hmax, log2_pow', honestPath_size]; simp
  · simpa [Array.getD_eq_getD_getElem?] using hrow.symm
  · rw [hmax]; omega
  rw [Prog.eval_bind, hmax, log2_pow', mv_single_fold f L hL hidx w k le_rfl]
  rw [merkleRoot_single_eval, mrMax_single, hL, log2_pow', Nat.div_eq_of_lt hidx]
  exact digest_beq_self _

end Single

/-! ## The opening of `com_F` -/

theorem ldeMatrix_size' (rows : Array (Array FE)) (w n : ℕ) :
    (ldeMatrix rows w n).size = 2 ^ (n + 1) := by
  simp [ldeMatrix]

theorem ldeMatrix_getD_size (rows : Array (Array FE)) (w n : ℕ) {r : ℕ} (hr : r < 2 ^ (n + 1)) :
    ((ldeMatrix rows w n).getD r #[]).size = w := by
  rw [getD_eq_getElem_arr (by rw [ldeMatrix_size']; exact hr)]
  simp [ldeMatrix]

namespace ZkOpening'

variable (o : ZkOpening)

theorem lde_size : o.lde.size = 2 ^ (o.logHeight + 2) := by
  simp [ZkOpening.lde, ldeMatrix_size']

theorem lde_getD_size {r : ℕ} (hr : r < 2 ^ (o.logHeight + 2)) :
    (o.lde.getD r #[]).size = zkCommittedWidth :=
  ldeMatrix_getD_size _ _ _ hr

theorem saltRow_size (r : ℕ) : (o.saltRow r).size = saltElems := by
  simp [ZkOpening.saltRow]

theorem leaves_size : o.leaves.size = 2 ^ (o.logHeight + 2) := by
  simp [ZkOpening.leaves]

theorem leaves_getD {r : ℕ} (hr : r < 2 ^ (o.logHeight + 2)) :
    o.leaves.getD r #[] = o.lde.getD r #[] ++ o.saltRow r := by
  rw [getD_eq_getElem_arr (by rw [leaves_size]; exact hr)]
  simp [ZkOpening.leaves]

theorem leaves_width : ∀ r ∈ o.leaves, r.size = zkCommittedWidth + saltElems := by
  intro r hr
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hr
  have hj' : j < 2 ^ (o.logHeight + 2) := by rw [← leaves_size]; exact hj
  rw [← getD_eq_getElem_arr hj #[], leaves_getD o hj', Array.size_append, lde_getD_size o hj',
    saltRow_size]

end ZkOpening'

theorem zkCommit_eq_eval (f : S12 → S12) (o : ZkOpening) :
    zkCommit (m := Id) f o = (merkleRoot [o.leaves]).eval f := rfl

theorem logBlowup_eq : logBlowup = 1 := rfl

/-- **The verifier's hiding Merkle check accepts every leaf of `com_F`'s tree** (see
`V4/Exec/ZkOpening.lean`): for every LDE index
`idx < 2^(lh+2)`, the committed row `o.lde[idx]` (`7 + 4` cells) with its salt
`o.saltRow idx` has an authentication path (`honestPath`, the honest siblings) under which
`hidingMerkleVerify` accepts against `zkCommit f o`, at the dimensions `openInputWith` passes
for the preprocessed round (`(11, 2^(lh+1+logBlowup))`), for any permutation `f`. -/
theorem hidingMerkleVerify_zkCommit (f : S12 → S12) (o : ZkOpening) (idx : Nat)
    (hidx : idx < 2 ^ (o.logHeight + 2)) :
    ∃ path : Array Digest,
      (hidingMerkleVerify #[zkCommit (m := Id) f o]
        [(zkCommittedWidth, 2 ^ (o.logHeight + 1 + logBlowup))] idx
        #[o.lde.getD idx #[]] #[o.saltRow idx] path).runWith (m := Id) f = true := by
  refine ⟨honestPath f o.leaves (o.logHeight + 2) idx, ?_⟩
  have hs : SaltShape #[o.lde.getD idx #[]] #[o.saltRow idx] :=
    ⟨rfl, fun s hs => by simp at hs; rw [hs, ZkOpening'.saltRow_size]⟩
  rw [hidingMerkleVerify_of_shape hs]
  have hd : saltDims [(zkCommittedWidth, 2 ^ (o.logHeight + 1 + logBlowup))] =
      [(zkCommittedWidth + saltElems, 2 ^ (o.logHeight + 2))] := by
    simp [saltDims, logBlowup_eq]
  have hr : saltRows #[o.lde.getD idx #[]] #[o.saltRow idx] = #[o.leaves.getD idx #[]] := by
    rw [ZkOpening'.leaves_getD o hidx]; simp [saltRows]
  rw [hd, hr, zkCommit_eq_eval]
  exact merkleVerify_single_honest f o.leaves (ZkOpening'.leaves_size o)
    (ZkOpening'.leaves_width o) hidx

/-! ## Binding of the recomputed root -/

section Bind

variable {t : Hist 6} {π : Equiv.Perm St12} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **The verifier-recomputed root extracts to the honest rows, from the whole trace** (the
timing-free form of the Hash layer's `merkleRoot_extract`). -/
theorem merkleRoot_extract_all' {mats : List (Array (Array FE))} (hne : mats ≠ [])
    (hpow : ∀ m ∈ mats, isPow2 m.size = true)
    (hwid : ∀ m ∈ mats, ∀ r ∈ m, r.size = (m.getD 0 #[]).size)
    (hlog : ∀ e ∈ (merkleRoot mats).log (liftPerm12 π), logEntry12 e ∈ t)
    {index : ℕ} (hidx : index < (mats.map (·.size)).foldl max 0) :
    extractRows t (digestBlk ((merkleRoot mats).eval (liftPerm12 π)))
      (matDims mats) index = some (honestRows mats index) := by
  -- the geometry
  obtain ⟨hM, hMmem⟩ := mrMax_pow hne hpow
  have hidx' : index < mrMax mats := hidx
  have hpowH : ∀ h ∈ mats.map (·.size), isPow2 h = true := by
    intro h hh; obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hh; exact hpow m hm
  -- the program
  obtain ⟨-, -, hnode, hcalls⟩ := mr_fold π mats (log2 (mrMax mats))
  have heval : digestBlk ((merkleRoot mats).eval (liftPerm12 π)) = mrNode π mats (log2 (mrMax mats)) 0 := by
    rw [merkleRoot_eq, Prog.eval_bind, Prog.eval_pure]
    exact hnode 0 (by nth_rewrite 1 [hM]; rw [Nat.div_self (by positivity)]; norm_num)
  have hlogsub : ∀ l ≤ log2 (mrMax mats), ∀ i < mrMax mats / 2 ^ l, ∀ y ∈ mrCalls π mats l i,
      y ∈ ((merkleRoot mats).log (liftPerm12 π)).map (·.1.toSt) := by
    intro l hl i hi y hy
    rw [merkleRoot_eq, Prog.log_bind, List.map_append]
    exact List.mem_append_left _ (hcalls l hl i hi y hy)
  -- the path
  set G0 := (mrRows mats (mrMax mats) index).map FE.toF with hG0
  set ss := mrSteps π mats index (log2 (mrMax mats)) with hss
  have hroot : digestBlk ((merkleRoot mats).eval (liftPerm12 π)) = mroot π G0 ss := by
    rw [heval, mroot_mrSteps, Nat.div_eq_of_lt (lt_of_lt_of_eq hidx' hM)]
  have hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp := by
    intro y hy
    obtain ⟨l, hl, hy⟩ := mcalls_mrSteps π mats index (log2 (mrMax mats)) y hy
    exact mem_inputs_of_log hlog (hlogsub l hl _ (idx_lt hM hidx' hl) y hy)
  rw [hroot]
  have hext := mroot_extract' ht hnc hin (m := t.length) (fun y hy => firstIdx_lt (hin y hy))
  rw [List.take_length] at hext
  -- the shape and the split
  have hhts := matDims_heights mats
  have hneD : (matDims mats).map (·.2) ≠ [] := by rw [hhts]; simpa using hne
  have hpowD : ∀ h ∈ (matDims mats).map (·.2), isPow2 h = true := by rw [hhts]; exact hpowH
  have hW : widthAt (matDims mats) (mgeom (matDims mats)).2.1 = G0.length := by
    rw [hG0, List.length_map, length_mrRows hwid hidx']
    simp only [mgeom, hhts]; rfl
  have hS : mshape (matDims mats) index = ss.map fun s => (s.1, s.2.2.map List.length) := by
    rw [mshape_eq, hhts, hss, mrSteps_eq, List.map_map,
      show (mats.map (·.size)).foldl max 0 = mrMax mats from rfl]
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_reverse, List.mem_range] at hk
    simp only [Function.comp_apply]
    split_ifs
    · simp only [Option.map_some, List.length_map]
      rw [length_mrRows hwid (idx_lt hM hidx' (show k + 1 ≤ log2 (mrMax mats) by omega))]
    · rfl
  -- the rows of matrix `i` at the leaf
  set rowOf : ℕ → List Fp := fun i => ((mats.getD i #[]).getD
    (index / (mrMax mats / (mats.getD i #[]).size)) #[]).toList.map FE.toF with hrowOf
  have hsizeOf : ∀ ih ∈ tallestFirst (mats.map (·.size)), (mats.getD ih.1 #[]).size = ih.2 := by
    intro ih hm
    obtain ⟨h1, h2⟩ := mem_tallestFirst.1 hm
    simp only [List.length_map] at h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
      Option.some.injEq] at h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, h2]
  have hA : assemble (matDims mats) G0 (ss.map fun s => s.2.2) = honestRows mats index := by
    refine (assemble_gen rowOf ?_ hneD hpowD ?_ ?_).trans ?_
    · -- widths
      intro i hi
      simp only [List.length_map, matDims] at hi
      have hle : (mats.getD i #[]).size ≤ mrMax mats := by
        have : (mats.getD i #[]).size ∈ mats.map (·.size) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
        exact (foldl_max_spec _ 0).2.1 _ this
      have hp : isPow2 (mats.getD i #[]).size = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hpow _ (List.getElem_mem hi)
      simp only [hrowOf, List.length_map, Array.length_toList]
      exact rowsize hwid hi (row_lt hM hidx' hp hle).1
    · -- the leaf group
      rw [hG0, hhts]
      unfold mrRows
      rw [List.map_flatMap]
      refine List.flatMap_congr fun ih hih => ?_
      obtain ⟨hm, hh⟩ := List.mem_filter.1 hih
      simp only [beq_iff_eq] at hh
      simp only [hrowOf, hsizeOf ih hm, hh]
      rw [Nat.div_self (by rw [hM]; positivity), Nat.div_one]
    · -- the injected groups
      intro h hh hmax
      rw [hhts] at hh hmax ⊢
      obtain ⟨k, hk, hkh⟩ := getD_steps (by simpa using hne) hpowH hh hmax
        (fun k => (if (mats.map (·.size)).contains (mrMax mats / 2 ^ (k + 1)) then
          some ((mrRows mats (mrMax mats / 2 ^ (k + 1)) (index / 2 ^ (k + 1))).map FE.toF)
          else none))
      have hmx : (mats.map (·.size)).foldl max 0 = mrMax mats := rfl
      rw [hmx] at hk hkh hmax ⊢
      rw [hss, mrSteps_eq, List.map_map]
      refine hk.trans ?_
      have hkL : 2 ^ (k + 1) ∣ mrMax mats := by
        have h0 : 0 < h := by
          have := isPow2_iff.1 (hpowH h hh); rw [this]; positivity
        have : 2 ^ (k + 1) ≤ mrMax mats := by
          by_contra hc
          rw [Nat.div_eq_of_lt (by omega)] at hkh; omega
        have hkle : k + 1 ≤ log2 (mrMax mats) := by
          rw [hM] at this
          exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
        rw [hM]; exact Nat.pow_dvd_pow 2 hkle
      have hMh : mrMax mats / h = 2 ^ (k + 1) := by
        rw [← hkh, Nat.div_div_self hkL (by rw [hM]; positivity)]

      rw [hkh, ite_eq_left (List.elem_iff.2 hh)]
      congr 1
      unfold mrRows
      rw [List.map_flatMap]
      refine List.flatMap_congr fun ih hih => ?_
      obtain ⟨hm, hh'⟩ := List.mem_filter.1 hih
      simp only [beq_iff_eq] at hh'
      simp only [hrowOf, hsizeOf ih hm, hh', hMh]
    · apply List.ext_getElem
      · simp [matDims, honestRows]
      intro i h1 h2
      simp only [List.length_map, List.length_range, matDims] at h1
      simp [hrowOf, honestRows, List.getD_eq_getElem?_getD, h1, mrMax]
  unfold extractRows
  rw [hW, hS, hext]
  simp only [Option.map_some]
  rw [hA]

omit ht hnc in
theorem rowF_append (a b : Array FE) : Pcs.rowF (a ++ b) = Pcs.rowF a ++ Pcs.rowF b := by
  simp [Pcs.rowF]

omit ht hnc in
theorem length_rowF (a : Array FE) : (Pcs.rowF a).length = a.size := by
  simp [Pcs.rowF]

/-- **Binding of `com_F`**: without collision (`NoColl t`), every leaf the verifier's hiding
Merkle check accepts against `com_F = zkCommit (liftPerm12 π) o` — the root the experiment
recomputes from the exhibited opening, all of whose calls are in the trace — at the
preprocessed round's dimensions is the opening's: the index is a leaf index, one row is
opened, and it is the LDE row `o.lde[idx]` (`7 + 4` cells) with the salt `o.saltRow idx`
(read in `Fp`). -/
theorem zkCommit_binding (o : ZkOpening)
    (hlogC : ∀ e ∈ (zkCommitProg o).log (liftPerm12 π), logEntry12 e ∈ t)
    {idx : ℕ} {rows salts : Array (Array FE)} {path : Array Digest}
    (hacc : (hidingMerkleVerify #[zkCommit (m := Id) (liftPerm12 π) o]
      [(zkCommittedWidth, 2 ^ (o.logHeight + 1 + logBlowup))] idx rows salts path).eval
        (liftPerm12 π) = true)
    (hlog : ∀ e ∈ (hidingMerkleVerify #[zkCommit (m := Id) (liftPerm12 π) o]
      [(zkCommittedWidth, 2 ^ (o.logHeight + 1 + logBlowup))] idx rows salts path).log
        (liftPerm12 π), logEntry12 e ∈ t) :
    idx < 2 ^ (o.logHeight + 2) ∧ rows.size = 1 ∧ salts.size = 1 ∧
      Pcs.rowF (rows.getD 0 #[]) = Pcs.rowF (o.lde.getD idx #[]) ∧
      Pcs.rowF (salts.getD 0 #[]) = Pcs.rowF (o.saltRow idx) := by
  have hdims : (2 : ℕ) ^ (o.logHeight + 1 + logBlowup) = 2 ^ (o.logHeight + 2) := by
    rw [logBlowup_eq]
  obtain ⟨hlen, hrw⟩ := rowF_of_salted hacc
  obtain ⟨hs, hm⟩ := hidingMerkleVerify_true.1 hacc
  obtain ⟨-, -, -, -, -, hidx, -⟩ := merkleVerify_true π hm
  have hidx' : idx < 2 ^ (o.logHeight + 2) := by
    simpa [saltDims, hdims] using hidx
  have hE1 := hiding_extract_all ht hnc hacc hlog (root := zkCommit (m := Id) (liftPerm12 π) o) rfl
  have hE2 := merkleRoot_extract_all' ht hnc (mats := [o.leaves]) (by simp)
    (fun m hm => by
      simp only [List.mem_singleton] at hm
      rw [hm, ZkOpening'.leaves_size]; exact isPow2_iff.2 (by rw [log2_pow']))
    (fun m hm r hr => by
      simp only [List.mem_singleton] at hm
      subst hm
      have h0 : 0 < o.leaves.size := by rw [ZkOpening'.leaves_size]; positivity
      rw [ZkOpening'.leaves_width o r hr,
        ZkOpening'.leaves_width o _ (by rw [getD_eq_getElem_arr h0]; exact Array.getElem_mem _)])
    hlogC (index := idx) (by simpa [ZkOpening'.leaves_size] using hidx')
  have hmd : matDims [o.leaves] =
      saltDims [(zkCommittedWidth, 2 ^ (o.logHeight + 1 + logBlowup))] := by
    have h0 : 0 < o.leaves.size := by rw [ZkOpening'.leaves_size]; positivity
    simp only [matDims, saltDims, List.map_cons, List.map_nil, hdims, ZkOpening'.leaves_size]
    rw [ZkOpening'.leaves_width o _ (by rw [getD_eq_getElem_arr h0]; exact Array.getElem_mem _)]
  rw [hmd] at hE2
  rw [zkCommit_eq_eval] at hE1
  have heq := Option.some.inj (hE1.symm.trans hE2)
  have hhon : honestRows [o.leaves] idx = [Pcs.rowF (o.lde.getD idx #[] ++ o.saltRow idx)] := by
    simp only [honestRows, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      ZkOpening'.leaves_size, Nat.zero_max, Nat.div_self (show 0 < 2 ^ (o.logHeight + 2) by
        positivity), Nat.div_one]
    rw [ZkOpening'.leaves_getD o hidx']; rfl
  rw [hhon] at heq
  have hsz : (saltRows rows salts).size = 1 := by
    have := congrArg List.length heq
    simpa [rowsF] using this
  have hr1 : rows.size = 1 := by rw [← saltRows_size hs.1]; exact hsz
  have hrow0 := hrw 0 (by omega)
  have hsalt0 := congrArg (fun l => l.getD 0 []) heq
  simp only [List.getD_cons_zero] at hsalt0
  rw [rowsF_getD, saltRows_getD hs.1 (by omega), rowF_append, rowF_append] at hsalt0
  have hw : (Pcs.rowF (rows.getD 0 #[])).length = (Pcs.rowF (o.lde.getD idx #[])).length := by
    rw [length_rowF, length_rowF, ZkOpening'.lde_getD_size o hidx', hrow0.1]; rfl
  obtain ⟨e1, e2⟩ := List.append_inj hsalt0 hw
  exact ⟨hidx', hr1, by rw [hs.1, hr1], e1, e2⟩

end Bind

end Verifier.V4.ZkPcs
