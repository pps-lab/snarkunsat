import Verifier.V4.Proof.Zk.BridgeForms
import Verifier.V4.Exec.ZkOpening
import Verifier.V4.Proof.BridgeLayout

/-!
# A sharded ZK run, its non-PCS checks, and what they say about each shard

The ZK analogue of `ShardedRun`/`ShardedRun.Checks` (`V4/Proof/Model.lean`),
`ShapeFacts` (`V4/Proof/BridgeShape.lean`) and the layout half of `BridgeLayout.lean`, over
the ZK verifier `zkVerifyProg` (`V4/Exec/ZkVerify.lean`):

* `ZkShardedRun` — the statement `com_F`, the shards as `zkVerifyProg` builds them, the shared
  challenges `(α_L, β_L, γ)` and every shard's challenges;
* `ZkShardedRun.Checks` — every check of `zkVerifyProg` except the PCS (FRI) check;
* `ZkShard.tdb i = degree_bits[i] − 1` — the **true** log-height of instance `i` (the ZK
  `degree_bits` are extended degrees; the trace has `2^(db−1)` rows);
* `ZkShard.rowShape` — the `ShardShape` the row facts are stated over: the ZK AIRs, the
  true log-heights, the publics;
* `zkShapeFacts_of` — what `zkShapeOK` guarantees;
* `ZkShardedRun.layout` — what `zkShardSpecs` guarantees (shard `0` starts at the unread
  `id_start = 0`).
-/

namespace Verifier.V4.Zk

open Verifier Verifier.V4

/-! ## Shards -/

/-- The number of AIR instances of a ZK shard (`5` in shard `0`, `4` elsewhere). -/
def _root_.Verifier.V4.ZkShard.numInst (sh : ZkShard) : ℕ := sh.spec.zkAirs.length

/-- The ZK AIR of instance `i`. -/
def _root_.Verifier.V4.ZkShard.air (sh : ZkShard) (i : ℕ) : Air := sh.spec.zkAirs.getD i default

/-- The (extended) `degree_bits` of instance `i`. -/
def _root_.Verifier.V4.ZkShard.db (sh : ZkShard) (i : ℕ) : ℕ := sh.proof.degreeBits[i]!

/-- The true log-height of instance `i`: the trace has `2^(db − 1)` rows. -/
def _root_.Verifier.V4.ZkShard.tdb (sh : ZkShard) (i : ℕ) : ℕ := sh.db i - 1

/-- The public values of instance `i`, in `Fp` (`build_pvs`; `id_start = 0` in shard `0`). -/
def _root_.Verifier.V4.ZkShard.pubF (sh : ZkShard) (i : ℕ) : List Fp :=
  (sh.spec.publicValues.getD i []).map FE.toF

/-- The shape the row facts of a ZK shard are stated over: its ZK AIRs, their **true**
log-heights and the publics. -/
def _root_.Verifier.V4.ZkShard.rowShape (sh : ZkShard) : ShardShape :=
  ⟨sh.spec.zkAirs, sh.tdb, sh.pubF⟩

/-! ## A sharded ZK run -/

/-- A decoded sharded ZK certificate as `zkVerifyProg` sees it. -/
structure ZkShardedRun where
  fcom : ZkFormulaCommitment
  shards : List ZkShard
  shared : ZkShared
  ch : ℕ → ZkChallenges

/-- Shard `k` of a run. -/
def ZkShardedRun.shard (r : ZkShardedRun) (k : ℕ) : ZkShard := r.shards.getD k default

/-- **Every check of `zkVerifyProg` except the PCS (FRI) check.** -/
structure ZkShardedRun.Checks (r : ZkShardedRun) : Prop where
  specs : zkShardSpecs (2 ^ r.fcom.logHeight) (r.shards.map (·.proof.degreeBits)) =
    some (r.shards.map (·.spec))
  preRoot : ∀ sh ∈ r.shards,
    sh.preRoot = if sh.spec.withInput then some r.fcom.root else none
  commits : ∀ sh ∈ r.shards, zkCommitsOK sh.proof = true
  shape : ∀ sh ∈ r.shards, zkShapeOK r.fcom.inputDb sh.spec sh.proof = true
  crossBound : zkCrossBoundOK (r.shards.map fun sh => (sh.spec, sh.proof)) = true
  logupSize : zkLogupSizeOK (r.shards.map fun sh => (sh.spec, sh.proof)) = true
  chShared : ∀ k < r.shards.length, (r.ch k).shared = r.shared
  ood : ∀ k < r.shards.length, ∀ i < (r.shard k).numInst, zkOodOK (r.shard k) (r.ch k) i = true
  terminals : (EF3.sum (r.shards.map fun sh => zkTerminalSum sh.proof)).isZero = true

theorem ZkShardedRun.shard_mem (r : ZkShardedRun) {k : ℕ} (hk : k < r.shards.length) :
    r.shard k ∈ r.shards := by
  rw [ZkShardedRun.shard, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

/-! ## The ZK AIRs at the instance positions -/

theorem zkShardAirs_length (w : Bool) : (zkShardAirs w).length = dOff w + 4 := by
  cases w <;> rfl

theorem zkAirs_input : (zkShardAirs true).getD 0 default = ZkInputAir.air := rfl

theorem zkAirs_derived (w : Bool) :
    (zkShardAirs w).getD (dOff w) default = ZkDerivedAir.air w := by cases w <;> rfl

theorem zkAirs_hint (w : Bool) :
    (zkShardAirs w).getD (dOff w + 1) default = ZkHintAir.air w := by cases w <;> rfl

theorem zkAirs_conflict (w : Bool) :
    (zkShardAirs w).getD (dOff w + 2) default = ZkConflictAir.air w := by cases w <;> rfl

theorem zkAirs_rng (w : Bool) :
    (zkShardAirs w).getD (dOff w + 3) default = ZkRangeAir.air := by cases w <;> rfl

/-! ## What `zkShapeOK` guarantees -/

/-- The facts `zkShapeOK` establishes and the bridge uses. -/
structure ZkShapeFacts (inputDb : ℕ) (s : ZkShardSpec) (pf : ZkBatchProof) : Prop where
  db_size : pf.degreeBits.size = s.zkAirs.length
  db_ge : ∀ i < s.zkAirs.length, 1 ≤ pf.degreeBits[i]!
  db_le : ∀ i < s.zkAirs.length, pf.degreeBits[i]! + 1 ≤ 32
  db_input : s.withInput = true → pf.degreeBits[0]! = inputDb
  db_rng : pf.degreeBits[s.zkAirs.length - 1]! = zkRangeDb

theorem zkShapeFacts_of {inputDb : ℕ} {s : ZkShardSpec} {pf : ZkBatchProof}
    (h : zkShapeOK inputDb s pf = true) : ZkShapeFacts inputDb s pf := by
  simp only [zkShapeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, h5⟩, h6⟩, h7⟩, -⟩, -⟩, -⟩ := h
  refine ⟨h1, fun i hi => ?_, fun i hi => ?_, fun hw => ?_, h7⟩
  · have hi' : i < pf.degreeBits.size := by omega
    rw [getElem!_pos pf.degreeBits i hi']
    exact (h5 i hi').1
  · have hi' : i < pf.degreeBits.size := by omega
    rw [getElem!_pos pf.degreeBits i hi']
    exact (h5 i hi').2
  · rcases h6 with h6 | h6
    · rw [h6] at hw; exact absurd hw Bool.false_ne_true
    · exact h6

/-! ## The layout `zkShardSpecs` derives -/

/-- The base of shard `k` (`zk_shard_specs`): T_input's height plus the tallest line table of
every earlier shard.  `base r.shards.length` is the end of the last shard's id range. -/
def ZkShardedRun.base (r : ZkShardedRun) (k : ℕ) : ℕ :=
  2 ^ r.fcom.logHeight +
    ∑ t ∈ Finset.range k, zkStep (t == 0) (r.shard t).proof.degreeBits

theorem zkShardSpecs_eq (inputHeight : ℕ) (dbs : List (Array ℕ)) :
    zkShardSpecs inputHeight dbs =
      if dbs.isEmpty then none
      else if (zkShardSpecs.go inputHeight 0 dbs).2 > 2 ^ zkIdSpaceBits then none
      else some (zkShardSpecs.go inputHeight 0 dbs).1 := rfl

theorem zkShardSpecs_go_cons (top i : ℕ) (db : Array ℕ) (rest : List (Array ℕ)) :
    zkShardSpecs.go top i (db :: rest) =
      (⟨if i == 0 then 0 else top, rest.isEmpty, i == 0⟩ ::
        (zkShardSpecs.go (top + zkStep (i == 0) db) (i + 1) rest).1,
       (zkShardSpecs.go (top + zkStep (i == 0) db) (i + 1) rest).2) := rfl

/-- `zkShardSpecs.go`, in closed form: the spec of the `t`-th shard from `i` on and the end of
the last range. -/
theorem zkShardSpecs_go_spec : ∀ (l : List (Array ℕ)) (top i : ℕ),
    (zkShardSpecs.go top i l).1.length = l.length ∧
    (zkShardSpecs.go top i l).2 =
      top + ∑ t ∈ Finset.range l.length, zkStep (i + t == 0) (l.getD t default) ∧
    ∀ t < l.length,
      ((zkShardSpecs.go top i l).1.getD t default).idStart =
        (if i + t = 0 then 0 else
          top + ∑ u ∈ Finset.range t, zkStep (i + u == 0) (l.getD u default)) ∧
      ((zkShardSpecs.go top i l).1.getD t default).isFinal = decide (t + 1 = l.length) ∧
      ((zkShardSpecs.go top i l).1.getD t default).withInput = decide (i + t = 0)
  | [], top, i => by simp [zkShardSpecs.go]
  | db :: rest, top, i => by
    obtain ⟨h1, h2, h3⟩ := zkShardSpecs_go_spec rest (top + zkStep (i == 0) db) (i + 1)
    rw [zkShardSpecs_go_cons]
    refine ⟨by simp [h1], ?_, fun t ht => ?_⟩
    · rw [h2, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero,
        show ∀ t, i + 1 + t = i + (t + 1) from fun t => by omega]
      omega
    · rcases t with _ | t
      · simp only [List.getD_cons_zero]
        refine ⟨?_, ?_, ?_⟩
        · cases i <;> simp
        · cases rest <;> simp
        · cases i <;> rfl
      · simp only [List.getD_cons_succ, List.length_cons] at ht ⊢
        obtain ⟨e1, e2, e3⟩ := h3 t (by omega)
        rw [e1, e2, e3, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero,
          show ∀ t, i + 1 + t = i + (t + 1) from fun t => by omega]
        refine ⟨?_, by simp, by simp⟩
        rw [if_neg (by omega), if_neg (by omega)]
        omega

/-- The layout of a ZK run, shard by shard: shard `0` carries the unread `id_start = 0`, a
later shard its base; the last shard is final, shard `0` holds T_input; the id ranges end at
or below `2^40`. -/
theorem ZkShardedRun.layout {r : ZkShardedRun}
    (h : zkShardSpecs (2 ^ r.fcom.logHeight) (r.shards.map (·.proof.degreeBits)) =
      some (r.shards.map (·.spec))) :
    0 < r.shards.length ∧
    (∀ k < r.shards.length,
      (r.shard k).spec.idStart = (if k = 0 then 0 else r.base k) ∧
      ((r.shard k).spec.isFinal = true ↔ k + 1 = r.shards.length) ∧
      ((r.shard k).spec.withInput = true ↔ k = 0)) ∧
    r.base r.shards.length ≤ 2 ^ zkIdSpaceBits := by
  set dbs := r.shards.map (·.proof.degreeBits) with hdbs
  have hlen : dbs.length = r.shards.length := by simp [dbs]
  have hdb : ∀ u < r.shards.length, dbs.getD u default = (r.shard u).proof.degreeBits := by
    intro u hu
    simp [dbs, ZkShardedRun.shard, List.getD_eq_getElem?_getD, hu]
  have hsum : ∀ t ≤ r.shards.length,
      ∑ u ∈ Finset.range t, zkStep (u == 0) (dbs.getD u default) =
        ∑ u ∈ Finset.range t, zkStep (u == 0) (r.shard u).proof.degreeBits := by
    intro t ht
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hdb u (by have := Finset.mem_range.mp hu; omega)]
  rw [zkShardSpecs_eq] at h
  split_ifs at h with h1 h2
  have hspecs := Option.some.inj h
  have hne : dbs ≠ [] := fun e => h1 (by rw [e]; rfl)
  have hpos : 0 < r.shards.length := by
    rw [← hlen]; exact List.length_pos_iff.mpr hne
  obtain ⟨-, htop, hel⟩ := zkShardSpecs_go_spec dbs (2 ^ r.fcom.logHeight) 0
  refine ⟨hpos, fun k hk => ?_, ?_⟩
  · have hs : (r.shard k).spec = (zkShardSpecs.go (2 ^ r.fcom.logHeight) 0 dbs).1.getD k default := by
      rw [hspecs]
      simp [ZkShardedRun.shard, List.getD_eq_getElem?_getD, hk]
    obtain ⟨e1, e2, e3⟩ := hel k (by rw [hlen]; exact hk)
    rw [hs, e1, e2, e3, hlen]
    simp only [Nat.zero_add]
    refine ⟨?_, by simp, by simp⟩
    rw [hsum k (le_of_lt hk)]
    rfl
  · simp only [Nat.zero_add] at htop
    rw [htop, hlen, hsum _ le_rfl] at h2
    unfold ZkShardedRun.base
    omega

/-! ## Publics of the ZK line tables -/

section
variable (sh : ZkShard)

theorem zkPubF_derived :
    sh.pubF (dOff sh.spec.withInput) =
      [(sh.spec.idStart : Fp), if sh.spec.isFinal then 1 else 0] := by
  unfold ZkShard.pubF ZkShardSpec.publicValues
  cases sh.spec.withInput <;> cases sh.spec.isFinal <;>
    simp [dOff, FE.toF_ofNat, FE.toF_one, FE.toF_zero]

theorem zkPubF_hint :
    sh.pubF (dOff sh.spec.withInput + 1) = [(sh.spec.idStart : Fp)] := by
  unfold ZkShard.pubF ZkShardSpec.publicValues
  cases sh.spec.withInput <;> simp [dOff, FE.toF_ofNat]

theorem zkPubF_conflict :
    sh.pubF (dOff sh.spec.withInput + 2) = [(sh.spec.idStart : Fp)] := by
  unfold ZkShard.pubF ZkShardSpec.publicValues
  cases sh.spec.withInput <;> simp [dOff, FE.toF_ofNat]

end

/-! ## The cross-shard bound at the true heights -/

/-- One ZK shard's term of the cross-shard bound, by instance position. -/
theorem zkWeightedHeight_shardAirs (w : Bool) (db : Array ℕ) :
    zkWeightedHeight (zkShardAirs w) db =
      (if w then 2 ^ (db.getD 1 0 - 1) else 0) +
      (4 + (if w then 1 else 0)) * 2 ^ (db.getD (dOff w + 1) 0 - 1) +
      (4 + (if w then 1 else 0)) * 2 ^ (db.getD (dOff w + 2) 0 - 1) := by
  cases w <;>
    simp [zkWeightedHeight, zkShardAirs, List.range_succ, dOff, ZkInputAir.air,
      ZkDerivedAir.air, ZkHintAir.air, ZkConflictAir.air, ZkRangeAir.air]

theorem zkCrossBound_sum (shards : List ZkShard) :
    (shards.map fun sh => (sh.spec, sh.proof)).foldl
        (fun acc (x : ZkShardSpec × ZkBatchProof) => acc + zkWeightedHeight x.1.zkAirs
          x.2.degreeBits) 0 =
      ∑ k ∈ Finset.range shards.length,
        zkWeightedHeight (shards.getD k default).spec.zkAirs
          (shards.getD k default).proof.degreeBits := by
  rw [List.foldl_map]
  rw [foldl_add_eq_sum (fun sh : ZkShard => zkWeightedHeight sh.spec.zkAirs sh.proof.degreeBits),
    zero_add]
  rw [← Bridge.list_sum_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
    rfl

end Verifier.V4.Zk
