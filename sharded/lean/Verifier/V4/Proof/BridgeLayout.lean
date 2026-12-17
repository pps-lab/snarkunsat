import Verifier.V4.Proof.BridgeTrace

/-!
# The shard layout, the publics, and the cross-shard bound

* `shardSpecs_spec`: what `shardSpecs` (`shard_specs`) guarantees about each shard's
  `ShardSpec` — `id_start` contiguous from the first derived id, `id_end < 2^29`,
  `id_start ≤ id_end`, `is_final` on the last shard only, `T_input` in shard `0` only.
* `pubF_*`: the public values of the derived, hint and conflict instances, in `Fp`.
* `weightedHeight_shardAirs`: one shard's term of the multiplicity bound is
  `4·|T_hint| + 4·|T_conflict|`, the model's `queryWeight`.
-/

namespace Verifier.V4

/-- The `id_start` `shardSpecs` gives shard `k`. -/
def startOf (start : ℕ) (es : List ℕ) (k : ℕ) : ℕ :=
  if k = 0 then start else es.getD (k - 1) 0 + 1

theorem go_spec : ∀ (es : List ℕ) (start i : ℕ) (specs : List ShardSpec),
    shardSpecs.go start i es = some specs →
    specs.length = es.length ∧ ∀ k < es.length, ∃ s, specs[k]? = some s ∧
      s.idStart = startOf start es k ∧ s.idEnd = es.getD k 0 ∧
      (s.isFinal = true ↔ k + 1 = es.length) ∧ (s.withInput = true ↔ i + k = 0) ∧
      s.idEnd < maxId ∧ s.idStart ≤ s.idEnd ∧ start ≤ s.idStart
  | [], start, i, specs, h => by
    simp only [shardSpecs.go, Option.some.injEq] at h
    subst h; simp
  | e :: es, start, i, specs, h => by
    simp only [shardSpecs.go] at h
    split_ifs at h with hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hc
    obtain ⟨hc1, hc2⟩ := hc
    cases hgo : shardSpecs.go (e + 1) (i + 1) es with
    | none => rw [hgo] at h; simp at h
    | some specs' =>
      rw [hgo] at h
      simp only [Option.map_some, Option.some.injEq,
        Functor.map] at h
      subst h
      obtain ⟨hlen, hk⟩ := go_spec es (e + 1) (i + 1) specs' hgo
      refine ⟨by simp [hlen], fun k hk' => ?_⟩
      rcases k with _ | k
      · refine ⟨_, rfl, by simp [startOf], rfl, ?_, ?_, hc1, hc2, le_refl _⟩
        · simp
        · simp
      · obtain ⟨s, hs, h1, h2, h3, h4, h5, h6, h7⟩ := hk k (by simp at hk'; omega)
        refine ⟨s, by simpa using hs, ?_, by simpa using h2, ?_, ?_, h5, h6, by omega⟩
        · rw [h1]; unfold startOf
          rcases k with _ | k <;> simp
        · rw [h3]; simp
        · rw [h4]; omega

/-- **`shardSpecs`, unpacked.** -/
theorem shardSpecs_spec {start : ℕ} {es : List ℕ} {specs : List ShardSpec}
    (h : shardSpecs start es = some specs) :
    0 < es.length ∧ specs.length = es.length ∧ ∀ k < es.length, ∃ s, specs[k]? = some s ∧
      s.idStart = startOf start es k ∧ s.idEnd = es.getD k 0 ∧
      (s.isFinal = true ↔ k + 1 = es.length) ∧ (s.withInput = true ↔ k = 0) ∧
      s.idEnd < maxId ∧ s.idStart ≤ s.idEnd ∧ start ≤ s.idStart := by
  unfold shardSpecs at h
  split_ifs at h with he
  have hpos : 0 < es.length := by
    rcases es with _ | _
    · simp at he
    · simp
  obtain ⟨h1, h2⟩ := go_spec es start 0 specs h
  refine ⟨hpos, h1, fun k hk => ?_⟩
  obtain ⟨s, hs, a, b, c, d, e, f, g⟩ := h2 k hk
  exact ⟨s, hs, a, b, c, by rw [d]; omega, e, f, g⟩

/-! ## Public values -/

section
variable (sh : Shard)

theorem pubF_derived :
    sh.pubF (dOff sh.spec.withInput) =
      [(sh.spec.idStart : Fp), (sh.spec.idEnd : Fp), if sh.spec.isFinal then 1 else 0] := by
  unfold Shard.pubF ShardSpec.publicValues
  cases sh.spec.withInput <;> cases sh.spec.isFinal <;>
    simp [dOff, FE.toF_ofNat, FE.toF_one, FE.toF_zero]

theorem pubF_hint :
    sh.pubF (dOff sh.spec.withInput + 1) = [(sh.spec.idStart : Fp), (sh.spec.idEnd : Fp)] := by
  unfold Shard.pubF ShardSpec.publicValues
  cases sh.spec.withInput <;> simp [dOff, FE.toF_ofNat]

theorem pubF_conflict :
    sh.pubF (dOff sh.spec.withInput + 2) = [(sh.spec.idStart : Fp), (sh.spec.idEnd : Fp)] := by
  unfold Shard.pubF ShardSpec.publicValues
  cases sh.spec.withInput <;> simp [dOff, FE.toF_ofNat]

end

/-! ## The multiplicity bound -/

theorem weightedHeight_shardAirs (w : Bool) (db : Array ℕ) :
    weightedHeight (shardAirs w) db =
      4 * 2 ^ db.getD (dOff w + 1) 0 + 4 * 2 ^ db.getD (dOff w + 2) 0 := by
  cases w <;>
    simp [weightedHeight, shardAirs, allAirs, List.range_succ, dOff, InputAir.air,
      DerivedAir.air, HintAir.air, ConflictAir.air, RangeAir.air]

theorem foldl_add_eq_sum {α : Type} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem crossBound_sum (shards : List Shard) :
    (shards.map fun sh => (sh.spec, sh.proof)).foldl
        (fun acc (x : ShardSpec × BatchProof) => acc + weightedHeight x.1.airs x.2.degreeBits) 0 =
      ∑ k ∈ Finset.range shards.length,
        weightedHeight (shards.getD k default).spec.airs (shards.getD k default).proof.degreeBits := by
  rw [List.foldl_map]
  rw [foldl_add_eq_sum (fun sh : Shard => weightedHeight sh.spec.airs sh.proof.degreeBits),
    zero_add]
  rw [← Bridge.list_sum_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
    rfl

end Verifier.V4
