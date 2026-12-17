import Verifier.V4.Proof.Pcs.Objects

/-!
# What an accepting `openInput` establishes

`openInput logMax index α input rounds` (`V4/Exec/Fri.lean`) checks every batch opening of a
query against its commitment and returns the reduced openings per height.  If it returns
`some ro` against `f` (`openInput_spec`, packaged as `OpenInputOK`):

* each commitment's Merkle check (with `dimsOf`, at `index >>> (logMax − maxLh)`) passed, and
  its calls are calls of the run;
* no opening point is the queried point of its height;
* `ro` is sorted by strictly decreasing height, its heights are the opened heights, and the
  value of height `h` is `Σ_k α^k (v_k − px_k)/(z_k − x_h)` over the terms of height `h` in
  order (`accSum`), `px_k` the opened row entry and `x_h = queryPoint logMax h index`.

The proof reads `openInput` through `OI.openInput_eq`, which names its loop bodies (the
equation is `rfl`).
-/

namespace Verifier.V4.Pcs

/-! ## The loop bodies of `openInput`, named -/

set_option linter.unusedVariables false

namespace OI

/-- The do-notation's dispatch on an early-return slot (`some r`: a `return` happened). -/
def brk {α β : Type} (r : Option α) (k1 : α → β) (k2 : Unit → β) : β :=
  match r with
  | some a => k1 a
  | none => k2 ()

/-- The entry of height `lh` that `openInput` fetches from its accumulator (index, entry). -/
def fetchEntry (ro : Array (Nat × EF3 × EF3)) (lh : Nat) : Nat × Nat × EF3 × EF3 :=
  match Array.findIdx? (fun x => x.fst == lh) ro with
  | some k => (k, ro[k]!)
  | none => (ro.size, lh, EF3.one, EF3.zero)

/-- The early-return slot of `openInput`'s loops. -/
abbrev RS := Option (Option (List (Nat × EF3)))

/-- The column loop: accumulate one term. -/
def colBody (alpha q : EF3) : FE × EF3 → EF3 × EF3 → Prog (ForInStep (EF3 × EF3)) := fun x s =>
  match x with
  | (px, pz) => pure (ForInStep.yield (s.1 * alpha, s.2 + s.1 * (pz - EF3.ofBase px) * q))

/-- The point loop of one matrix. -/
def pointBody (alpha : EF3) (row : Array FE) (x : FE) :
    EF3 × Array EF3 → Option (Option (List (Nat × EF3))) × EF3 × EF3 → Prog (ForInStep (Option (Option (List (Nat × EF3))) × EF3 × EF3)) := fun x_1 __s =>
  have __s := __s.snd;
  have apow := __s.fst;
  have acc := __s.snd;
  match x_1 with
  | (z, ps) =>
    if (row.size != ps.size) = true then
      pure (ForInStep.done (some none, apow, acc))
    else
      have d := z - EF3.ofBase x;
      if d.isZero = true then pure (ForInStep.done (some none, apow, acc))
      else
        have q := d.inv;
        do
        let __s ← forIn (row.toList.zip ps.toList) (apow, acc) (colBody alpha q)
        have apow : EF3 := __s.fst
        have acc : EF3 := __s.snd
        pure (ForInStep.yield (none, apow, acc))

/-- The matrix loop of one commitment. -/
def matBody (L index : Nat) (alpha : EF3) : MatClaim × Array FE → Option (Option (List (Nat × EF3))) × Array (Nat × EF3 × EF3) →
    Prog (ForInStep (Option (Option (List (Nat × EF3))) × Array (Nat × EF3 × EF3))) := fun x __s =>
  have __r := __s.fst;
  have ro := __s.snd;
  match x with
  | (mat, row) =>
    have lh := mat.logSize + logBlowup;
    have x := queryPoint L lh index;
    match fetchEntry ro lh with
    | (k, entry) =>
      match entry with
      | (fst, apow, acc) => do
        let __s ← forIn mat.points (none, apow, acc) (pointBody alpha row x)
        have __r : Option (Option (List (Nat × EF3))) := __s.fst
        have __s : EF3 × EF3 := __s.snd
        have apow : EF3 := __s.fst
        have acc : EF3 := __s.snd
        brk __r (fun r => pure (ForInStep.done (some r, ro)))
          (fun _ =>
            have ro :=
              if k < ro.size then ro.set! k (lh, apow, acc) else ro.push (lh, apow, acc);
            pure (ForInStep.yield (none, ro)))

/-- The dimensions loop of one commitment. -/
def dimsBody : MatClaim → Option (Option (List (Nat × EF3))) × List (Nat × Nat) → Prog (ForInStep (Option (Option (List (Nat × EF3))) × List (Nat × Nat))) :=
  fun mat __s =>
    have dims := __s.snd;
    match mat.points with
    | [] => pure (ForInStep.done (some none, dims))
    | (_, vals) :: _ =>
      have dims := dims ++
        [(vals.size, @HPow.hPow Nat Nat Nat (@instHPow Nat Nat instPowNat) 2 (mat.logSize + logBlowup))];
      pure (ForInStep.yield (none, dims))

/-- The commitment loop. -/
def rndBody (L index : Nat) (alpha : EF3) : RoundClaim × BatchOpening →
    Option (Option (List (Nat × EF3))) × Array (Nat × EF3 × EF3) →
      Prog (ForInStep (Option (Option (List (Nat × EF3))) × Array (Nat × EF3 × EF3))) := fun x __s =>
  have __r := __s.fst;
  have ro := __s.snd;
  match x with
  | (rnd, bo) =>
    if (bo.openedValues.size != rnd.mats.length) = true then pure (ForInStep.done (some none, ro))
    else
      have dims := [];
      do
      let __s ← forIn rnd.mats (none, dims) dimsBody
      have __r : Option (Option (List (Nat × EF3))) := __s.fst
      have dims : List (Nat × Nat) := __s.snd
      brk __r (fun r => pure (ForInStep.done (some r, ro)))
        (fun _ =>
          have maxLh := List.foldl max 0 (List.map (fun x => x.logSize + logBlowup) rnd.mats);
          have reducedIndex := index >>> (L - maxLh);
          do
          let __do_lift ← merkleVerify rnd.commit dims reducedIndex bo.openedValues bo.openingProof
          if (!__do_lift) = true then pure (ForInStep.done (some none, ro))
            else do
              let __s ← forIn (rnd.mats.zip bo.openedValues.toList) (none, ro) (matBody L index alpha)
              have __r : Option (Option (List (Nat × EF3))) := __s.fst
              have ro : Array (Nat × EF3 × EF3) := __s.snd
              brk __r (fun r => pure (ForInStep.done (some r, ro)))
                (fun _ => pure (ForInStep.yield (none, ro))))

/-- The final-height vanishing loop. -/
def vanBody : Nat × EF3 × EF3 → Option (Option (List (Nat × EF3))) × Unit →
    Prog (ForInStep (Option (Option (List (Nat × EF3))) × Unit)) := fun x __s =>
  match x with
  | (lh, fst, acc) =>
    if (lh == logBlowup && !acc.isZero) = true then pure (ForInStep.done (some none, ()))
    else pure (ForInStep.yield (none, ()))

/-- After the commitment loop. -/
def post (s : Option (Option (List (Nat × EF3))) × Array (Nat × EF3 × EF3)) :
    Prog (Option (List (Nat × EF3))) :=
  have __r : Option (Option (List (Nat × EF3))) := s.fst
  have ro : Array (Nat × EF3 × EF3) := s.snd
  brk __r (fun r => pure r)
    (fun _ => do
      let __s ← forIn ro (none, ()) vanBody
      have __r : Option (Option (List (Nat × EF3))) × Unit := __s
      brk __r.fst
        (fun r => pure r)
        (fun _ =>
          have sorted := ro.toList.mergeSort fun a b => decide (a.fst ≥ b.fst);
          pure (some (List.map (fun x => match x with | (lh, fst, acc) => (lh, acc)) sorted))))

theorem openInput_eq (L index : Nat) (alpha : EF3) (input : Array BatchOpening)
    (rounds : List RoundClaim) :
    openInput L index alpha input rounds =
      if (input.size != rounds.length) = true then pure none
      else forIn (rounds.zip input.toList) (none, #[]) (rndBody L index alpha) >>= post :=
  rfl

end OI

open Verifier.Fri Finset Soundness.Model

/-! ## The accumulated sums -/

/-- `Σ_k α^k q(l_k)`. -/
noncomputable def accSum (α : K3) (q : Term → K3) : List Term → K3
  | [] => 0
  | t :: l => q t + α * accSum α q l

theorem accSum_append (α : K3) (q : Term → K3) (l₁ l₂ : List Term) :
    accSum α q (l₁ ++ l₂) = accSum α q l₁ + α ^ l₁.length * accSum α q l₂ := by
  induction l₁ with
  | nil => simp [accSum]
  | cons t l ih => simp only [List.cons_append, accSum, ih, List.length_cons, pow_succ]; ring

theorem accSum_eq_sum (α : K3) (q : Term → K3) (l : List Term) :
    accSum α q l = ∑ k ∈ range l.length, α ^ k * q (l.getD k default) := by
  induction l with
  | nil => simp [accSum]
  | cons t l ih =>
    rw [accSum, ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul, pow_succ]
    rw [add_comm]; congr 1; refine sum_congr rfl fun k _ => by ring

theorem accSum_map_range (α : K3) (q : Term → K3) (n : ℕ) (mk : ℕ → Term) :
    accSum α q ((List.range n).map mk) = ∑ c ∈ range n, α ^ c * q (mk c) := by
  rw [accSum_eq_sum]
  simp only [List.length_map, List.length_range]
  refine sum_congr rfl fun c hc => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (mem_range.1 hc)]
  rfl

/-! ## The values the verifier reads -/

/-- The queried point of height `h`, in `K3`. -/
noncomputable def xAt (L index h : ℕ) : K3 := ι3 (queryPoint L h index).toF

/-- The opened value of a term (entry `c` of the opened row of matrix `b` of commitment `a`). -/
noncomputable def pxOf (input : Array BatchOpening) (t : Term) : K3 :=
  entryK (rowF ((input.getD t.a default).openedValues.getD t.b #[])) t.c

/-- The DEEP quotient term `(v − px)/(z − x)`. -/
noncomputable def qt (L index : ℕ) (input : Array BatchOpening) (t : Term) : K3 :=
  (t.v.toK3 - pxOf input t) * (t.z.toK3 - xAt L index t.lh)⁻¹

/-! ## The column loop -/

open OI

theorem colLoop (f : S12 → S12) (alpha q : EF3) (row : Array FE) (ps : Array EF3)
    (hsz : row.size = ps.size) (apow acc : EF3) :
    let r := (forIn (row.toList.zip ps.toList) (apow, acc) (colBody alpha q)).eval f
    r.1.toK3 = apow.toK3 * alpha.toK3 ^ ps.size ∧
      r.2.toK3 = acc.toK3 + apow.toK3 * ∑ c ∈ range ps.size,
        alpha.toK3 ^ c * (((ps.getD c EF3.zero).toK3 - ι3 (row.getD c FE.zero).toF) * q.toK3) := by
  intro r
  have hlen : (row.toList.zip ps.toList).length = ps.size := by simp [hsz]
  have := forIn_inv f (row.toList.zip ps.toList) (apow, acc) (colBody alpha q) _ (fun e he => he)
    (fun j (s : EF3 × EF3) => s.1.toK3 = apow.toK3 * alpha.toK3 ^ j ∧
      s.2.toK3 = acc.toK3 + apow.toK3 * ∑ c ∈ range j,
        alpha.toK3 ^ c * (((ps.getD c EF3.zero).toK3 - ι3 (row.getD c FE.zero).toF) * q.toK3))
    (fun _ => False) (by simp) (fun j hj s hs _ => by
      left
      refine ⟨_, rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hs
      have hj' : j < ps.size := hlen ▸ hj
      have hjr : j < row.size := hsz ▸ hj'
      simp only [List.get_eq_getElem, List.getElem_zip, Array.getElem_toList]
      refine ⟨?_, ?_⟩
      · rw [EF3.toK3_mul, h1, pow_succ]; ring
      · rw [EF3.toK3_add, EF3.toK3_mul, EF3.toK3_mul, EF3.toK3_sub, EF3.toK3_ofBase, h1, h2, sum_range_succ,
          Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj',
          Array.getElem?_eq_getElem hjr, Option.getD_some, Option.getD_some]
        ring)
  rcases this with h | h
  · rw [hlen] at h; exact h
  · exact h.elim

/-! ## The point loop -/

/-- The terms of a list of opening points of a matrix. -/
def ptTerms (a b lh : ℕ) (points : List (EF3 × Array EF3)) : List Term :=
  points.flatMap fun p =>
    (List.range p.2.size).map fun c => ⟨a, b, c, lh, p.1, p.2.getD c EF3.zero⟩

theorem matTerms_eq (a b : ℕ) (mat : MatClaim) :
    matTerms a b mat = ptTerms a b (mat.logSize + logBlowup) mat.points := rfl

theorem pointLoop (f : S12 → S12) (alpha : EF3) (row : Array FE) (x : FE)
    (points : List (EF3 × Array EF3)) (apow0 acc0 : EF3) (a b lh : ℕ) (q : Term → K3)
    (hq : ∀ (z : EF3) (ps : Array EF3) c, q ⟨a, b, c, lh, z, ps.getD c EF3.zero⟩ =
      ((ps.getD c EF3.zero).toK3 - ι3 (row.getD c FE.zero).toF) * (z.toK3 - ι3 x.toF)⁻¹) :
    let s := (forIn points (none, apow0, acc0) (pointBody alpha row x)).eval f
    s.1 = some none ∨
      (s.1 = none ∧ s.2.1.toK3 = apow0.toK3 * alpha.toK3 ^ (ptTerms a b lh points).length ∧
        s.2.2.toK3 = acc0.toK3 + apow0.toK3 * accSum alpha.toK3 q (ptTerms a b lh points) ∧
        ∀ p ∈ points, row.size = p.2.size ∧ p.1.toK3 ≠ ι3 x.toF) := by
  intro s
  have key := forIn_inv f points (none, apow0, acc0) (pointBody alpha row x) _ (fun e he => he)
    (fun j (s : Option (Option (List (Nat × EF3))) × EF3 × EF3) =>
      s.2.1.toK3 = apow0.toK3 * alpha.toK3 ^ (ptTerms a b lh (points.take j)).length ∧
        s.2.2.toK3 = acc0.toK3 + apow0.toK3 * accSum alpha.toK3 q (ptTerms a b lh (points.take j)) ∧
        s.1 = none ∧
        ∀ p ∈ points.take j, row.size = p.2.size ∧ p.1.toK3 ≠ ι3 x.toF)
    (fun s => s.1 = some none) (by simp [ptTerms, accSum]) (fun j hj st hst _ => by
      obtain ⟨h1, h2, -, h4⟩ := hst
      rcases hp : points[j] with ⟨z, ps⟩
      have htake : points.take (j + 1) = points.take j ++ [(z, ps)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, hp]; rfl
      simp only [pointBody]
      by_cases hsz : (row.size != ps.size) = true
      · right; exact ⟨_, by rw [ite_eq_left hsz]; rfl, rfl⟩
      rw [ite_eq_right hsz]
      by_cases hz : (z - EF3.ofBase x).isZero = true
      · right; exact ⟨_, by rw [ite_eq_left hz]; rfl, rfl⟩
      rw [ite_eq_right hz]
      left
      refine ⟨_, by rw [Prog.eval_bind]; rfl, ?_⟩
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsz
      have hz' : z.toK3 ≠ ι3 x.toF := by
        intro h; apply hz; rw [EF3.isZero_iff, EF3.toK3_sub, EF3.toK3_ofBase, h, sub_self]
      obtain ⟨c1, c2⟩ := colLoop f alpha (z - EF3.ofBase x).inv row ps hsz st.2.1 st.2.2
      have hqinv : (z - EF3.ofBase x).inv.toK3 = (z.toK3 - ι3 x.toF)⁻¹ := by
        rw [EF3.toK3_inv, EF3.toK3_sub, EF3.toK3_ofBase]
      have hacc : accSum alpha.toK3 q ((List.range ps.size).map fun c =>
          (⟨a, b, c, lh, z, ps.getD c EF3.zero⟩ : Term)) =
          ∑ c ∈ range ps.size, alpha.toK3 ^ c *
            (((ps.getD c EF3.zero).toK3 - ι3 (row.getD c FE.zero).toF) * (z - EF3.ofBase x).inv.toK3) := by
        rw [accSum_map_range]
        refine sum_congr rfl fun c _ => ?_
        rw [hq, hqinv]
      have hT : ptTerms a b lh (points.take (j + 1)) = ptTerms a b lh (points.take j) ++
          (List.range ps.size).map (fun c => (⟨a, b, c, lh, z, ps.getD c EF3.zero⟩ : Term)) := by
        rw [htake, ptTerms, List.flatMap_append]; simp [ptTerms]
      refine ⟨?_, ?_, rfl, ?_⟩
      · rw [c1, h1, hT, List.length_append, List.length_map, List.length_range, pow_add]; ring
      · rw [c2, h1, h2, hT, accSum_append, ← hacc]; ring
      · intro p hp'
        rw [htake, List.mem_append, List.mem_singleton] at hp'
        rcases hp' with hp' | rfl
        · exact h4 p hp'
        · exact ⟨hsz, hz'⟩)
  rcases key with h | h
  · right
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [List.take_length] at h1 h2 h4
    exact ⟨h3, h1, h2, h4⟩
  · left; exact h

/-! ## The accumulator `ro` -/

/-- The accumulator after the terms `P` of the matrices of heights `Hs`: one entry per height
(no repeats), holding `(α^n, accSum)` of the terms of that height so far. -/
structure RoInv (α : K3) (q : Term → K3) (P : List Term) (Hs : List ℕ)
    (ro : List (ℕ × EF3 × EF3)) : Prop where
  nodup : (ro.map (·.1)).Nodup
  mem : ∀ h, (∃ e ∈ ro, e.1 = h) ↔ h ∈ Hs
  lh : ∀ t ∈ P, t.lh ∈ Hs
  val : ∀ e ∈ ro, e.2.1.toK3 = α ^ (P.filter (·.lh == e.1)).length ∧
    e.2.2.toK3 = accSum α q (P.filter (·.lh == e.1))

theorem set_perm {l : List (ℕ × EF3 × EF3)} {k : ℕ} (hk : k < l.length) {lh : ℕ}
    (hlh : l[k].1 = lh) (hnd : (l.map (·.1)).Nodup) (new : ℕ × EF3 × EF3) :
    (l.set k new).Perm (new :: l.filter (fun e => decide (e.1 ≠ lh))) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hk]
  have hl : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have hnot : ∀ e ∈ l.take k ++ l.drop (k + 1), e.1 ≠ lh := by
    have h2 := hnd
    rw [hl, List.map_append, List.map_cons, List.nodup_middle] at h2
    intro e he h
    apply (List.nodup_cons.1 h2).1
    rw [← List.map_append]
    exact List.mem_map.2 ⟨e, he, by rw [h, hlh]⟩
  have hf : l.filter (fun e => decide (e.1 ≠ lh)) = l.take k ++ l.drop (k + 1) := by
    conv_lhs => rw [hl]
    rw [List.filter_append, List.filter_cons, ite_eq_right (by simp [hlh]),
      List.filter_eq_self.2 (fun e he => by
        simpa using hnot e (List.mem_append_left _ he)),
      List.filter_eq_self.2 (fun e he => by
        simpa using hnot e (List.mem_append_right _ he))]
  rw [hf]
  exact List.perm_middle

/-- The entry of height `lh` that `openInput` fetches, and the array after storing `new`. -/
theorem entry_upd (ro : Array (ℕ × EF3 × EF3)) (lh : ℕ) (new : ℕ × EF3 × EF3)
    (hnd : (ro.toList.map (·.1)).Nodup) :
    let ke := fetchEntry ro lh
    (if ke.1 < ro.size then ro.set! ke.1 new else ro.push new).toList.Perm
        (new :: ro.toList.filter (fun e => decide (e.1 ≠ lh))) ∧
      ((∃ e ∈ ro.toList, e.1 = lh) → ke.2 ∈ ro.toList ∧ ke.2.1 = lh) ∧
      ((¬ ∃ e ∈ ro.toList, e.1 = lh) → ke.2 = (lh, EF3.one, EF3.zero)) := by
  intro ke
  rcases hf : Array.findIdx? (fun x => x.fst == lh) ro with _ | k
  · have hke : ke = (ro.size, lh, EF3.one, EF3.zero) := by simp only [ke, fetchEntry, hf]
    have hall := Array.findIdx?_eq_none_iff.1 hf
    have hno : ¬ ∃ e ∈ ro.toList, e.1 = lh := by
      rintro ⟨e, he, rfl⟩
      have := hall e (Array.mem_toList_iff.1 he)
      simp at this
    refine ⟨?_, fun h => absurd h hno, fun _ => by rw [hke]⟩
    rw [hke]
    simp only [lt_irrefl, ite_false, Array.toList_push]
    rw [List.filter_eq_self.2 (fun e he => by
      have := hall e (Array.mem_toList_iff.1 he); simpa using this)]
    exact List.perm_append_singleton _ _
  · obtain ⟨hk, hpk, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
    have hke : ke = (k, ro[k]) := by
      simp only [ke, fetchEntry, hf]; show (k, ro[k]!) = (k, ro[k]); rw [getElem!_pos ro k hk]
    have hk1 : ro[k].1 = lh := by simpa using hpk
    refine ⟨?_, fun _ => ?_, fun h => absurd ⟨ro[k], Array.getElem_mem_toList hk, hk1⟩ h⟩
    · rw [hke]
      simp only [hk, ite_true, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
      exact set_perm (by simpa using hk) (by simpa using hk1) hnd new
    · rw [hke]; exact ⟨Array.getElem_mem_toList hk, hk1⟩

theorem matTerms_lh {a b : ℕ} {mat : MatClaim} {t : Term} (ht : t ∈ matTerms a b mat) :
    t.lh = mat.logSize + logBlowup := by
  simp only [matTerms, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨_, _, _, _, rfl⟩ := ht
  rfl

/-- Storing the updated entry of height `lh` after the terms `M` (all of height `lh`). -/
theorem roInv_upd {α : K3} {q : Term → K3} {P : List Term} {Hs : List ℕ}
    {ro : List (ℕ × EF3 × EF3)} (hinv : RoInv α q P Hs ro) {lh : ℕ} {M : List Term}
    (hM : ∀ t ∈ M, t.lh = lh) {new : ℕ × EF3 × EF3} (hnew1 : new.1 = lh)
    (hnew2 : new.2.1.toK3 = α ^ ((P.filter (·.lh == lh)).length + M.length))
    (hnew3 : new.2.2.toK3 = accSum α q (P.filter (·.lh == lh) ++ M))
    {ro' : List (ℕ × EF3 × EF3)} (hperm : ro'.Perm (new :: ro.filter (fun e => decide (e.1 ≠ lh)))) :
    RoInv α q (P ++ M) (Hs ++ [lh]) ro' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(List.Perm.map (·.1) hperm).nodup_iff, List.map_cons, List.nodup_cons]
    refine ⟨?_, hinv.nodup.sublist (List.Sublist.map _ List.filter_sublist)⟩
    intro hmem
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hmem
    have := (List.mem_filter.1 he).2
    simp only [decide_eq_true_eq] at this
    exact this (he1.trans hnew1)
  · intro h
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [hperm.mem_iff, List.mem_cons] at he
      rw [List.mem_append, List.mem_singleton]
      rcases he with rfl | he
      · exact Or.inr hnew1
      · exact Or.inl ((hinv.mem _).1 ⟨e, (List.mem_filter.1 he).1, rfl⟩)
    · intro hh
      rw [List.mem_append, List.mem_singleton] at hh
      by_cases hl : h = lh
      · exact ⟨new, hperm.mem_iff.2 (List.mem_cons_self ..), hnew1.trans hl.symm⟩
      · rcases hh with hh | hh
        · obtain ⟨e, he, he1⟩ := (hinv.mem _).2 hh
          refine ⟨e, hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨he, ?_⟩)), he1⟩
          simp only [decide_eq_true_eq]; rw [he1]; exact hl
        · exact absurd hh hl
  · intro t ht
    rw [List.mem_append] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inl (hinv.lh t ht)
    · exact Or.inr (by rw [hM t ht]; exact List.mem_singleton_self _)
  · intro e he
    rw [hperm.mem_iff, List.mem_cons] at he
    rcases he with rfl | he
    · have hMf : M.filter (·.lh == lh) = M := List.filter_eq_self.2 (fun t ht => by simp [hM t ht])
      have hf : (P ++ M).filter (·.lh == e.1) = P.filter (·.lh == lh) ++ M := by
        rw [hnew1, List.filter_append, hMf]
      rw [hf, List.length_append]
      exact ⟨hnew2, hnew3⟩
    · obtain ⟨he, hne⟩ := List.mem_filter.1 he
      have hne' : e.1 ≠ lh := by simpa using hne
      have hMf : M.filter (·.lh == e.1) = [] := List.filter_eq_nil_iff.2 (fun t ht => by
          simp [hM t ht, Ne.symm hne'])
      have hf : (P ++ M).filter (·.lh == e.1) = P.filter (·.lh == e.1) := by
        rw [List.filter_append, hMf, List.append_nil]
      rw [hf]; exact hinv.val e he

/-- **One matrix**: either an early `return none`, or the accumulator absorbs the matrix's
terms. -/
theorem matStep (f : S12 → S12) (L index : ℕ) (alpha : EF3) (input : Array BatchOpening) (a b : ℕ)
    (mat : MatClaim) (row : Array FE) (hrow : (input.getD a default).openedValues.getD b #[] = row)
    (P : List Term) (Hs : List ℕ) (r0 : Option (Option (List (ℕ × EF3))))
    (ro : Array (ℕ × EF3 × EF3)) (hinv : RoInv alpha.toK3 (qt L index input) P Hs ro.toList) :
    (matBody L index alpha (mat, row) (r0, ro)).eval f = .done (some none, ro) ∨
      ∃ ro', (matBody L index alpha (mat, row) (r0, ro)).eval f = .yield (none, ro') ∧
        RoInv alpha.toK3 (qt L index input) (P ++ matTerms a b mat)
          (Hs ++ [mat.logSize + logBlowup]) ro'.toList ∧
        ∀ t ∈ matTerms a b mat, t.z.toK3 ≠ xAt L index t.lh := by
  have hent := entry_upd ro (mat.logSize + logBlowup) (mat.logSize + logBlowup, EF3.one, EF3.zero)
    hinv.nodup
  generalize hke : fetchEntry ro (mat.logSize + logBlowup) = ke at hent
  have hentry : ke.2.2.1.toK3 = alpha.toK3 ^ (P.filter (·.lh == mat.logSize + logBlowup)).length ∧
      ke.2.2.2.toK3 = accSum alpha.toK3 (qt L index input)
        (P.filter (·.lh == mat.logSize + logBlowup)) := by
    by_cases hf : ∃ e ∈ ro.toList, e.1 = mat.logSize + logBlowup
    · obtain ⟨hm, h1⟩ := hent.2.1 hf
      have := hinv.val _ hm
      rw [h1] at this
      exact this
    · rw [hent.2.2 hf]
      have hP : P.filter (·.lh == mat.logSize + logBlowup) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        have := hinv.lh t ht
        rw [← hinv.mem] at this
        simp only [beq_iff_eq]
        intro heq; rw [heq] at this; exact hf this
      rw [hP]
      simp [accSum, EF3.toK3_one, EF3.toK3_zero]
  have hq : ∀ (z : EF3) (ps : Array EF3) c,
      qt L index input ⟨a, b, c, mat.logSize + logBlowup, z, ps.getD c EF3.zero⟩ =
        ((ps.getD c EF3.zero).toK3 - ι3 (row.getD c FE.zero).toF) *
          (z.toK3 - ι3 (queryPoint L (mat.logSize + logBlowup) index).toF)⁻¹ := by
    intro z ps c
    simp only [qt, pxOf, xAt, entryK, hrow, rowF_getD]
  have hpl := pointLoop f alpha row (queryPoint L (mat.logSize + logBlowup) index) mat.points
    ke.2.2.1 ke.2.2.2 a b _ (qt L index input) hq
  unfold matBody
  dsimp only
  rw [hke, Prog.eval_bind]
  generalize hs : (forIn mat.points (none, ke.2.2.1, ke.2.2.2)
    (pointBody alpha row (queryPoint L (mat.logSize + logBlowup) index))).eval f = s at hpl
  rcases hpl with h1 | ⟨h1, h2, h3, h4⟩
  · left; rw [h1]; rfl
  · right
    have hperm := (entry_upd ro (mat.logSize + logBlowup) (mat.logSize + logBlowup, s.2.1, s.2.2)
      hinv.nodup).1
    rw [hke] at hperm
    refine ⟨_, by rw [h1]; rfl, ?_, ?_⟩
    · refine roInv_upd hinv (fun t ht => matTerms_lh ht) rfl ?_ ?_ hperm
      · show s.2.1.toK3 = _
        rw [h2, hentry.1, matTerms_eq, pow_add]
      · show s.2.2.toK3 = _
        rw [h3, hentry.1, hentry.2, accSum_append, matTerms_eq]
    · intro t ht
      simp only [matTerms, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨p, hp, c, -, rfl⟩ := ht
      exact (h4 p hp).2

/-! ## The matrix loop and the dimensions loop -/

theorem flatMap_range_succ {β : Type} (g : ℕ → List β) (j : ℕ) :
    (List.range (j + 1)).flatMap g = (List.range j).flatMap g ++ g j := by
  rw [List.range_succ, List.flatMap_append]; simp

/-- **One commitment's matrices.** -/
theorem matLoop (f : S12 → S12) (L index : ℕ) (alpha : EF3) (input : Array BatchOpening) (a : ℕ)
    (rnd : RoundClaim) (bo : BatchOpening) (hbo : input.getD a default = bo)
    (hsz : bo.openedValues.size = rnd.mats.length)
    (P : List Term) (Hs : List ℕ) (ro : Array (ℕ × EF3 × EF3))
    (hinv : RoInv alpha.toK3 (qt L index input) P Hs ro.toList) :
    let s := (forIn (rnd.mats.zip bo.openedValues.toList) (none, ro) (matBody L index alpha)).eval f
    s.1 = some none ∨
      (s.1 = none ∧ RoInv alpha.toK3 (qt L index input) (P ++ roundTerms a rnd)
          (Hs ++ rnd.mats.map (·.logSize + logBlowup)) s.2.toList ∧
        ∀ t ∈ roundTerms a rnd, t.z.toK3 ≠ xAt L index t.lh) := by
  intro s
  have hlen : (rnd.mats.zip bo.openedValues.toList).length = rnd.mats.length := by simp [hsz]
  have key := forIn_inv f (rnd.mats.zip bo.openedValues.toList) (none, ro) (matBody L index alpha)
    _ (fun e he => he)
    (fun j (s : Option (Option (List (ℕ × EF3))) × Array (ℕ × EF3 × EF3)) =>
      s.1 = none ∧ RoInv alpha.toK3 (qt L index input)
          (P ++ (List.range j).flatMap fun b => matTerms a b (rnd.mats.getD b default))
          (Hs ++ (rnd.mats.take j).map (·.logSize + logBlowup)) s.2.toList ∧
        ∀ t ∈ (List.range j).flatMap (fun b => matTerms a b (rnd.mats.getD b default)),
          t.z.toK3 ≠ xAt L index t.lh)
    (fun s => s.1 = some none) ⟨rfl, by simpa using hinv, by simp⟩ (fun j hj st hst _ => by
      obtain ⟨-, hI, hav⟩ := hst
      have hj' : j < rnd.mats.length := hlen ▸ hj
      have hjo : j < bo.openedValues.size := hsz ▸ hj'
      have hel : (rnd.mats.zip bo.openedValues.toList)[j] = (rnd.mats[j], bo.openedValues[j]) := by
        simp
      have hrow : (input.getD a default).openedValues.getD j #[] = bo.openedValues[j] := by
        rw [hbo, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjo, Option.getD_some]
      rw [hel]
      obtain ⟨r0, ro0⟩ := st
      rcases matStep f L index alpha input a j rnd.mats[j] bo.openedValues[j] hrow _ _ r0 ro0 hI
        with h | ⟨ro', h, hI', hav'⟩
      · right; exact ⟨_, h, rfl⟩
      · left
        have hgd : rnd.mats.getD j default = rnd.mats[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
        have htk : (rnd.mats.take (j + 1)).map (·.logSize + logBlowup) =
            (rnd.mats.take j).map (·.logSize + logBlowup) ++ [rnd.mats[j].logSize + logBlowup] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj']
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        refine ⟨_, h, rfl, ?_, ?_⟩
        · rw [flatMap_range_succ, hgd, htk, ← List.append_assoc, ← List.append_assoc]
          exact hI'
        · intro t ht
          rw [flatMap_range_succ, List.mem_append, hgd] at ht
          rcases ht with ht | ht
          · exact hav t ht
          · exact hav' t ht)
  rcases key with ⟨h1, h2, h3⟩ | h
  · right
    rw [hlen] at h2 h3
    rw [List.take_length] at h2
    exact ⟨h1, h2, h3⟩
  · left; exact h

/-- The dimensions loop computes `dimsOf` (or returns early). -/
theorem dimsLoop (f : S12 → S12) (mats : List MatClaim) :
    let s := (forIn mats (none, []) dimsBody).eval f
    s.1 = some none ∨ (s.1 = none ∧ s.2 = mats.map fun mat =>
      ((mat.points.headD default).2.size, 2 ^ (mat.logSize + logBlowup))) := by
  intro s
  have key := forIn_inv f mats (none, []) dimsBody _ (fun e he => he)
    (fun j (s : Option (Option (List (ℕ × EF3))) × List (ℕ × ℕ)) => s.1 = none ∧
      s.2 = (mats.take j).map fun mat =>
        ((mat.points.headD default).2.size, 2 ^ (mat.logSize + logBlowup)))
    (fun s => s.1 = some none) ⟨rfl, rfl⟩ (fun j hj st hst _ => by
      obtain ⟨-, h2⟩ := hst
      rcases hp : mats[j].points with _ | ⟨⟨z, vals⟩, tl⟩
      · right
        refine ⟨(some none, st.2), ?_, rfl⟩
        simp only [dimsBody, hp]; rfl
      · left
        refine ⟨_, by simp only [dimsBody, hp]; rfl, rfl, ?_⟩
        have htk : (mats.take (j + 1)).map (fun mat =>
            ((mat.points.headD default).2.size, 2 ^ (mat.logSize + logBlowup))) =
            (mats.take j).map (fun mat =>
              ((mat.points.headD default).2.size, 2 ^ (mat.logSize + logBlowup))) ++
            [((mats[j].points.headD default).2.size, 2 ^ (mats[j].logSize + logBlowup))] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj]
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        rw [htk, ← h2, hp]
        rfl)
  rcases key with ⟨h1, h2⟩ | h
  · right; rw [List.take_length] at h2; exact ⟨h1, h2⟩
  · left; exact h

/-! ## One commitment -/

/-- **One commitment**: an early `return none`, or the Merkle check passed (with its calls in
`W`) and the accumulator absorbs the commitment's terms. -/
theorem rndStep (f : S12 → S12) (W : List (S12 × S12)) (L index : ℕ) (alpha : EF3)
    (input : Array BatchOpening) (a : ℕ) (rnd : RoundClaim) (bo : BatchOpening)
    (hbo : input.getD a default = bo) (P : List Term) (Hs : List ℕ)
    (r0 : Option (Option (List (ℕ × EF3)))) (ro : Array (ℕ × EF3 × EF3))
    (hinv : RoInv alpha.toK3 (qt L index input) P Hs ro.toList)
    (hW : ∀ e ∈ (rndBody L index alpha (rnd, bo) (r0, ro)).log f, e ∈ W) :
    (∃ ro', (rndBody L index alpha (rnd, bo) (r0, ro)).eval f = .done (some none, ro')) ∨
      ∃ ro', (rndBody L index alpha (rnd, bo) (r0, ro)).eval f = .yield (none, ro') ∧
        RoInv alpha.toK3 (qt L index input) (P ++ roundTerms a rnd)
          (Hs ++ rnd.mats.map (·.logSize + logBlowup)) ro'.toList ∧
        (∀ t ∈ roundTerms a rnd, t.z.toK3 ≠ xAt L index t.lh) ∧
        bo.openedValues.size = rnd.mats.length ∧
        (merkleVerify rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd)) bo.openedValues
          bo.openingProof).eval f = true ∧
        ∀ e ∈ (merkleVerify rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd))
          bo.openedValues bo.openingProof).log f, e ∈ W := by
  unfold rndBody at hW ⊢
  dsimp only at hW ⊢
  by_cases hs : (bo.openedValues.size != rnd.mats.length) = true
  · left; rw [ite_eq_left hs]; exact ⟨_, rfl⟩
  rw [ite_eq_right hs] at hW ⊢
  have hsz : bo.openedValues.size = rnd.mats.length := by simpa using hs
  rw [Prog.eval_bind]
  rw [Prog.log_bind] at hW
  have hd := dimsLoop f rnd.mats
  generalize (forIn rnd.mats (none, []) dimsBody).eval f = ds at hd hW ⊢
  rcases hd with hd | ⟨hd1, hd2⟩
  · left; rw [hd]; exact ⟨_, rfl⟩
  rw [hd1] at hW ⊢
  dsimp only [brk] at hW ⊢
  rw [hd2] at hW ⊢
  rw [Prog.eval_bind]
  rw [Prog.log_bind] at hW
  have hmW : ∀ e ∈ (merkleVerify rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd))
      bo.openedValues bo.openingProof).log f, e ∈ W :=
    fun e he => hW e (List.mem_append_right _ (List.mem_append_left _ he))
  generalize hmb : Prog.eval f (merkleVerify rnd.commit _ _ bo.openedValues bo.openingProof) = mb
  have hmb' : (merkleVerify rnd.commit (dimsOf rnd) (index >>> (L - maxLhOf rnd))
      bo.openedValues bo.openingProof).eval f = mb := hmb
  cases mb
  · left; exact ⟨_, rfl⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [Prog.eval_bind]
  have hml := matLoop f L index alpha input a rnd bo hbo hsz P Hs ro hinv
  generalize (forIn (rnd.mats.zip bo.openedValues.toList) (none, ro) (matBody L index alpha)).eval f
    = ms at hml ⊢
  rcases hml with h1 | ⟨h1, h2, h3⟩
  · left; rw [h1]; exact ⟨_, rfl⟩
  · right; rw [h1]
    exact ⟨_, rfl, h2, h3, hsz, hmb', hmW⟩

/-! ## The whole of `openInput` -/

/-- **What an accepting `openInput` establishes** (with every call in `W`). -/
structure OpenInputOK (f : S12 → S12) (W : List (S12 × S12)) (L index : ℕ) (alpha : EF3)
    (input : Array BatchOpening) (rounds : List RoundClaim) (ro : List (ℕ × EF3)) : Prop where
  /-- One batch opening per commitment. -/
  size : input.size = rounds.length
  /-- One opened row per matrix. -/
  osize : ∀ a < rounds.length,
    (input.getD a default).openedValues.size = (rounds.getD a default).mats.length
  /-- Every commitment's Merkle check passed, with its calls in `W`. -/
  merkle : ∀ a < rounds.length,
    (merkleVerify (rounds.getD a default).commit (dimsOf (rounds.getD a default))
      (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default).openedValues
      (input.getD a default).openingProof).eval f = true ∧
    ∀ e ∈ (merkleVerify (rounds.getD a default).commit (dimsOf (rounds.getD a default))
      (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default).openedValues
      (input.getD a default).openingProof).log f, e ∈ W
  /-- No opening point is the queried point. -/
  avoid : ∀ t ∈ termList rounds, t.z.toK3 ≠ xAt L index t.lh
  /-- Strictly decreasing heights. -/
  sorted : ro.Pairwise (fun p q => q.1 < p.1)
  /-- The heights are the opened heights. -/
  heights : ∀ h, h ∈ heightsOf rounds ↔ ∃ v, (h, v) ∈ ro
  /-- The reduced opening of each height. -/
  value : ∀ p ∈ ro, p.2.toK3 = accSum alpha.toK3 (qt L index input) (termsAt rounds p.1)

theorem getD_eq_getElem_list {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) :
    l.getD i default = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_eq_getElem_arr {α : Type} {l : Array α} {i : ℕ} (h : i < l.size) (d : α) :
    l.getD i d = l[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

/-- **`openInput` accepted.** -/
theorem openInput_spec {f : S12 → S12} {W : List (S12 × S12)} {L index : ℕ} {alpha : EF3}
    {input : Array BatchOpening} {rounds : List RoundClaim} {ro : List (ℕ × EF3)}
    (h : (openInput L index alpha input rounds).eval f = some ro)
    (hW : ∀ e ∈ (openInput L index alpha input rounds).log f, e ∈ W) :
    OpenInputOK f W L index alpha input rounds ro := by
  rw [openInput_eq] at h hW
  by_cases hs : (input.size != rounds.length) = true
  · rw [ite_eq_left hs] at h; cases h
  rw [ite_eq_right hs] at h hW
  have hsz : input.size = rounds.length := by simpa using hs
  rw [Prog.eval_bind] at h
  rw [Prog.log_bind] at hW
  have hlen : (rounds.zip input.toList).length = rounds.length := by simp [hsz]
  have key := forIn_inv f (rounds.zip input.toList) (none, #[]) (rndBody L index alpha) W
    (fun e he => hW e (List.mem_append_left _ he))
    (fun j (s : Option (Option (List (ℕ × EF3))) × Array (ℕ × EF3 × EF3)) =>
      s.1 = none ∧
      RoInv alpha.toK3 (qt L index input)
          ([] ++ (List.range j).flatMap fun a => roundTerms a (rounds.getD a default))
          ([] ++ (rounds.take j).flatMap fun rnd => rnd.mats.map (·.logSize + logBlowup))
          s.2.toList ∧
      (∀ t ∈ (List.range j).flatMap (fun a => roundTerms a (rounds.getD a default)),
        t.z.toK3 ≠ xAt L index t.lh) ∧
      ∀ a < j, (input.getD a default).openedValues.size = (rounds.getD a default).mats.length ∧
        (merkleVerify (rounds.getD a default).commit (dimsOf (rounds.getD a default))
          (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default).openedValues
          (input.getD a default).openingProof).eval f = true ∧
        ∀ e ∈ (merkleVerify (rounds.getD a default).commit (dimsOf (rounds.getD a default))
          (index >>> (L - maxLhOf (rounds.getD a default))) (input.getD a default).openedValues
          (input.getD a default).openingProof).log f, e ∈ W)
    (fun s => s.1 = some none)
    ⟨rfl, ⟨by simp, by simp, by simp, by simp⟩, by simp, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    (fun j hj st hst hbW => by
      obtain ⟨-, hI, hav, hfacts⟩ := hst
      have hj' : j < rounds.length := hlen ▸ hj
      have hji : j < input.size := hsz ▸ hj'
      have hel : (rounds.zip input.toList)[j] = (rounds[j], input[j]) := by simp
      rw [hel] at hbW ⊢
      obtain ⟨r0, ro0⟩ := st
      have hbo : input.getD j default = input[j] := getD_eq_getElem_arr hji _
      have hgd : rounds.getD j default = rounds[j] := getD_eq_getElem_list hj'
      rcases rndStep f W L index alpha input j rounds[j] input[j] hbo _ _ r0 ro0 hI hbW with
        ⟨ro', h⟩ | ⟨ro', h, hI', hav', hos, hmv, hmW⟩
      · right; exact ⟨_, h, rfl⟩
      · left
        refine ⟨_, h, rfl, ?_, ?_, ?_⟩
        · rw [flatMap_range_succ, List.take_add_one, List.getElem?_eq_getElem hj', hgd,
            Option.toList_some, List.flatMap_append, List.flatMap_singleton,
            ← List.append_assoc, ← List.append_assoc]
          exact hI'
        · intro t ht
          rw [flatMap_range_succ, List.mem_append, hgd] at ht
          rcases ht with ht | ht
          · exact hav t ht
          · exact hav' t ht
        · intro a ha
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
          · exact hfacts a ha
          · rw [hbo, hgd]; exact ⟨hos, hmv, hmW⟩)
  generalize hs0 : (forIn (rounds.zip input.toList) (none, #[]) (rndBody L index alpha)).eval f
    = s at key h
  rcases key with ⟨h1, hI, hav, hfacts⟩ | h1
  swap
  · simp only [post, brk, h1] at h
    cases h
  rw [hlen, List.take_length, List.nil_append, List.nil_append] at hI
  rw [hlen] at hav hfacts
  have hT : (List.range rounds.length).flatMap (fun a => roundTerms a (rounds.getD a default)) =
      termList rounds := rfl
  rw [hT] at hI hav
  -- after the commitment loop
  simp only [post, brk, h1] at h
  rw [Prog.eval_bind] at h
  have hvan : ((forIn s.2 (none, ()) vanBody).eval f).1 = none ∨
      ((forIn s.2 (none, ()) vanBody).eval f).1 = some none := by
    rw [← Array.forIn_toList]
    refine forIn_inv f s.2.toList (none, ()) vanBody _ (fun e he => he) (fun _ s => s.1 = none)
      (fun s => s.1 = some none) rfl (fun j _ st _ _ => ?_)
    rcases s.2.toList[j] with ⟨lh, x1, acc⟩
    by_cases hc : (lh == logBlowup && !acc.isZero) = true
    · right; exact ⟨_, by simp only [vanBody, hc, ite_true]; rfl, rfl⟩
    · left; exact ⟨_, by simp only [vanBody, hc]; rfl, rfl⟩
  generalize (forIn s.2 (none, ()) vanBody).eval f = vs at h hvan
  rcases vs with ⟨_ | r, u⟩
  swap
  · dsimp only [brk] at h hvan
    rcases hvan with hvan | hvan
    · cases hvan
    · cases hvan; cases h
  dsimp only [brk] at h
  have hro := (Option.some.inj h).symm
  clear h
  subst hro
  set sorted := s.2.toList.mergeSort fun a b => decide (a.1 ≥ b.1) with hsorted
  have hperm : sorted.Perm s.2.toList := List.mergeSort_perm _ _
  have hmem : ∀ p, p ∈ sorted.map (fun x => (x.1, x.2.2)) ↔
      ∃ e ∈ s.2.toList, e.1 = p.1 ∧ e.2.2 = p.2 := by
    intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, hperm.mem_iff.1 he, rfl, rfl⟩
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, hperm.mem_iff.2 he, by rw [h1, h2]⟩
  have hflat : rounds.flatMap (fun rnd => rnd.mats.map (·.logSize + logBlowup)) =
      (rounds.flatMap (·.mats)).map (·.logSize + logBlowup) := by
    rw [List.map_flatMap]
  refine ⟨hsz, fun a ha => (hfacts a ha).1, fun a ha => (hfacts a ha).2, hav, ?_, ?_, ?_⟩
  · -- sorted, strictly decreasing
    have hp1 : sorted.Pairwise (fun a b => decide (a.1 ≥ b.1) = true) :=
      List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; omega)
        (fun a b => by simp; omega) _
    have hnd : (sorted.map (·.1)).Nodup := (hperm.map _).nodup_iff.2 hI.nodup
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
    rw [List.pairwise_map]
    refine (hp1.and hnd).imp fun ⟨h1, h2⟩ => ?_
    simp only [decide_eq_true_eq] at h1
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  · intro h
    rw [heightsOf, List.mem_toFinset, ← hflat, ← hI.mem]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e.2.2, (hmem _).2 ⟨e, he, rfl, rfl⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨e, he, h1, -⟩ := (hmem _).1 hv
      exact ⟨e, he, h1⟩
  · intro p hp
    obtain ⟨e, he, h1, h2⟩ := (hmem _).1 hp
    rw [← h2, ← h1]
    exact (hI.val e he).2

end Verifier.V4.Pcs
