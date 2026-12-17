import Verifier.V4.Proof.Ipm.DetBatch

/-!
# Det step: the shared LogUp pair is good (`logup_good`)

The shared call `S.call` is not bad (`not_bad`): its chain is
not in `roundChains (X.hist x) bs`.  Its absorbed list `A = encShared shards` is a cross-shard
transcript (`IsShared A`: `rd A 0 = shardTag`; `sharedN A = n` (`val_small`, `numShards_lt`);
the binding offsets `bindOffs A n 6` are `6 + Σ_{i<j} bindLen k_i` with `bK A o_j = k_j ∈
{4, 5}` (`bK_bind`, `length_encBinding`, `Decode.lean`); `A.length = bindEnd A n 6`), so
`roundChains = chal2Set (badLogUp h A)` and (`mem_chal2Set_iff`, `S.eq1`, `S.eq2`)
`(α_L, β_L) ∉ guard2 (badLogUp h A)`.  The data is the shards': `bShape A (sharedOff A j) =
(X.sh j).shape` (`bW_bind`, `bDb_bind`, `bPub_bind`), and `(sharedO h A j).main/pre =
(X.O j).main/pre` — `bMain`/`bPre` are the shard's main/preprocessed roots (`bMain_bind`,
`bPre_bind`), created before `h` (`hR`); the claims `skelClaims … EF3.zero` have the shard's
dimensions (`dimPart_skel`, `inputAt_dimPart`, `Dims.lean`; `inputAt_prefix`, `RoundData.lean`).
`LogUpRoundGood n S main pre` reads `S j`, `main j`, `pre j` only for `j < n` (`jointOccs` is a
`flatMap` over `List.range n`).  Guard: `card_bad_logup_round` (`≤ logupNumerator · |K3|`) and
`round_margin` (`logupNumerator · 2^134 < |K3|`), so `card · 2^134 ≤ |K3|²`.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs OracleComp Finset Polynomial

/-! ## The bindings of the cross-shard transcript -/

/-- What shard `sh`'s binding absorbs. -/
def encB (sh : Shard) : List Fp := encBinding sh.spec sh.proof sh.preRoot

/-- The offsets and the end of consecutive bindings. -/
theorem bindOffs_flat : ∀ (L : List Shard) (pre rest : List Fp),
    (∀ sh ∈ L, sh.proof.mainCommit.size = 1) →
    bindOffs (pre ++ (L.flatMap encB ++ rest)) L.length pre.length =
        (List.range L.length).map (fun j => pre.length + ((L.take j).flatMap encB).length) ∧
      bindEnd (pre ++ (L.flatMap encB ++ rest)) L.length pre.length =
        pre.length + (L.flatMap encB).length
  | [], pre, rest, _ => by simp [bindOffs, bindEnd]
  | sh :: L, pre, rest, hc => by
    have hc0 := hc sh (by simp)
    have hstep : pre.length + bindLen (rd (pre ++ ((sh :: L).flatMap encB ++ rest)) pre.length).val =
        (pre ++ encB sh).length := by
      have := bK_bind pre (L.flatMap encB ++ rest) sh.spec sh.proof sh.preRoot hc0
      unfold bK at this
      unfold encB at this ⊢
      rw [List.flatMap_cons, List.append_assoc, this, List.length_append,
        length_encBinding _ _ _ hc0]
    have e : pre ++ ((sh :: L).flatMap encB ++ rest) =
        (pre ++ encB sh) ++ (L.flatMap encB ++ rest) := by
      simp [List.append_assoc]
    obtain ⟨ih1, ih2⟩ := bindOffs_flat L (pre ++ encB sh) rest (fun s hs => hc s (by simp [hs]))
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, bindOffs, hstep, e, ih1, List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def, List.length_append, Nat.add_assoc]
    · rw [List.length_cons, bindEnd, hstep, e, ih2]
      simp [Nat.add_assoc]

theorem flatMap_split {α β : Type} (g : α → List β) (L : List α) {j : ℕ} (hj : j < L.length) :
    L.flatMap g = (L.take j).flatMap g ++ (g L[j] ++ (L.drop (j + 1)).flatMap g) := by
  have e : L.take j ++ (L[j] :: L.drop (j + 1)) = L := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  calc L.flatMap g = (L.take j ++ (L[j] :: L.drop (j + 1))).flatMap g := by rw [e]
    _ = _ := by rw [List.flatMap_append, List.flatMap_cons]

/-- **The cross-shard transcript, decoded**: tag, count, and binding `j` at `sharedOff`. -/
theorem shared_decode (shards : List Shard) (hc : ∀ sh ∈ shards, sh.proof.mainCommit.size = 1)
    (hn : shards.length < 2 ^ 61) :
    rd (encShared shards) 0 = (shardTag : Fp) ∧ sharedN (encShared shards) = shards.length ∧
      bindEnd (encShared shards) shards.length 6 = (encShared shards).length ∧
      bindOffs (encShared shards) shards.length 6 =
        (List.range shards.length).map (fun j => 6 + ((shards.take j).flatMap encB).length) ∧
      ∀ j (hj : j < shards.length), sharedOff (encShared shards) j =
        6 + ((shards.take j).flatMap encB).length ∧ ∃ P R,
        encShared shards = P ++ (encB shards[j] ++ R) ∧
        P.length = 6 + ((shards.take j).flatMap encB).length := by
  set pre := encUsize shardTag ++ encUsize shards.length with hpre
  have hpl : pre.length = 6 := rfl
  have hA : encShared shards = pre ++ (shards.flatMap encB ++ []) := by
    rw [List.append_nil, hpre, List.append_assoc]; rfl
  have hN : sharedN (encShared shards) = shards.length := by
    unfold sharedN
    rw [hA, rd_append_left (by rw [hpl]; omega), hpre,
      show 3 = (encUsize shardTag).length + 0 from rfl, rd_append_right]
    exact val_small (by omega)
  obtain ⟨ho, he⟩ := bindOffs_flat shards pre [] hc
  rw [hpl, ← hA] at ho he
  refine ⟨rfl, hN, by rw [he, hA]; simp [hpl], ho, fun j hj => ⟨?_, ?_⟩⟩
  · unfold sharedOff
    rw [hN, ho, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  · refine ⟨pre ++ (shards.take j).flatMap encB, (shards.drop (j + 1)).flatMap encB, ?_, ?_⟩
    · rw [hA, List.append_nil, flatMap_split encB shards hj]; simp only [List.append_assoc]
    · simp [hpl]

/-- **The data of shard `j`'s binding** (at `o` in `A`): its shape, and — its main and
preprocessed roots created in `h` — its main and preprocessed polynomials. -/
theorem shared_data (X : Ctx) {j : ℕ} (hj : j < X.n) {A P R : List Fp} {o : ℕ}
    (hA : A = P ++ (encB (X.sh j) ++ R)) (ho : P.length = o) {h : Hist 6} (hp : h <+: X.t)
    (hr : ∀ a, (a = 0 ∨ a = 2) →
      ∃ i, rootIdx h (rootOf ((X.OC j).getD a default).commit) = some i) :
    bShape A o = (X.sh j).shape ∧
    (oraclesOf (committedAt h (skelClaims (bW A o) (bDb A o) EF3.zero)
      (fun a => if a = 0 then bMain A o else bPre A o) (fun _ => 0) (fun _ => 0) (fun _ => 0))
      (bW A o) (bDb A o)).main = (X.O j).main ∧
    (oraclesOf (committedAt h (skelClaims (bW A o) (bDb A o) EF3.zero)
      (fun a => if a = 0 then bMain A o else bPre A o) (fun _ => 0) (fun _ => 0) (fun _ => 0))
      (bW A o) (bDb A o)).pre = (X.O j).pre := by
  subst hA ho
  have hS := X.shape hj
  have hc := main_size (X.commits hj)
  have S := shapeSizes_of hS
  have hw : bW (P ++ (encB (X.sh j) ++ R)) P.length = (X.sh j).spec.withInput :=
    bW_bind P R (X.sh j).spec (X.sh j).proof (X.sh j).preRoot hc
  have hdb : bDb (P ++ (encB (X.sh j) ++ R)) P.length = (X.sh j).shape.db :=
    bDb_bind P R (X.sh j).spec (X.sh j).proof (X.sh j).preRoot hc S.db_size S.db_le
  have hpub : bPub (P ++ (encB (X.sh j) ++ R)) P.length = (X.sh j).shape.pub :=
    bPub_bind P R (X.sh j).spec (X.sh j).proof (X.sh j).preRoot hc
  have hshape : bShape (P ++ (encB (X.sh j) ++ R)) P.length = (X.sh j).shape := by
    unfold bShape
    rw [hw, hdb, hpub]
    rfl
  have hm : bMain (P ++ (encB (X.sh j) ++ R)) P.length = rootOf ((X.OC j).getD 0 default).commit :=
    (bMain_bind P R (X.sh j).spec (X.sh j).proof (X.sh j).preRoot hc).trans (rootOf_one hc).symm
  have hpr : bPre (P ++ (encB (X.sh j) ++ R)) P.length = rootOf ((X.OC j).getD 2 default).commit :=
    bPre_bind P R (X.sh j).spec (X.sh j).proof (X.sh j).preRoot hc
  have hdim : dimPart (claimsShape (skelClaims (X.sh j).spec.withInput (X.sh j).shape.db EF3.zero)) =
      dimPart (claimsShape (X.OC j)) := dimPart_skel S EF3.zero (X.ch j).zeta
  have e : ∀ a, (a = 0 ∨ a = 2) →
      inputAt h (skelClaims (X.sh j).spec.withInput (X.sh j).shape.db EF3.zero)
        (fun a => if a = 0 then bMain (P ++ (encB (X.sh j) ++ R)) P.length
          else bPre (P ++ (encB (X.sh j) ++ R)) P.length) a = (X.C j).input a := by
    intro a ha
    show _ = inputAt X.t (X.OC j) (fun a => rootOf ((X.OC j).getD a default).commit) a
    rw [inputAt_dimPart hdim, inputAt_roots h _ (r2 := fun a => rootOf ((X.OC j).getD a default).commit)
      (by rcases ha with rfl | rfl <;> simp only [hm, hpr] <;> rfl), inputAt_prefix hp _ _ (hr a ha)]
  refine ⟨hshape, ?_, ?_⟩ <;> funext i c <;>
    simp only [oraclesOf, decAt, committedAt, Ctx.O, hw, hdb, e 0 (Or.inl rfl), e 2 (Or.inr rfl)]

/-- `LogUpRoundGood` reads the shapes and polynomials of shards `j < n` only. -/
theorem logUpRoundGood_congr {n : ℕ} {S S' : ℕ → ShardShape} {main main' pre pre' : ℕ → ℕ → ℕ → Fp[X]}
    (h : ∀ k < n, S k = S' k ∧ main k = main' k ∧ pre k = pre' k) (aL bL : K3) :
    LogUpRoundGood n S main pre aL bL ↔ LogUpRoundGood n S' main' pre' aL bL := by
  unfold LogUpRoundGood
  have e : jointOccs n S (fun k => ⟨main k, pre k, fun _ _ => 0, fun _ _ _ => 0⟩) =
      jointOccs n S' (fun k => ⟨main' k, pre' k, fun _ _ => 0, fun _ _ _ => 0⟩) := by
    unfold jointOccs
    refine List.flatMap_congr fun k hk => ?_
    obtain ⟨h1, h2, h3⟩ := h k (List.mem_range.1 hk)
    simp only [h1, h2, h3]
  rw [e]

/-- The round chains of a cross-shard transcript. -/
theorem roundChains_shared {h : Hist 6} {bs : List (List Fp)} (hs : IsShared bs.flatten) :
    roundChains h bs = chal2Set (badLogUp h bs.flatten) := by
  unfold roundChains; simp only [ite_eq_left hs]

/-- **The shared LogUp pair is good** for all shards' main and preprocessed polynomials. -/
theorem logup_good (X : Ctx) (S : SharedCall X) (hR : SharedRootsBefore X S) :
    LogUpRoundGood X.n (fun k => (X.sh k).shape) (fun k => (X.O k).main) (fun k => (X.O k).pre)
      X.R.run.shared.1.toK3 X.R.run.shared.2.toK3 := by
  have hc : ∀ sh ∈ X.R.run.shards, sh.proof.mainCommit.size = 1 :=
    fun sh hs => main_size (X.R.checks.commits sh hs)
  obtain ⟨h0, hN, hend, hoffs, hj'⟩ :=
    shared_decode X.R.run.shards hc (numShards_lt X.R.run X.R.checks)
  set A := encShared X.R.run.shards with hAdef
  have hn : X.R.run.shards.length = X.n := rfl
  -- binding `j` of `A` is shard `j`'s
  have hsplit : ∀ j (hj : j < X.n), ∃ P R, A = P ++ (encB (X.sh j) ++ R) ∧
      P.length = sharedOff A j := by
    intro j hj
    obtain ⟨hoj, P, R, e, hP⟩ := hj' j hj
    have hsh : X.sh j = X.R.run.shards[j] := by
      show X.R.run.shards.getD j default = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact ⟨P, R, by rw [hsh]; exact e, hP.trans hoj.symm⟩
  have hdata : ∀ j < X.n, bShape A (sharedOff A j) = (X.sh j).shape ∧
      (sharedO (X.hist S.call.x) A j).main = (X.O j).main ∧
      (sharedO (X.hist S.call.x) A j).pre = (X.O j).pre := by
    intro j hj
    obtain ⟨P, R, e, hP⟩ := hsplit j hj
    exact shared_data X hj e hP (X.hist_prefix _) (hR j hj)
  -- `A` is a cross-shard transcript
  have hshared : IsShared A := by
    refine ⟨h0, ?_, ?_⟩
    · rw [hN]; exact hend.symm
    · intro o ho
      rw [hN, hoffs] at ho
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
      have hj : j < X.n := List.mem_range.1 hj
      obtain ⟨P, R, e, hP⟩ := hsplit j hj
      rw [← (hj' j hj).1, ← hP, e, show bK (P ++ (encB (X.sh j) ++ R)) P.length =
        (X.sh j).spec.airs.length from bK_bind P R (X.sh j).spec (X.sh j).proof (X.sh j).preRoot
          (main_size (X.commits hj))]
      unfold ShardSpec.airs
      rw [shardAirs_length]
      split <;> simp
  -- the guard holds: at most `logupNumerator · |K3|` bad pairs, `logupNumerator · 2^134 < |K3|`
  have hcongr : ∀ x : K3 × K3, LogUpRoundGood (sharedN A) (fun j => bShape A (sharedOff A j))
      (fun j => (sharedO (X.hist S.call.x) A j).main) (fun j => (sharedO (X.hist S.call.x) A j).pre)
      x.1 x.2 ↔ LogUpRoundGood X.n (fun k => (X.sh k).shape) (fun k => (X.O k).main)
        (fun k => (X.O k).pre) x.1 x.2 := by
    intro x
    rw [hN, hn]
    exact logUpRoundGood_congr (fun k hk => hdata k hk) x.1 x.2
  have hguard : (badLogUp (X.hist S.call.x) A).card * 2 ^ 134 ≤ Fintype.card K3 ^ 2 := by
    classical
    have hsub : badLogUp (X.hist S.call.x) A ⊆ univ.filter fun x : K3 × K3 =>
        ¬ LogUpRoundGood X.n (fun k => (X.sh k).shape) (fun k => (X.O k).main)
          (fun k => (X.O k).pre) x.1 x.2 := by
      intro x hx
      simp only [badLogUp, mem_filter, mem_univ, true_and] at hx ⊢
      exact fun hg => hx ((hcongr x).2 hg)
    have hB := (card_le_card hsub).trans (card_bad_logup_round X.n (fun k => (X.sh k).shape)
      (fun k => (X.O k).main) (fun k => (X.O k).pre)
      (fun k _ => ⟨(X.sh k).spec.withInput, rfl⟩))
    have hm : logupNumerator X.n (fun k => (X.sh k).shape) * 2 ^ 134 < Fintype.card K3 :=
      (round_margin X.R.run X.R.checks).1
    generalize logupNumerator X.n (fun k => (X.sh k).shape) = N at hB hm
    generalize (badLogUp (X.hist S.call.x) A).card = b at hB ⊢
    generalize Fintype.card K3 = q at hB hm ⊢
    calc b * 2 ^ 134 ≤ N * q * 2 ^ 134 := Nat.mul_le_mul_right _ hB
      _ = N * 2 ^ 134 * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right _ hm.le
      _ = q ^ 2 := (sq q).symm
  -- the shared call is not bad
  have hnb : iterList X.π (X.π S.call.x) 42 ∉ roundChains (X.hist S.call.x) S.call.bs :=
    (not_bad X.ht X.hnc X.hc S.call.chain S.call.inT).2.1
  have hflat : S.call.bs.flatten = A := S.call.flat
  rw [roundChains_shared (by rw [hflat]; exact hshared), hflat, mem_chal2Set_iff, ← S.eq1, ← S.eq2]
    at hnb
  unfold guard2 at hnb
  rw [ite_eq_left hguard] at hnb
  simp only [badLogUp, mem_filter, mem_univ, true_and, not_not] at hnb
  exact (hcongr (X.R.run.shared.1.toK3, X.R.run.shared.2.toK3)).1 hnb

end Verifier.V4.Ipm
