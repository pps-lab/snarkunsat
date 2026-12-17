import Verifier.V4.Proof.Ipm.PcsRounds
import Verifier.V4.Proof.Ipm.Extract

/-!
# Which calls absorb the roots

`ObsD π P D`: after the observing program `P` and any flushing continuation, each digest of
`D` is absorbed (aligned or split) by a call on the chain (`observeDigest_absorbed`):
for the binding (`obsD_observeBinding`: the main and preprocessed roots), a shard's
observations before `α` (`obsD_preAlpha`, + the permutation root), the cross-shard
observations (`obsD_sharedPre`, every shard's roots).  `rootIdx_before`: a root absorbed by a
call no later than `x` was created before `x` first occurs, so extraction at `x`'s history
sees it.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Verifier.V4.Challenger Verifier.V4.Pcs

variable {π : Equiv.Perm St12}

/-- **An observing program that absorbs the digests `D`**: after it and any flushing
continuation, each digest of `D` is absorbed by a call on the chain. -/
def ObsD (π : Equiv.Perm St12) (P : T PUnit) (D : List Digest) : Prop :=
  ChSpec π P ∧ ∀ c xs bs, ChInv π c xs bs → ∀ {β : Type} (Q : T β), ChSpec π Q → ChCall π Q →
    ∀ d ∈ D, ∃ x' ys bs', DChain π ys x' bs' ∧ DigestIn (digestBlk d) bs' ∧
      ys ++ [x'] <+: xs ++ (((P >>= fun _ => Q).run c).log (liftPerm12 π)).map (·.1.toSt)

theorem obsD_nil {P : T PUnit} (h : ChSpec π P) : ObsD π P [] := ⟨h, by intro c xs bs hc β Q hQ hQc d hd; exact absurd hd List.not_mem_nil⟩

theorem obsD_observeDigest (d : Digest) : ObsD π (observeDigest d) [d] :=
  ⟨chSpec_observeDigest d, fun c xs bs hc β Q hQ hQc d' hd' => by
    rw [List.mem_singleton] at hd'; subst hd'
    exact observeDigest_absorbed hc d' hQ hQc⟩

theorem obsD_bind {P : T PUnit} {g : PUnit → T PUnit} {D1 D2 : List Digest} (hP : ObsD π P D1)
    (hg : ObsD π (g PUnit.unit) D2) : ObsD π (P >>= g) (D1 ++ D2) := by
  refine ⟨chSpec_bind hP.1 fun u => by cases u; exact hg.1, fun c xs bs hc β Q hQ hQc d hd => ?_⟩
  rcases List.mem_append.1 hd with hd | hd
  · obtain ⟨x', ys, bs', h1, h2, h3⟩ := hP.2 c xs bs hc (g PUnit.unit >>= fun _ => Q)
      (chSpec_bind hg.1 fun _ => hQ) (chCall_bind_right hg.1 fun _ => hQc) d hd
    refine ⟨x', ys, bs', h1, h2, ?_⟩
    have e : ((P >>= g) >>= fun _ => Q) = (P >>= fun _ => g PUnit.unit >>= fun _ => Q) := by
      rw [bind_assoc]
    rw [e]; exact h3
  · obtain ⟨xs1, bs1, h1, hl1, -⟩ := hP.1 c xs bs hc
    obtain ⟨x', ys, bs', k1, k2, k3⟩ := hg.2 _ _ _ h1 Q hQ hQc d hd
    refine ⟨x', ys, bs', k1, k2, ?_⟩
    rw [bind_assoc, StateT.run_bind, Prog.log_bind, List.map_append, hl1, ← List.append_assoc]
    convert k3 using 4

theorem forIn_yield_eq_forM {β : Type} (X : β → T PUnit) : ∀ l : List β,
    forIn l PUnit.unit (fun a _ => X a >>= fun _ => (pure (ForInStep.yield PUnit.unit) :
      T (ForInStep PUnit))) = l.forM X
  | [] => rfl
  | a :: l => by
    rw [List.forIn_cons]
    show _ = (X a >>= fun _ => l.forM X)
    rw [bind_assoc]
    congr 1
    funext u
    rw [pure_bind]
    exact forIn_yield_eq_forM X l

theorem obsD_forM_list {β : Type} (l : List β) (X : β → T PUnit) (D : β → List Digest)
    (hX : ∀ a, ObsD π (X a) (D a)) : ObsD π (l.forM X) (l.flatMap D) := by
  induction l with
  | nil => exact obsD_nil (chSpec_pure _)
  | cons a l ih =>
    rw [List.flatMap_cons]
    show ObsD π (X a >>= fun _ => l.forM X) _
    exact obsD_bind (hX a) ih

theorem obsD_forM_array {β : Type} (l : Array β) (X : β → T PUnit) (D : β → List Digest)
    (hX : ∀ a, ObsD π (X a) (D a)) : ObsD π (l.forM X) (l.toList.flatMap D) := by
  rcases l with ⟨l⟩
  have : (Array.forM X ⟨l⟩ : T PUnit) = l.forM X := List.forM_toArray l X
  rw [this]
  exact obsD_forM_list l X D hX

theorem obsD_forIn_yield {β : Type} (l : List β) (X : β → T PUnit) (D : β → List Digest)
    (hX : ∀ a, ObsD π (X a) (D a)) :
    ObsD π (forIn l PUnit.unit (fun a _ => X a >>= fun _ => (pure (ForInStep.yield PUnit.unit) :
      T (ForInStep PUnit)))) (l.flatMap D) := by
  rw [forIn_yield_eq_forM]
  exact obsD_forM_list l X D hX

theorem obsD_observeCommit (cm : Array Digest) : ObsD π (observeCommit cm) cm.toList := by
  have := obsD_forM_array (π := π) cm observeDigest (fun d => [d]) obsD_observeDigest
  simp only [List.flatMap_singleton'] at this
  unfold observeCommit
  convert this using 2

theorem obsD_spec {P : T PUnit} (h : ChSpec π P) : ObsD π P [] := obsD_nil h

theorem obsD_observeBinding (s : ShardSpec) (pf : BatchProof) (r : Digest) :
    ObsD π (observeBinding s pf r) (pf.mainCommit.toList ++ [r]) := by
  have h := obsD_bind (obsD_spec (π := π) (chSpec_observeUsize s.airs.length)) (g := fun _ =>
    (forIn [:s.airs.length] PUnit.unit fun i _ => do
      observeUsize pf.degreeBits[i]!
      observeUsize pf.degreeBits[i]!
      observeUsize (s.airs.getD i default).mainWidth
      observeUsize (numChunks (s.airs.getD i default))
      pure (ForInStep.yield PUnit.unit)) >>= fun _ =>
    observeCommit pf.mainCommit >>= fun _ =>
    (forIn s.publicValues PUnit.unit fun v _ => do
      observeList v
      pure (ForInStep.yield PUnit.unit)) >>= fun _ =>
    (forIn s.airs PUnit.unit fun a _ => do
      observeUsize a.preWidth
      pure (ForInStep.yield PUnit.unit)) >>= fun _ =>
    observeDigest r)
    (obsD_bind (obsD_spec (chSpec_forIn_range _ _ _ fun _ _ =>
      chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_bind (chSpec_observeUsize _) fun _ =>
        chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_bind (chSpec_observeUsize _) fun _ =>
          chSpec_pure _))
      (obsD_bind (obsD_observeCommit _)
        (obsD_bind (obsD_spec (chSpec_forIn_list _ _ _ fun _ _ =>
          chSpec_bind (chSpec_observeList _) fun _ => chSpec_pure _))
          (obsD_bind (obsD_spec (chSpec_forIn_list _ _ _ fun _ _ =>
            chSpec_bind (chSpec_observeUsize _) fun _ => chSpec_pure _))
            (obsD_observeDigest r)))))
  simp only [List.nil_append] at h
  exact h

theorem obsD_preAlpha (sh : Shard) (p : EF3 × EF3) :
    ObsD π (preAlpha sh p) ((sh.proof.mainCommit.toList ++ [sh.preRoot]) ++
      (sh.proof.permutationCommit.getD #[]).toList) := by
  have h := obsD_bind (obsD_observeBinding (π := π) sh.spec sh.proof sh.preRoot)
    (g := fun _ => observeEF p.1 >>= fun _ => observeEF p.2 >>= fun _ =>
      observeCommit (sh.proof.permutationCommit.getD #[]) >>= fun _ =>
        termsLoop sh.proof.lookupTerminals)
    (obsD_bind (obsD_spec (chSpec_observeEF _)) (obsD_bind (obsD_spec (chSpec_observeEF _))
      (obsD_bind (obsD_observeCommit _) (obsD_spec (chSpec_forIn_array _ _ _ fun t _ => by
        cases t with
        | some x => exact chSpec_bind (chSpec_observeEF x) fun _ => chSpec_pure _
        | none => exact chSpec_pure _)))))
  simp only [List.nil_append, List.append_nil] at h
  exact h

theorem obsD_sharedPre (shards : List Shard) :
    ObsD π (sharedPre shards) (shards.flatMap fun sh => sh.proof.mainCommit.toList ++ [sh.preRoot]) := by
  unfold sharedPre
  have h := obsD_bind (obsD_spec (π := π) (chSpec_observeUsize shardTag)) (g := fun _ =>
    observeUsize shards.length >>= fun _ => forIn shards PUnit.unit fun sh _ => do
      observeBinding sh.spec sh.proof sh.preRoot
      pure (ForInStep.yield PUnit.unit))
    (obsD_bind (obsD_spec (chSpec_observeUsize _))
      (obsD_forIn_yield shards (fun sh => observeBinding sh.spec sh.proof sh.preRoot)
        (fun sh => sh.proof.mainCommit.toList ++ [sh.preRoot])
        fun sh => obsD_observeBinding sh.spec sh.proof sh.preRoot))
  simp only [List.nil_append] at h
  exact h

/-- After a challenge's three samples from a `Ready` state, the chain is the round's. -/
theorem chain_of_stream {x : St12} {n : ℕ} {c : Challenger} {L : List St12}
    {bs : List (List Fp)} (h : Stream π x n c L bs) (hn : n < 6) :
    ∃ xs0 bs0, DChain π xs0 x bs0 ∧ L = xs0 ++ [x] := by
  obtain ⟨hc, -, q, hlast, hq⟩ := h
  have hout := hc.2.2.1
  have hq0 : q = 0 := by omega
  subst hq0
  simp only [Function.iterate_zero, id] at hlast
  obtain ⟨-, hs, -⟩ := hc
  rcases hs with ⟨rfl, -, -⟩ | ⟨xs0, z, rfl, hd, -⟩
  · simp at hlast
  · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hlast
    subst hlast
    exact ⟨xs0, bs, hd, rfl⟩

section Trace

variable {t : Hist 6} (ht : ∀ e ∈ t, π (inp e) = out e) (hnc : NoColl t)
include ht hnc

/-- **A root absorbed before a challenge call was created before it.** -/
theorem rootIdx_before {G0 : List Fp} {ss : List (MStep 6)}
    (hin : ∀ y ∈ mcalls π G0 ss, y ∈ t.map inp) (hne : mcalls π G0 ss ≠ []) {x' x : St12}
    (hx' : AbsorbedIn π t (mroot π G0 ss) x') (hle : firstIdx t x' ≤ firstIdx t x) :
    ∃ i, rootIdx (t.take (firstIdx t x)) (mroot π G0 ss) = some i := by
  obtain ⟨top, htop, hri, -⟩ := rootIdx_of_path ht hnc hin hne
  have hlt := topped_before ht hnc (mroot_ff ht hnc hin) hx' top htop
  rcases mroot_ff ht hnc hin with ⟨h0, -⟩ | ⟨top', htop', hr', hall'⟩
  · exact absurd h0 hne
  refine ⟨firstIdx t top', ?_⟩
  have hx := hin top' htop'
  have hf := (hall' top' htop').1
  have hlt' := topped_before ht hnc (mroot_ff ht hnc hin) hx' top' htop'
  unfold rootIdx
  rw [findFF_unique ht hx hf (P := fun e => lo e.2 = mroot π G0 ss) (m := firstIdx t x)
    (by omega) (by simp [hr']) (fun z hz hfz hP => ?_)]
  · rfl
  · simp only at hP
    exact ff_unique' ht hnc hz hx hfz hf (s₁ := false) (s₂ := false) (j := 0) zero_mem_offsets
      (by rw [off_zero, add_zero]; show lo (π z) = lo (π top'); rw [hP, hr'])

end Trace

end Verifier.V4.Ipm
