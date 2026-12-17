import Verifier.V4.Proof.Ipm.Samples

/-!
# Observing programs

`Obs π P l`: from any challenger ghost state (`ChInv`) the transcript program `P` extends the
duplex chain by its calls, absorbs exactly `l`, and leaves the challenger `Ready`.  Combinators
for `pure`, `>>=`, `forM`, `forIn` (unit state, yielding body) and the primitive observations.
-/

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Ipm

open Verifier.HashW Verifier.V4.Hash OracleComp Verifier.V4.Challenger Verifier.V4.Pcs

/-- **An observing program**: from any ghost state it extends the duplex chain by its calls,
absorbs exactly `l` (in order), and leaves the challenger `Ready` (if it absorbed anything, or if
it was `Ready`). -/
def Obs (π : Equiv.Perm St12) {α : Type} (P : T α) (l : List Fp) : Prop :=
  ∀ c xs bs, ChInv π c xs bs → ∃ xs' bs',
    ChInv π ((P.run c).eval (liftPerm12 π)).2 (xs ++ xs') (bs ++ bs') ∧
    ((P.run c).log (liftPerm12 π)).map (·.1.toSt) = xs' ∧
    absorbedTotal ((P.run c).eval (liftPerm12 π)).2 (bs ++ bs') = absorbedTotal c bs ++ l ∧
    (Ready c bs → Ready ((P.run c).eval (liftPerm12 π)).2 (bs ++ bs')) ∧
    (l ≠ [] → Ready ((P.run c).eval (liftPerm12 π)).2 (bs ++ bs'))

variable {π : Equiv.Perm St12}

theorem obs_pure {α : Type} (a : α) : Obs π (Pure.pure a : T α) [] := by
  intro c xs bs h
  have he : ((Pure.pure a : T α).run c).eval (liftPerm12 π) = (a, c) := rfl
  refine ⟨[], [], by rw [he]; simpa using h, rfl, by rw [he]; simp,
    by rw [he, List.append_nil]; exact id, fun h => absurd rfl h⟩

theorem obs_bind {α β : Type} {P : T α} {g : α → T β} {l1 l2 : List Fp}
    (hP : Obs π P l1) (hg : ∀ a, Obs π (g a) l2) : Obs π (P >>= g) (l1 ++ l2) := by
  intro c xs bs h
  obtain ⟨xs1, bs1, h1, hl1, ha1, hr1, hn1⟩ := hP c xs bs h
  obtain ⟨xs2, bs2, h2, hl2, ha2, hr2, hn2⟩ := hg _ _ _ _ h1
  refine ⟨xs1 ++ xs2, bs1 ++ bs2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [StateT.run_bind, Prog.eval_bind]
    simpa only [List.append_assoc] using h2
  · rw [StateT.run_bind, Prog.log_bind, List.map_append, hl1, hl2]
  · rw [StateT.run_bind, Prog.eval_bind]
    simpa only [List.append_assoc, ha1] using ha2
  · intro hr
    rw [StateT.run_bind, Prog.eval_bind, ← List.append_assoc]
    exact hr2 (hr1 hr)
  · intro hne
    rw [StateT.run_bind, Prog.eval_bind, ← List.append_assoc]
    by_cases h2e : l2 = []
    · subst h2e
      exact hr2 (hn1 (by simpa using hne))
    · exact hn2 h2e

theorem obs_observe (x : FE) : Obs π (observe x) [x.toF] := by
  intro c xs bs h
  obtain ⟨xs', bs', h1, h2, h3, h4⟩ := observe_spec π h x
  have hev : ((observe x).run c).eval (liftPerm12 π) =
      if (c.input.push x).size = 6 then
        ((), (duplexing ⟨c.state, c.input.push x, #[]⟩).eval (liftPerm12 π))
      else ((), ⟨c.state, c.input.push x, #[]⟩) := by
    rw [observe_run]
    dsimp only
    split_ifs
    · rw [Prog.eval_bind]; rfl
    · rfl
  obtain ⟨s, hs⟩ := duplexing_eval (liftPerm12 π) (⟨c.state, c.input.push x, #[]⟩ : Challenger)
  have hr : Ready (((observe x).run c).eval (liftPerm12 π)).2 (bs ++ bs') := by
    by_cases h6 : (c.input.push x).size = 6
    · have hc' : (((observe x).run c).eval (liftPerm12 π)).2 =
          ⟨s, #[], #[s.x0, s.x1, s.x2, s.x3, s.x4, s.x5]⟩ := by rw [hev, ite_eq_left h6, hs]
      rcases h4 with ⟨rfl, hp⟩ | ⟨rfl, -, -⟩
      · exfalso
        have := congrArg List.length hp
        rw [hc', length_pend, List.length_append, List.length_singleton] at this
        simp at this
      · right
        rw [hc']
        exact ⟨rfl, rfl, bs, _, rfl, by simp⟩
    · have hc' : (((observe x).run c).eval (liftPerm12 π)).2 = ⟨c.state, c.input.push x, #[]⟩ := by
        rw [hev, ite_eq_right h6]
      left
      rw [hc']
      exact ⟨rfl, by simp⟩
  exact ⟨xs', bs', h1, h2, h3, fun _ => hr, fun _ => hr⟩

theorem obs_forM_list {β : Type} (l : List β) (f : β → T PUnit) (enc : β → List Fp)
    (hf : ∀ a, Obs π (f a) (enc a)) : Obs π (l.forM f) (l.flatMap enc) := by
  induction l with
  | nil => exact obs_pure _
  | cons a l ih =>
    show Obs π (f a >>= fun _ => l.forM f) (enc a ++ l.flatMap enc)
    exact obs_bind (hf a) fun _ => ih

theorem obs_forM_array {β : Type} (l : Array β) (f : β → T PUnit) (enc : β → List Fp)
    (hf : ∀ a, Obs π (f a) (enc a)) : Obs π (l.forM f) (l.toList.flatMap enc) := by
  rcases l with ⟨l⟩
  have : (Array.forM f ⟨l⟩ : T PUnit) = l.forM f := List.forM_toArray l f
  rw [this]
  exact obs_forM_list l f enc hf

theorem obs_forIn_list {β : Type} (l : List β) (body : β → PUnit → T (ForInStep PUnit))
    (enc : β → List Fp) (hb : ∀ a u, Obs π (body a u) (enc a))
    (hy : ∀ a u c, (((body a u).run c).eval (liftPerm12 π)).1 = ForInStep.yield PUnit.unit) :
    Obs π (forIn l PUnit.unit body) (l.flatMap enc) := by
  induction l with
  | nil => exact obs_pure _
  | cons a l ih =>
    intro c xs bs h
    obtain ⟨xs1, bs1, h1, hl1, ha1, hr1, hn1⟩ := hb a PUnit.unit c xs bs h
    obtain ⟨xs2, bs2, h2, hl2, ha2, hr2, hn2⟩ := ih _ _ _ h1
    have hev : ((body a PUnit.unit).run c).eval (liftPerm12 π) = (ForInStep.yield PUnit.unit,
        (((body a PUnit.unit).run c).eval (liftPerm12 π)).2) := Prod.ext (hy a PUnit.unit c) rfl
    have e1 : ((forIn (a :: l) PUnit.unit body).run c).eval (liftPerm12 π) =
        ((forIn l PUnit.unit body).run (((body a PUnit.unit).run c).eval (liftPerm12 π)).2).eval
          (liftPerm12 π) := by
      rw [List.forIn_cons, StateT.run_bind, Prog.eval_bind, hev]
    have e2 : ((forIn (a :: l) PUnit.unit body).run c).log (liftPerm12 π) =
        ((body a PUnit.unit).run c).log (liftPerm12 π) ++
        ((forIn l PUnit.unit body).run (((body a PUnit.unit).run c).eval (liftPerm12 π)).2).log
          (liftPerm12 π) := by
      rw [List.forIn_cons, StateT.run_bind, Prog.log_bind, hev]
    refine ⟨xs1 ++ xs2, bs1 ++ bs2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; simpa only [List.append_assoc] using h2
    · rw [e2, List.map_append, hl1, hl2]
    · rw [e1]; simpa only [List.flatMap_cons, List.append_assoc, ha1] using ha2
    · intro hr; rw [e1]; simpa only [List.append_assoc] using hr2 (hr1 hr)
    · intro hne
      rw [e1]
      by_cases h2e : l.flatMap enc = []
      · simpa only [List.append_assoc] using hr2 (hn1 (by simpa [h2e] using hne))
      · simpa only [List.append_assoc] using hn2 h2e

theorem flatMap_single_toF : ∀ l : List FE, l.flatMap (fun x => [x.toF]) = l.map FE.toF
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.map_cons, flatMap_single_toF l]; rfl

theorem obs_observeList (l : List FE) : Obs π (observeList l) (l.map FE.toF) := by
  have e : l.flatMap (fun x => [x.toF]) = l.map FE.toF := flatMap_single_toF l
  have := obs_forM_list (π := π) l observe (fun x => [x.toF]) obs_observe
  rw [e] at this
  exact this

theorem obs_observeEF (x : EF3) : Obs π (observeEF x) (x.toList.map FE.toF) :=
  obs_observeList _

theorem obs_observeEFs (xs : Array EF3) :
    Obs π (observeEFs xs) (xs.toList.flatMap fun x => x.toList.map FE.toF) :=
  obs_forM_array _ _ _ fun x => obs_observeEF x

theorem obs_observeDigest (d : Digest) : Obs π (observeDigest d) (d.toList.map FE.toF) :=
  obs_observeList _

theorem obs_observeCommit (cm : Array Digest) :
    Obs π (observeCommit cm) (cm.toList.flatMap fun d => d.toList.map FE.toF) :=
  obs_forM_array _ _ _ fun d => obs_observeDigest d

/-- `observeUsize v` absorbs `[v, 0, 0]`. -/
def encUsize (v : ℕ) : List Fp := [(v : Fp), 0, 0]

theorem obs_observeUsize (v : ℕ) : Obs π (observeUsize v) (encUsize v) := by
  have h := obs_observeEF (π := π) (EF3.ofBase (FE.ofNat v))
  have e : (EF3.ofBase (FE.ofNat v)).toList.map FE.toF = encUsize v := by
    simp [EF3.toList, EF3.ofBase, encUsize, FE.toF_ofNat, FE.toF_zero]
  rw [e] at h
  exact h

theorem fst_bind_yield {α : Type} (X : T α) (g : α → T (ForInStep PUnit)) (c : Challenger)
    (h : ∀ a c, (((g a).run c).eval (liftPerm12 π)).1 = ForInStep.yield PUnit.unit) :
    (((X >>= g).run c).eval (liftPerm12 π)).1 = ForInStep.yield PUnit.unit := by
  rw [T.eval_bind]; exact h _ _

theorem fst_pure_yield (c : Challenger) :
    (((Pure.pure (ForInStep.yield PUnit.unit) : T (ForInStep PUnit)).run c).eval
      (liftPerm12 π)).1 = ForInStep.yield PUnit.unit := rfl


theorem obs_yield {X : T PUnit} {l : List Fp} (h : Obs π X l) :
    Obs π (X >>= fun _ => (Pure.pure (ForInStep.yield PUnit.unit) : T (ForInStep PUnit))) l := by
  have := obs_bind (g := fun _ => (Pure.pure (ForInStep.yield PUnit.unit) : T (ForInStep PUnit)))
    h fun _ => obs_pure _
  simpa using this

theorem obs_forIn_range (k : ℕ) (body : ℕ → PUnit → T (ForInStep PUnit)) (enc : ℕ → List Fp)
    (hb : ∀ a u, Obs π (body a u) (enc a))
    (hy : ∀ a u c, (((body a u).run c).eval (liftPerm12 π)).1 = ForInStep.yield PUnit.unit) :
    Obs π (forIn [:k] PUnit.unit body) ((List.range k).flatMap enc) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := obs_forIn_list (List.range' 0 k 1) body enc hb hy
  simpa [List.range_eq_range'] using this

/-- What a shard's binding absorbs. -/
def encBinding (s : ShardSpec) (pf : BatchProof) (preRoot : Digest) : List Fp :=
  encUsize s.airs.length ++
    ((List.range s.airs.length).flatMap fun i =>
      encUsize pf.degreeBits[i]! ++ (encUsize pf.degreeBits[i]! ++
        (encUsize (s.airs.getD i default).mainWidth ++
          encUsize (numChunks (s.airs.getD i default))))) ++
    (pf.mainCommit.toList.flatMap fun d => d.toList.map FE.toF) ++
    (s.publicValues.flatMap fun v => v.map FE.toF) ++
    (s.airs.flatMap fun a => encUsize a.preWidth) ++
    preRoot.toList.map FE.toF

theorem obs_observeBinding (s : ShardSpec) (pf : BatchProof) (preRoot : Digest) :
    Obs π (observeBinding s pf preRoot) (encBinding s pf preRoot) := by
  have h := obs_bind (obs_observeUsize (π := π) s.airs.length) fun _ =>
    obs_bind (obs_forIn_range s.airs.length _ _ (fun i _ =>
      obs_bind (obs_observeUsize pf.degreeBits[i]!) fun _ =>
        obs_bind (obs_observeUsize pf.degreeBits[i]!) fun _ =>
          obs_bind (obs_observeUsize (s.airs.getD i default).mainWidth) fun _ =>
            obs_yield (obs_observeUsize (numChunks (s.airs.getD i default))))
      (fun i u c => fst_bind_yield _ _ c fun _ c => fst_bind_yield _ _ c fun _ c =>
        fst_bind_yield _ _ c fun _ c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c))
    fun _ => obs_bind (obs_observeCommit pf.mainCommit) fun _ =>
      obs_bind (obs_forIn_list s.publicValues _ _ (fun v _ => obs_yield (obs_observeList v))
        (fun v u c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)) fun _ =>
      obs_bind (obs_forIn_list s.airs _ _ (fun a _ => obs_yield (obs_observeUsize a.preWidth))
        (fun a u c => fst_bind_yield _ _ c fun _ c => fst_pure_yield c)) fun _ => obs_observeDigest preRoot
  unfold observeBinding encBinding
  simpa only [List.append_assoc] using h

end Verifier.V4.Ipm
