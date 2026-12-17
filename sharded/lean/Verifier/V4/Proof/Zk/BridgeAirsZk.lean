import Verifier.V4.Proof.Zk.BridgeBusZk


set_option autoImplicit false

/-!
# Syntactic facts about the ZK AIRs, decided

* `zk_mask_unread`: no base constraint and no lookup (tuple or multiplicity) of any ZK AIR
  reads a main column at or beyond `mainWidth − maskWidth` — the three terminal-mask columns
  are read only by the masked accumulator (`Var.mask`), so the model built from the cells
  (`segOfZk`, which reads below the non-ZK widths) and every row fact ignore them
  (`Zk/BridgeForms.lean` §4).
* `zk_base_gated`, `zk_logChunks_eq_one`: the ZK analogues of `all_base_gated` and
  `all_logChunks_le_one` (every ZK AIR has degree 2, `log_chunks = 1`).
-/

namespace Verifier.V4.Zk

open Verifier Verifier.V4

/-- A variable that is not one of the AIR's three mask columns (main columns below
`mainWidth − maskWidth`); every other kind of variable is allowed. -/
def nonMaskVar (a : Air) : Var → Bool
  | .main _ c => decide (c + maskWidth < a.mainWidth)
  | _ => true

/-- Every ZK AIR, in batch order, of both kinds of shard. -/
def allZkAirs : List Air := zkShardAirs true ++ zkShardAirs false

theorem allZkAirs_getD (w : Bool) (i : ℕ) (hi : i < (zkShardAirs w).length) :
    ∃ k < 9, (zkShardAirs w).getD i default = allZkAirs.getD k default := by
  cases w
  · refine ⟨i + 5, by simp [zA_flen] at hi; omega, ?_⟩
    simp only [allZkAirs, List.getD_eq_getElem?_getD, List.getElem?_append_right
      (show (zkShardAirs true).length ≤ i + 5 by simp [zA_tlen])]
    simp [zA_tlen]
  · refine ⟨i, by simp [zA_tlen] at hi; omega, ?_⟩
    simp only [allZkAirs, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem all_zk_mask_unread : ∀ k < 9,
    (∀ C ∈ (allZkAirs.getD k default).base,
      C.varsOK (nonMaskVar (allZkAirs.getD k default)) = true) ∧
    (∀ l ∈ (allZkAirs.getD k default).lookups,
      (∀ t ∈ l.tuples, ∀ e ∈ t, e.varsOK (nonMaskVar (allZkAirs.getD k default)) = true) ∧
      ∀ μ ∈ l.mults, μ.varsOK (nonMaskVar (allZkAirs.getD k default)) = true) := by
  intro k hk
  interval_cases k <;> decide

theorem all_zk_base_gated : ∀ k < 9, ∀ C ∈ (allZkAirs.getD k default).base, gatedOK C = true := by
  intro k hk
  interval_cases k <;> decide

theorem all_zk_logChunks : ∀ k < 9, (allZkAirs.getD k default).logChunks = 1 := by
  intro k hk
  interval_cases k <;> decide

/-- **The mask columns are unread** by every base constraint and every lookup of every ZK
AIR of a shard. -/
theorem zk_mask_unread {w : Bool} {i : ℕ} (hi : i < (zkShardAirs w).length) :
    (∀ C ∈ ((zkShardAirs w).getD i default).base,
      C.varsOK (nonMaskVar ((zkShardAirs w).getD i default)) = true) ∧
    (∀ l ∈ ((zkShardAirs w).getD i default).lookups,
      (∀ t ∈ l.tuples, ∀ e ∈ t,
        e.varsOK (nonMaskVar ((zkShardAirs w).getD i default)) = true) ∧
      ∀ μ ∈ l.mults, μ.varsOK (nonMaskVar ((zkShardAirs w).getD i default)) = true) := by
  obtain ⟨k, hk, e⟩ := allZkAirs_getD w i hi
  rw [e]; exact all_zk_mask_unread k hk

theorem zk_base_gated {w : Bool} {i : ℕ} (hi : i < (zkShardAirs w).length) :
    ∀ C ∈ ((zkShardAirs w).getD i default).base, gatedOK C = true := by
  obtain ⟨k, hk, e⟩ := allZkAirs_getD w i hi
  rw [e]; exact all_zk_base_gated k hk

theorem zk_logChunks_eq_one {w : Bool} {i : ℕ} (hi : i < (zkShardAirs w).length) :
    ((zkShardAirs w).getD i default).logChunks = 1 := by
  obtain ⟨k, hk, e⟩ := allZkAirs_getD w i hi
  rw [e]; exact all_zk_logChunks k hk

end Verifier.V4.Zk
