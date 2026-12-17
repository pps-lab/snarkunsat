import Verifier.V4.Proof.Zk.Ipm.DetDefs
import Verifier.V4.Proof.Zk.Pcs.Det
import Verifier.V4.Proof.Zk.Ipm.DetPcsPre
import Verifier.V4.Proof.Zk.Ipm.DetPcsPow

/-!
# The ZK PCS half, one shard

The non-ZK `shard_pcs` (`Ipm/Determ.lean`) composes `agrees_star`, `pcs_exec_v4`,
`fri_alpha_good`/`fri_beta_good`, `pcs_sound_v4`, `not_far`, `opens_oraclesOf`,
`preHonest_oraclesOf`, `pre_rows`.  The ZK statements below keep those shapes, packed by the
setting `X`:

* `pcs_sound_zk`: `pcs_sound_v4` for `zkPcsVerify` (hiding leaves: `agrees_star_zk`
  over `hidingMerkleVerify`, then `pcs_exec_zk` and the FRI layer's `sound_K3`); `X.P k` is the FRI layer's object
  over the merged claims and the salt-free proof;
* `fri_good_zk`: `fri_alpha_good` ∧ `fri_beta_good` (with `batch_ops_zk`);
* `not_far_zk`: `not_far` (the proof-of-work chain of a far object is a query chain);
* `opens_oraclesOfZk`: `pcs_ideal_zk` / `opens_oraclesOf` — the canonical decodings
  open to the claimed values (base-domain next point; the hidden values are the codeword
  columns, never read);
* `pre_rows_zk`: **`com_F` binds the opening** — the
  extracted preprocessed rows of shard `0` are the opening's LDE rows (`zkCommitProg o`'s
  calls are in the trace, `R.hlogRoot`; no collision, so the extraction at `com_F`'s creation
  follows the opening's tree; `hidingMerkleVerify_zkCommit`, `merkleVerify_extract`);
* `inputBound_oraclesOfZk`: an exact LDE decodes to its interpolant
  (`ldeMatrix_spec`), whose even-indexed values on the domain `2^(lh+1)` are T_input's rows,
  so `InputBound` (no zero-interleaving argument: `Zk/Interleave.lean` is not needed here).
-/

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Verifier.V4.Zk

open Verifier.HashW Verifier.V4.Hash Verifier.V4.Pcs Verifier.V4.Ipm Verifier.Fri Verifier
open Verifier.V4 Verifier.V4.Fri

/-- **The hiding PCS is sound** (far or close), in the shape of `pcs_sound_v4`. -/
theorem pcs_sound_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (hg : (X.P k).Good) :
    4 * ((X.P k).passIdx omegaK3).card ≤ 3 * 2 ^ (X.P k).run.L ∨ Close (X.P k) :=
  ZkPcs.pcs_sound_zkX X hk hg

/-- **FRI's batching and folding challenges are good** (`fri_alpha_good`,
`fri_beta_good`, `batch_ops` copies). -/
theorem fri_good_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k)
    (hR : RootsBeforeZk X k D) : (X.P k).Good :=
  ZE2.fri_good_zkX X hk D hR

/-- **The PCS object is not far** (`not_far` copy, `DetPow`). -/
theorem not_far_zk (X : CtxZk) {k : ℕ} (hk : k < X.n) (D : ShardCallsZk X k)
    (hR : RootsBeforeZk X k D) :
    ¬ 4 * ((X.P k).passIdx omegaK3).card ≤ 3 * 2 ^ (X.P k).run.L :=
  ZE2.not_far_zkX X hk D hR

/-- **The canonical decodings open to the claimed values** (`pcs_ideal_zk`,
`opens_oraclesOf` copy). -/
theorem opens_oraclesOfZk (X : CtxZk) {k : ℕ} (hk : k < X.n) (hclose : Close (X.P k)) :
    ZkOpens (X.sh k) (X.ch k).zeta (X.O k) :=
  ZkPcs.opens_oraclesOfZkX X hk hclose

/-- **`com_F` binds the opening**: shard `0`'s extracted preprocessed rows (round `3`,
matrix `0`) are the opening's LDE rows (Merkle extraction of the hiding leaves). -/
theorem pre_rows_zk (X : CtxZk) (h0 : 0 < X.n) :
    ∀ m < 2 ^ (X.o.logHeight + 2), (X.C 0).input 3 0 m = Pcs.rowF (X.o.lde.getD m #[]) :=
  ZE2.pre_rows_zkX X h0

/-- **T_input's decodings are the opening's skeleton** (`ldeMatrix_spec`, `decCol` of
an exact LDE, even rows). -/
theorem inputBound_oraclesOfZk (X : CtxZk) (h0 : 0 < X.n) (hclose : Close (X.P 0))
    (hrows : ∀ m < 2 ^ (X.o.logHeight + 2), (X.C 0).input 3 0 m = Pcs.rowF (X.o.lde.getD m #[])) :
    InputBound X.o (X.O 0) :=
  ZkPcs.inputBound_oraclesOfZkX X h0 hclose hrows

end Verifier.V4.Zk
