import Verifier.Exec.Air
import Verifier.Exec.Fri

/-!
# The verifier

`starkunsat --verify <formula.cnf> <certificate>` for the default (non-ZK) configuration:
`lrup_backend_p3::verify` → `verify_parts` → `p3-batch-stark verify_batch`, transcribed
step for step.  The pipeline is split into named stages so that the soundness proof can
take the result of each check as a hypothesis:

1. `parseDimacs` — the public formula (`lrup-core parse.rs::parse_dimacs`);
2. `decodeCertificate` — the certificate (`Cert.lean`);
3. `shapeOK` — every structural check of `verify_parts` / `verify_batch`; `commitsOK` — every
   commitment is a single Merkle root (stricter than Rust, which accepts any cap length);
4. `challenges` — the transcript replay up to `ζ`;
5. `pcsVerify` — FRI on the claimed openings (`Fri.lean`);
6. `oodOK` — per instance, the folded constraints at `ζ` equal `Z_H(ζ)·quotient(ζ)`;
7. `terminalSumOK` — the LogUp terminals sum to zero.

`verify` is the conjunction: `prepare` (1–4), then `pcsOK` (5) and `checks` (6–7, with 1 and
`shapeOK` re-checked).  `shapeOK` includes the soundness budget: a shape whose error bound
(`errorNumerator`) is not below `2^-96` is rejected.

The stages that call the permutation (the preprocessed commitment, the transcript and FRI)
are programs (`Prog`, `Exec/Poseidon2.lean`): `verifyProg` is the whole verifier as one, and
`verify perm` runs it against any permutation `perm : S8 → m S8` in any monad: the concrete
verifier is `verify (m := Id) Poseidon2.permute`, and `verify oraclePerm` (`Spec/Ideal.lean`)
is the verifier in the ideal permutation model.
`prepare`, `Run.challengerAtZeta` and `Run.pcsOK` are the `Id`, Poseidon2 instances of
`prepareWith`, … .
-/

namespace Verifier

open Challenger

/-! ## The public formula -/

/-- A DIMACS formula: the variable count of the header and the clauses, literals as
nonzero integers. -/
structure Cnf where
  numVars : Nat
  clauses : Array (Array Int)
  deriving Inhabited

/-- Literals must be `i32` with a representable negation, as in the Rust parser. -/
def litOK (l : Int) : Bool := l != 0 && l.natAbs < 2 ^ 31

/-- Whitespace-separated tokens (`split_whitespace`). -/
def words (s : String) : List String :=
  ((s.map fun c => if c == '\t' || c == '\r' then ' ' else c).splitOn " ").filter (· ≠ "")

def parseIntTok (s : String) : Option Int :=
  if s.startsWith "-" then (s.drop 1).toNat?.map fun n => -(n : Int)
  else s.toNat?.map fun n => (n : Int)

/-- `parse_dimacs`: skip leading `c` lines, read `p cnf V C`, then one clause per remaining
non-empty, non-comment line, literals up to the first `0`.  Every clause must be non-empty
and there must be exactly `C` of them. -/
def parseDimacs (text : String) : Option Cnf := do
  let lines := (text.splitOn "\n").map (fun l => l.trimAscii.toString)
  let lines := lines.dropWhile fun l => l.startsWith "c" || l.isEmpty
  let header :: body := lines | none
  let "p" :: "cnf" :: v :: c :: _ := words header | none
  let numVars ← v.toNat?
  let numClauses ← c.toNat?
  let mut clauses : Array (Array Int) := #[]
  for l in body do
    if l.isEmpty || l.startsWith "c" then continue
    let ts := words l
    let mut lits : Array Int := #[]
    for t in ts do
      let x ← parseIntTok t
      if x == 0 then break
      if !litOK x then failure
      lits := lits.push x
    if lits.isEmpty then failure
    clauses := clauses.push lits
  if clauses.size != numClauses || clauses.isEmpty then failure
  pure ⟨numVars, clauses⟩

/-- The well-formedness the rest of the verifier relies on, re-checked explicitly after
parsing: at least one clause, no empty clause, every literal a nonzero `i32`. -/
def cnfOK (cnf : Cnf) : Bool :=
  cnf.clauses.size > 0 && cnf.clauses.all fun c => c.size > 0 && c.all litOK

/-- The field encoding of a literal: `v ↦ v`, `¬v ↦ −v` (`matrix.rs`, `input.rs`). -/
def litGL (l : Int) : FE := if l > 0 then FE.ofNat l.natAbs else -(FE.ofNat l.natAbs)

/-! ## Public parameters -/

/-- `MAX_ID = 2^29` (`lib.rs`). -/
def maxId : Nat := 2 ^ 29

/-- What the verifier derives from the formula and the certificate's `id_end`. -/
structure Publics where
  cnf : Cnf
  /-- The first input clause id; the CNF numbers its clauses `1, 2, …`. -/
  inputIdStart : Nat
  /-- The first derived id, `inputIdStart + #clauses`. -/
  idStart : Nat
  idEnd : Nat
  deriving Inhabited

def Publics.ofCnf (cnf : Cnf) (idEnd : Nat) : Publics :=
  ⟨cnf, 1, 1 + cnf.clauses.size, idEnd⟩

/-- Public values per instance (`build_pvs`). -/
def Publics.values (pub : Publics) : List (List FE) :=
  let s := FE.ofNat pub.idStart
  let e := FE.ofNat pub.idEnd
  [[], [s, e, FE.one], [s, e], [s, e], []]

def totalLits (cnf : Cnf) : Nat := cnf.clauses.foldl (fun acc c => acc + c.size) 0

/-- The input AIR's height: the literal count rounded up to a power of two. -/
def nextPow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (log2 (n - 1) + 1)

/-- `InputAir::preprocessed_trace`: one row `(id, pos, lit, len, is_last, 1)` per literal,
then zero rows. -/
def inputPreprocessed (pub : Publics) : Array (Array FE) := Id.run do
  let mut rows : Array (Array FE) := #[]
  for i in [0:pub.cnf.clauses.size] do
    let c := pub.cnf.clauses[i]!
    for j in [0:c.size] do
      rows := rows.push #[FE.ofNat (pub.inputIdStart + i), FE.ofNat (j + 1), litGL c[j]!,
        FE.ofNat c.size, if j + 1 == c.size then FE.one else FE.zero, FE.one]
  let h := nextPow2 (totalLits pub.cnf)
  for _ in [rows.size:h] do
    rows := rows.push #[FE.zero, FE.zero, FE.zero, FE.zero, FE.zero, FE.zero]
  return rows

/-- `RangeAir::preprocessed_trace`: the column `0, 1, …, 2^16 − 1`. -/
def rngPreprocessed : Array (Array FE) := (Array.range (2 ^ 16)).map fun i => #[FE.ofNat i]

/-- The preprocessed commitment: input (log height `db₀`) and range (log height 16). -/
def preprocessedRoot (pub : Publics) (db0 : Nat) : Prog Digest :=
  merkleRoot [ldeMatrix (inputPreprocessed pub) 6 db0, ldeMatrix rngPreprocessed 1 16]

/-! ## Shape -/

def numChunks (a : Air) : Nat := 2 ^ a.logChunks

def permWidth (a : Air) : Nat := 2 * (a.lookups.length + 1)

def optLen (o : Option (Array EF)) : Nat := o.map (·.size) |>.getD 0

/-! ## The soundness budget -/

/-- The security level `shapeOK` enforces: it accepts only shapes for which the soundness
error, in the ideal-PCS model, is below `2^-securityBits`.  (The v4 verifier's own budget is
in `Verifier/V4/Exec/Verify.lean`.) -/
def securityBits : Nat := 96

/-- Lookup occurrences contributed by one row: one per tuple of every packed lookup. -/
def Air.occsPerRow (a : Air) : Nat := (a.lookups.map fun l => (l.tuples.zip l.mults).length).sum

/-- The soundness-error numerator for log-heights `db`.  For any prover the fraction of
challenge tuples `(α_L, β_L, α, ζ)` on which a false claim is accepted is at most
`errorNumerator db / p²`; the three terms of each table are LogUp (`6` per lookup
occurrence), the out-of-domain point (`4` per row: the identity has degree `≤ 4·2^db`) and
the α-batching of its constraints. -/
def errorNumerator (db : Nat → Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    let a := airs.getD i default
    acc + (6 * a.occsPerRow + 4) * 2 ^ db i + a.constraints.length) 0

/-! ## The per-round soundness budget (ideal permutation model)

In the ideal permutation model a prover can retry any challenge round once per permutation
query, so what must be small is the error of each round separately: the verifier accepts
only shapes for which every round's error is at most `2^-roundBudgetBits`, i.e. its
numerator `e` (over `|K| = p²`) satisfies `e · 2^roundBudgetBits < p²`.  With at most `T`
permutation queries in all, the bound is then `T · 2^-securityBits`.
The numerators bound, with slack: -/

/-- Each challenge round's error is at most `2^-roundBudgetBits`. -/
def roundBudgetBits : Nat := securityBits + 1

/-- Sum over the five tables. -/
def sumTables (g : Air → Nat → Nat) (db : Nat → Nat) : Nat :=
  (List.range 5).foldl (fun acc i => acc + g (airs.getD i default) (db i)) 0

/-- The largest log-height. -/
def maxDb (db : Nat → Nat) : Nat := (List.range 5).foldl (fun m i => max m (db i)) 0

/-- Base-field values a table contributes to FRI's batched opening: main, preprocessed and
permutation columns at `ζ` and `ω·ζ`, and the two coordinates of each quotient chunk at `ζ`. -/
def Air.friTerms (a : Air) : Nat := 2 * (a.mainWidth + a.preWidth + permWidth a + numChunks a)

/-- Error numerators of the IOP rounds: LogUp `(α_L, β_L)`, constraint batching `α`, and the
out-of-domain point `ζ`. -/
def iopRoundNumerators (db : Nat → Nat) : List Nat :=
  [16 * sumTables (fun a d => a.occsPerRow * 2 ^ d) db,
   2 * sumTables (fun a _ => a.constraints.length + 1) db,
   16 * sumTables (fun _ d => 2 ^ d) db]

/-- Error numerators of the FRI rounds, unique-decoding regime: the batching challenge (`α`
of `pcsVerify`), and each folding challenge `β` (arity at most `2^maxLogArity`, chosen by the
prover).  The query phase (`(3/4)^numQueries · 2^-queryPowBits`) needs no check. -/
def friRoundNumerators (db : Nat → Nat) : List Nat :=
  [sumTables (fun a d => a.friTerms * 2 ^ (d + 2)) db,
   64 * 2 ^ (maxDb db + 2)]

/-- Every round's error is at most `2^-roundBudgetBits`. -/
def roundBudgetOK (db : Nat → Nat) : Bool :=
  (iopRoundNumerators db ++ friRoundNumerators db).all fun e => e * 2 ^ roundBudgetBits < P * P

/-- Every structural check of `verify_parts` and `verify_batch`. -/
def shapeOK (pub : Publics) (pf : BatchProof) : Bool :=
  pub.idEnd < maxId && pub.idEnd ≥ pub.idStart &&
  pf.instances.size == 5 && pf.degreeBits.size == 5 && pf.lookupTerminals.size == 5 &&
  pf.randomCommit.isNone && pf.permutationCommit.isSome &&
  pf.degreeBits.all (· ≤ 32) &&
  -- the preprocessed traces must have the claimed heights
  pf.degreeBits[0]! == log2 (nextPow2 (totalLits pub.cnf)) &&
  pf.degreeBits[4]! == 16 &&
  -- `check_multiplicity_height_bound`
  (List.range 5).foldl (fun acc i => acc + (airs.getD i default).countWeight *
    2 ^ pf.degreeBits[i]!) 0 < P &&
  -- the soundness budget: error `< 2^-securityBits`
  errorNumerator (fun i => pf.degreeBits[i]!) * 2 ^ securityBits < P * P &&
  -- the per-round budget of the ideal permutation model
  roundBudgetOK (fun i => pf.degreeBits[i]!) &&
  (List.range 5).all fun i =>
    let a := airs.getD i default
    let o := pf.instances[i]!
    o.base.random.isNone &&
    o.base.traceLocal.size == a.mainWidth &&
    optLen o.base.traceNext == a.mainWidth && o.base.traceNext.isSome &&
    o.base.quotientChunks.size == numChunks a &&
    o.base.quotientChunks.all (·.size == 2) &&
    (if a.preWidth == 0 then optLen o.base.preprocessedLocal == 0 &&
        optLen o.base.preprocessedNext == 0
     else optLen o.base.preprocessedLocal == a.preWidth &&
        optLen o.base.preprocessedNext == a.preWidth &&
        o.base.preprocessedLocal.isSome && o.base.preprocessedNext.isSome) &&
    (pf.lookupTerminals[i]!).isSome &&
    o.permutationLocal.size == permWidth a && o.permutationNext.size == permWidth a

/-- Every commitment holds exactly one root (Merkle cap height 0), so the transcript absorbs
exactly one digest per commitment and the absorbed length determines each message.  (`merkleVerify`
reads only `commit[0]?`, and `observeCommit` absorbs every digest with no length prefix: without
this check a prover could append digests to a commitment, and the transcript would no longer
determine where each prover message ends.)  `randomCommit` (ZK only) is never absorbed or read
on this path; `shapeOK` already requires it to be `none`. -/
def commitsOK (pf : BatchProof) : Bool :=
  pf.mainCommit.size == 1 && pf.quotientCommit.size == 1 &&
  (pf.permutationCommit.getD #[]).size == 1 &&
  pf.openingProof.commitPhaseCommits.all (·.size == 1)

/-! ## The transcript -/

/-- The challenges the verifier draws before the PCS check. -/
structure Challenges where
  alphaL : EF
  betaL : EF
  alpha : EF
  zeta : EF
  deriving Inhabited

/-- Replay of `verify_batch` up to `ζ` (`transcript.rs`). -/
def transcript (pub : Publics) (pf : BatchProof) (preRoot : Digest) : T Challenges := do
  observeUsize 5
  for i in [0:5] do
    let a := airs.getD i default
    let db := pf.degreeBits[i]!
    observeUsize db
    observeUsize db
    observeUsize a.mainWidth
    observeUsize (numChunks a)
  observeCommit pf.mainCommit
  for v in pub.values do
    observeList v
  for a in airs do
    observeUsize a.preWidth
  observeDigest preRoot
  let alphaL ← sampleEF
  let betaL ← sampleEF
  observeCommit (pf.permutationCommit.getD #[])
  for t in pf.lookupTerminals do
    match t with
    | some x => observeEF x
    | none => pure ()
  let alpha ← sampleEF
  observeCommit pf.quotientCommit
  let zeta ← sampleEF
  pure ⟨alphaL, betaL, alpha, zeta⟩

/-! ## Opening claims -/

/-- `x ↦ x · ω_{db}`, the next row. -/
def nextPoint (db : Nat) (z : EF) : EF := EF.smul (twoAdicGen db) z

/-- The claims handed to the PCS, in the prover's round order: main, quotient chunks,
preprocessed, permutation. -/
def openingClaims (pf : BatchProof) (preRoot : Digest) (zeta : EF) : List RoundClaim :=
  let db (i : Nat) := pf.degreeBits[i]!
  let inst (i : Nat) := pf.instances[i]!
  let main := (List.range 5).map fun i =>
    ⟨db i, [(zeta, (inst i).base.traceLocal),
            (nextPoint (db i) zeta, (inst i).base.traceNext.getD #[])]⟩
  let quot := (List.range 5).flatMap fun i =>
    (inst i).base.quotientChunks.toList.map fun ch => (⟨db i, [(zeta, ch)]⟩ : MatClaim)
  let pre := [0, 4].map fun i =>
    ⟨db i, [(zeta, (inst i).base.preprocessedLocal.getD #[]),
            (nextPoint (db i) zeta, (inst i).base.preprocessedNext.getD #[])]⟩
  let perm := (List.range 5).map fun i =>
    ⟨db i, [(zeta, (inst i).permutationLocal), (nextPoint (db i) zeta, (inst i).permutationNext)]⟩
  [⟨pf.mainCommit, main⟩, ⟨pf.quotientCommit, quot⟩, ⟨#[preRoot], pre⟩,
   ⟨pf.permutationCommit.getD #[], perm⟩]

/-! ## The constraint check at `ζ` -/

instance : IntCast EF := ⟨fun c => match c with
  | .ofNat n => EF.ofBase (FE.ofNat n)
  | .negSucc n => -(EF.ofBase (FE.ofNat (n + 1)))⟩

/-- The basis element `x` of the extension. -/
def EF.gen : EF := ⟨FE.zero, FE.one⟩

/-- `from_ext_basis_coefficients`: `c₀ + c₁·x`. -/
def EF.ofCoeffs (a b : EF) : EF := a + b * EF.gen

/-- Base-flattened permutation openings back to extension columns. -/
def recompose (flat : Array EF) : Array EF :=
  (Array.range (flat.size / 2)).map fun k => EF.ofCoeffs (flat.getD (2 * k) EF.zero)
    (flat.getD (2 * k + 1) EF.zero)

/-- `Z_D(x) = (x / shift)^{|D|} − 1` for the coset `shift·⟨ω_logSize⟩`. -/
def vanishingAt (shift : FE) (logSize : Nat) (x : EF) : EF :=
  EF.powTwo logSize (EF.smul shift.inv x) - EF.one

/-- `recompose_quotient_from_chunks`: the chunk domains are the cosets
`7·ω_{db+lc}^c · ⟨ω_db⟩`, and `quotient(ζ) = Σ_c zp_c(ζ) · q_c(ζ)` with
`zp_c(ζ) = Π_{j≠c} Z_{D_j}(ζ) / Z_{D_j}(first point of D_c)`. -/
def quotientAt (db lc : Nat) (chunks : Array (Array EF)) (zeta : EF) : EF :=
  let n := 2 ^ lc
  let shift (c : Nat) : FE := GEN * (twoAdicGen (db + lc)).pow c.toUInt64
  EF.sum ((List.range n).map fun c =>
    let zp := ((List.range n).filter (· ≠ c)).foldl (fun acc j =>
      acc * vanishingAt (shift j) db zeta * (vanishingAt (shift j) db (EF.ofBase (shift c))).inv)
      EF.one
    let ch := chunks.getD c #[]
    zp * EF.ofCoeffs (ch.getD 0 EF.zero) (ch.getD 1 EF.zero))

/-- The variable assignment at `ζ` for instance `i`. -/
def assignmentAt (pub : Publics) (pf : BatchProof) (ch : Challenges) (i : Nat) : Var → EF :=
  let o := pf.instances[i]!
  let db := pf.degreeBits[i]!
  let z := ch.zeta
  let zh := EF.powTwo db z - EF.one
  let gInv := EF.ofBase (twoAdicGen db).inv
  let pl := recompose o.permutationLocal
  let pn := recompose o.permutationNext
  let pvs := pub.values.getD i []
  let gamma := EF.powTwo 2 ch.betaL  -- β^4 = β^{maxMessageWidth}
  fun
  | .main false c => o.base.traceLocal.getD c EF.zero
  | .main true c => (o.base.traceNext.getD #[]).getD c EF.zero
  | .pre false c => (o.base.preprocessedLocal.getD #[]).getD c EF.zero
  | .pre true c => (o.base.preprocessedNext.getD #[]).getD c EF.zero
  | .perm false c => pl.getD c EF.zero
  | .perm true c => pn.getD c EF.zero
  | .pub k => EF.ofBase (pvs.getD k FE.zero)
  | .isFirst => zh / (z - EF.one)
  | .isLast => zh / (z - gInv)
  | .isTrans => z - gInv
  | .beta => ch.betaL
  | .busPrefix b => ch.alphaL + EF.ofBase (FE.ofNat (b + 1)) * gamma
  | .terminal => (pf.lookupTerminals[i]!).getD EF.zero
  | .mask => EF.zero
  | .gamma => EF.zero

/-- Horner fold of the constraints with `α`: `Σ_k α^{K−1−k} C_k`. -/
def foldConstraints (alpha : EF) (vals : List EF) : EF :=
  vals.foldl (fun acc v => acc * alpha + v) EF.zero

/-- `verify_constraints_with_lookups` for instance `i`. -/
def oodOK (pub : Publics) (pf : BatchProof) (ch : Challenges) (i : Nat) : Bool :=
  let a := airs.getD i default
  let db := pf.degreeBits[i]!
  let zh := EF.powTwo db ch.zeta - EF.one
  !zh.isZero &&
  let ρ := assignmentAt pub pf ch i
  let acc := foldConstraints ch.alpha (a.constraints.map (Expr.eval ρ))
  acc * zh.inv == quotientAt db a.logChunks (pf.instances[i]!).base.quotientChunks ch.zeta

def terminalSumOK (pf : BatchProof) : Bool :=
  (EF.sum (pf.lookupTerminals.toList.map fun t => t.getD EF.zero)).isZero

/-! ## The verifier -/

/-- Everything an accepting run determines. -/
structure Run where
  pub : Publics
  cert : Certificate
  preRoot : Digest
  ch : Challenges
  deriving Inhabited

/-- Decode, check shapes and commitment lengths, recompute the preprocessed commitment, replay
the transcript. -/
def prepareProg (cnfText : String) (certBytes : ByteArray) : Prog (Option Run) := do
  let some cnf := parseDimacs cnfText | pure none
  if !cnfOK cnf then return none
  let some cert := decodeCertificate certBytes | pure none
  let pub := Publics.ofCnf cnf cert.idEnd
  if !shapeOK pub cert.proof then return none
  if !commitsOK cert.proof then return none
  let preRoot ← preprocessedRoot pub cert.proof.degreeBits[0]!
  let ch ← (transcript pub cert.proof preRoot).run' Challenger.init
  pure (some ⟨pub, cert, preRoot, ch⟩)

/-- The challenger state after `ζ`, from which the PCS check continues. -/
def Run.challengerAtZetaProg (r : Run) : Prog Challenger := do
  let (_, c) ← (transcript r.pub r.cert.proof r.preRoot).run Challenger.init
  pure c

/-- The PCS (FRI) check, continuing the transcript after `ζ`. -/
def Run.pcsOKProg (r : Run) : Prog Bool := do
  let c ← r.challengerAtZetaProg
  (pcsVerify (openingClaims r.cert.proof r.preRoot r.ch.zeta) r.cert.proof.openingProof).run' c

def Run.oodOK (r : Run) : Bool := (List.range 5).all (Verifier.oodOK r.pub r.cert.proof r.ch)

/-- Everything the verifier checks of a run except the PCS (FRI) check: the formula is
well formed, the certificate has the right shape and fits the soundness budget, the
constraints hold at `ζ`, and the LogUp buses balance. -/
def Run.checks (r : Run) : Bool :=
  cnfOK r.pub.cnf && shapeOK r.pub r.cert.proof && r.oodOK && terminalSumOK r.cert.proof

/-- The verifier as a program: `prepare`, then the PCS check and `checks`. -/
def verifyProg (cnfText : String) (certBytes : ByteArray) : Prog Bool := do
  match ← prepareProg cnfText certBytes with
  | some r => do
    let ok ← r.pcsOKProg
    pure (ok && r.checks)
  | none => pure false

/-! ## The verifier against a given permutation

`…With perm` runs the program above in a monad `m`, answering every permutation call with
`perm : S8 → m S8`; the plain names are the instance `m := Id`, `perm := Poseidon2.permute`. -/

/-- `prepare` against the permutation `perm`. -/
@[specialize] def prepareWith {m : Type → Type} [Monad m] (perm : S8 → m S8)
    (cnfText : String) (certBytes : ByteArray) : m (Option Run) :=
  (prepareProg cnfText certBytes).runWith perm

/-- `Run.challengerAtZeta` against the permutation `perm`. -/
@[specialize] def Run.challengerAtZetaWith {m : Type → Type} [Monad m] (perm : S8 → m S8)
    (r : Run) : m Challenger :=
  r.challengerAtZetaProg.runWith perm

/-- `Run.pcsOK` against the permutation `perm`. -/
@[specialize] def Run.pcsOKWith {m : Type → Type} [Monad m] (perm : S8 → m S8) (r : Run) :
    m Bool :=
  r.pcsOKProg.runWith perm

/-- Decode, check shapes, recompute the preprocessed commitment, replay the transcript. -/
def prepare (cnfText : String) (certBytes : ByteArray) : Option Run :=
  prepareWith (m := Id) Poseidon2.permute cnfText certBytes

/-- The challenger state after `ζ`, from which the PCS check continues. -/
def Run.challengerAtZeta (r : Run) : Challenger :=
  Run.challengerAtZetaWith (m := Id) Poseidon2.permute r

/-- The PCS (FRI) check. -/
def Run.pcsOK (r : Run) : Bool := Run.pcsOKWith (m := Id) Poseidon2.permute r

/-- **The verifier**, every permutation call answered by `perm`, in the monad `m`: parse
and decode, replay the Fiat–Shamir transcript, run FRI on the claimed openings (`pcsOK`),
and check the run (`checks`). -/
@[specialize] def verify {m : Type → Type} [Monad m] (perm : S8 → m S8)
    (cnfText : String) (certBytes : ByteArray) : m Bool :=
  (verifyProg cnfText certBytes).runWith perm

end Verifier
