# `Soundness/V4/Model/` — the sharded v4 statement

This directory states, and only states, the soundness of the **v4 constraint system proved
as several shards**.  Sources: `lrup/crates/lrup-air/spec/spec-v4.1.md` (§2–§4, §6, §9), the
AIR code `lrup/crates/lrup-air/src/*.rs` (normative where it disagrees with the spec), the
shard layout `lrup/crates/lrup-backend-p3/src/sharded.rs` (`shard_specs`,
`verify_sharded_parts`), the vendored `p3-batch-stark` fork (`shard.rs`) and `p3-lookup
0.6.3` (`Count`, `check_multiplicity_height_bound`, bus offsets).

The proof is in `Soundness/V4/Analysis/`; the boundary is checked by
`Soundness/V4/Meta/ModelClosure.lean` (`#v4ModelClosureOfType`), which allows exactly the
modules `Soundness.V4.Model.*` and `Soundness.Model.*`.

## Shared vocabulary (`Soundness/Model/`)

`F = ZMod goldilocks`, `Clause`, `Formula`, `SatLit`, `SatClause`, `Unsat`, `Certificate`,
`Falsified`, `RupChain`, `LRUPValid` (all `Soundness.Model.*`).  The conclusion of the
sharded theorem is `LRUPValid m n L κ ∧ Unsat m Φ`.

## Files

| file | contents |
|---|---|
| `Tables.lean` | the five v4 tables, `Segment` (one shard), `ShardedTrace`, `shardStart` (`shard_specs`) |
| `Constraints.lean` | `DerivedOK`, `HintOK`, `ConflictOK` (one field per `assert_*` of the AIR code), `EncodesFormula`, `RngIsRange` |
| `Buses.lean` | `fcount` (multiplicity sums in `F`), per-shard provide/consume of COPY/MEM/RANGE, `BusBalanced` (in `F`, summed over shards), `Segment.queryWeight` (the multiplicity bound) |
| `Valid.lean` | `ValidShardedTrace m n L Φ tr` |
| `ReadOff.lean` | `allRows` (concatenation of the shards) and the read-off `readOff Φ tr : Certificate` |
| `Theorem.lean` | `main_theorem_sharded` |

## Tables (§2, code column order)

* `InputTable`: `height`, preprocessed `id pos lit isLast`, main `use`.  **No `is_real`.**
* `DerivedTable`: `id pos lit isLast use mult isReal`.
* `HintTable`: `line h hidx pos lit isUnit sU seen last mult isReal` (no `len`,
  `chain_reset`, `lo`, `hi`).
* `ConflictTable`: `line h pos lit sU last hi isReal` (no `len`, `lo`).
* `RngTable`: preprocessed `value`, main `m16`.

A `Segment` is one shard: `input : Option InputTable` (present in shard 0 only), the three
witness slices, its own `rng`, and the publics `idStart idEnd isFinal : F` (`build_pvs`:
`T_derived` reads all three, `T_hint`/`T_conflict` the first two).  A `ShardedTrace` is
`numSegs`, `seg : ℕ → Segment`, and `idEnds : ℕ → ℕ` — the per-shard `id_end` claims, the
only layout data a sharded certificate carries.

## Local constraints (§3, as `eval` states them)

Selectors: ungated ↦ every row `i < height`; `when_first_row` ↦ row 0; `when_last_row` ↦
row `height - 1`; `when_transition` ↦ every `i` with `i + 1 < height`.  Booleanity is
`x * (x - 1) = 0` (`bool_check`).  Per-row constraints are stated only below the height (this is what the AIR gives and what
a bridge can supply).

* `DerivedOK T idStart idEnd isFinal`: booleanity of `is_last`, `is_real`; row 0
  `is_real = 1`, `id = id_start`, `pos = 1`; D1 `id' - id - is_last`; D2
  `(is_last - 1)(pos - pos' + 1)`, `is_last (pos' - 1)`; D5 `(1 - is_real) is_real'`,
  `(1 - is_real) use`, `(1 - is_real) mult`; D6 transition + last row; D7
  `(is_real - is_real')(id - (id_end - is_final))` + last row.
* `HintOK T idStart idEnd` (`Δ = line' - line` written out): booleanity of `is_unit`,
  `seen`, `last`, `is_real`; row 0 `pos = 1`, `seen = is_unit`, `is_real = 1`, `hidx = 1`,
  `line = id_start`; H1 (`h`, `hidx`); H2; H4 (gated by `is_real'`) and
  `last (seen - 1)`; H6 `(1 - is_real) is_real'`, `(1 - is_real)(1 - is_unit)`,
  `(1 - is_real) last`, `(1 - is_real) mult`; H7 `(1 - is_unit) mult`; H8 `(1 - last) Δ`,
  `last (1 - Δ)(hidx' - hidx - 1)`, `Δ (hidx' - 1)`; H9 `(is_real - is_real')(1 - Δ)`,
  `(is_real - is_real')(line - id_end)`, last row `is_real (1 - last)`,
  `is_real (line - id_end)`.
* `ConflictOK T idStart idEnd`: booleanity of `last`, `is_real`; row 0 `is_real = 1`,
  `line = id_start`, `pos = 1`; C1; C2; C3; C6 `(1 - is_real) is_real'`,
  `(1 - is_real) last`; C7 + last row; C8 + last row.
* `T_input`, `T_range`: no local constraints.  `EncodesFormula T Φ` pins `T_input`'s
  preprocessed columns: clause `c` at rows `off c + q` with
  `(id, pos, lit, is_last) = (c, q + 1, C_c[q], [q + 1 = |C_c|])`, every other row below the
  height at `pos = 0`.  Ids are `0`-based (the code's are `1`-based; all constraints and
  tuples are shift-invariant, and the verifier bridge shifts by `-1`).
  `RngIsRange`: height `2^20`, `value i = i`.

## Buses (§4) — balance in `F`, over all shards

`fcount N tup mul t = Σ_{i<N} [tup i = t] · mul i ∈ F`.  Per shard:

| bus | provide | consume |
|---|---|---|
| COPY | `T_input` (shard 0) `(id,pos,lit,is_last)·use`; `T_derived` `(id,pos,lit,is_last)·use` | `T_hint` `(h,pos,lit,last)·is_real`; `T_conflict` `(h,pos,lit,last)·is_real` |
| MEM | `T_derived` `(id,0,lit)·mult`; `T_hint` `(line,hidx,-lit)·mult` | `T_hint` `(line,s_u,lit)·(1-is_unit)`; `T_conflict` `(line,s_u,lit)·is_real` |
| RANGE | `T_range` `value·m16` | `T_hint` `(hidx-1-s_u)·is_real`, `(line-1-h-2^20(hidx-1-s_u))·(is_unit·is_real)`; `T_conflict` `hi·last`, `(line-1-h-2^20 hi)·last` |

`BusBalanced S provide consume := ∀ t, Σ_{k<S} provide k t = Σ_{k<S} consume k t` (in `F`).

The multiplicity bound, as `check_shared_multiplicity_height_bound` computes it over all
shards: `Σ_k queryWeight (seg k) < p` with `queryWeight s = 4·|T_hint| + 4·|T_conflict|`
(`table_entry` is `Count::provided`, weight 0; each `lookup_key` is `Count::bounded(_, 1)`).
Every consumer count is a constrained boolean, so this bounds every tuple's consumed count
by a natural `< p`; with `F`-balance that is what makes "a consumed tuple is provided by a
row with non-zero multiplicity" true.  (The proof needs nothing stronger: in particular it
never needs integer balance of the free provider multiplicities.)

## `ValidShardedTrace m n L Φ tr`

1. *Layout (`shard_specs`) and publics (`build_pvs`)*: `0 < numSegs`; for every shard
   `idEnds k < 2^29` and `shardStart n idEnds k ≤ idEnds k`, where
   `shardStart n idEnds 0 = n`, `shardStart n idEnds (k+1) = idEnds k + 1`;
   `idEnds (numSegs - 1) = n + L`; publics `idStart = shardStart …`, `idEnd = idEnds k`,
   `isFinal = [k + 1 = numSegs]`; `input.isSome ↔ k = 0`.
2. *Public input / shape*: `2m < p`; every clause of `Φ` shorter than `p`; every witness
   table height in `[1, 2^32]` (`2^{degree_bits}`, two-adicity 32).
3. *Preprocessed*: `EncodesFormula` for the shard carrying `T_input`; `RngIsRange` for every
   shard's `T_range`.
4. *Local*: `DerivedOK`, `HintOK`, `ConflictOK` for every shard, with that shard's publics.
5. *Global*: `multBound`; `copyBalanced`, `memBalanced`, `rngBalanced`.

Deliberately **not** included: the spec §9 aggregator rule "no shard contains only the
terminal line" (the verifier does not check it, and it is not needed: in a final shard with
`id_start = id_end` D7 asks the derived id ramp, which starts at `id_start`, to stop at
`id_start - 1`, which no trace of height `≤ 2^32` can do); any bound on `T_input`'s height;
any integer (`ℕ`) balance.

## Read-off

The read-off runs over the concatenation of the shards.  `allRows tr height` lists `(k, r)`
for `k < numSegs`, `r < height (seg k)`; `derivedRows`, `hintCopyRows`, `chainLen`,
`conflictRows` filter it, and `derivedClause`, `clauseAt`, `hintCite`, `hintCopyLits`,
`unitLit`, `unitPos`, `conflictCite`, `conflictLits`, `cite`, `citeNat`, `copyLits` and
`readOff` are built from those selections.

## Theorem

```lean
theorem main_theorem_sharded {m n L : ℕ} {Φ : Formula} {tr : ShardedTrace}
    (hvalid : ValidShardedTrace m n L Φ tr) :
    LRUPValid m n L (readOff Φ tr) ∧ Unsat m Φ
```

## Proof outline (`Soundness/V4/Analysis/`)

Per shard `k` with publics `(a, b, f)` (`a = shardStart`, `b = idEnds k`, `f = [last]`):

* **real prefix** (D5/H6/C6 + row 0): `is_real = 1` exactly on `[0, R)`, `R ≥ 1`;
* **ramps** (`ramp_column_eq`): `T_derived.id r = a + #{is_last before r}`,
  `T_conflict.line r = a + #{last before r}`, `T_hint.line r = a + #{Δ = 1 before r}`; for
  `T_hint` first `hidx r = I r ∈ [1, r + 1]` and `Δ ∈ {0,1}` by a joint induction (H1, H8 —
  `Δ ∉ {0,1}` would force `hidx = 0`);
* **the end of the real region** (D6/D7, H9 + H8's first conjunct, C7/C8): its last row
  closes a block and carries `b - f` (derived) or `b` (hint, conflict); with heights
  `≤ 2^32` and ids `< 2^29` nothing wraps, so the real ids/lines are exactly `[a, b - f]` /
  `[a, b]`;
* **blocks** (one generic lemma): a key `κ : ℕ → ℕ` constant across a non-closing row and
  strictly increasing across a closing one has interval level sets, each closed by its last
  row and opened after a closing row.  Keys: `#is_last` (derived), `#last` (conflict),
  `#Δ · (height + 1) + hidx` (hint copies), `#Δ` (hint lines);
* **one unit row per copy** (H4 + booleanity of `seen`);
* **`k_j` = the last copy's `hidx`**, copies of line `j` labelled `1 … k_j`.

Across shards: the shard intervals `[shardStart k, idEnds k]` are disjoint and cover
`[n, n + L]`, so a line's rows all sit in one shard and the global read-off of a line is its
owner shard's local read-off.  Buses: a consumer row with count `1` makes the consumed sum a
natural in `(0, p)`, hence the provided sum is non-zero, hence some provider row carries the
tuple with non-zero multiplicity; D5/H6/H7 make that row real (and a unit row), and
`T_input`'s pad rows sit at position `0`, which no consumer reaches.

Then, per field of `LRUPValid`: `terminal` (D7 in the last shard), `nonempty` (D1 ramp),
`chain_pos` (H8/H9), `cite_eq` (`ZMod` round trip), `replica` (COPY with the end-of-clause
flag), `cite_lt` (the two RANGE limbs on T_hint's unit row / T_conflict's last row, P1 with
ids `< 2^29`), `rup` (MEM + R_ord, P2), `entails` (`entails_of_rup`); `Unsat` is
`unsat_of_lrupValid`.

### Analysis files

| file | claim |
|---|---|
| `Basic` | `2^41 < p`; booleanity ⇒ bit; cast injectivity; P1 `lt_of_gap`, P2 `lt_of_ord` |
| `RealPrefix` | `is_real` is a prefix; how the prefix ends (D6/D7, H9, C7/C8 shape) |
| `Block`, `BlockRows` | level sets of a block key are blocks; `pos` ramps and closing flags along a block |
| `DerivedShape`, `ConflictShape`, `HintShape`, `HintLine` | per-shard shapes; hint `hidx ∈ [1, r+1]`, `Δ ∈ {0,1}`, copy blocks, exactly one unit row, `k_j` = last `hidx` |
| `Layout` | `shard_specs` ranges partition `[n, n+L]`; owners |
| `AllRows` | selections of the concatenated shards that live in one shard |
| `SegmentShape` | per-shard publics as naturals; real rows' ids/lines in the shard's range; ownership |
| `BusProvider` | F-balance + multiplicity bound ⇒ consumed tuple has a provider row (COPY/MEM/RANGE) |
| `DerivedClause`, `CopyTuple`, `CopyReplica` | a derived clause is a block; COPY-provided tuples are clause positions; replica |
| `HintCopies`, `ConflictCopies`, `ChainCopies` | a line's copies across shards; each cites `c < j` and replicates `D_c` |
| `UnitIndex`, `RupReadOff` | `unitPos`/`unitLit`; MEM base cases; `rup` |
| `StructuralReadOff` | `terminal`, `nonempty`, `chain_pos` |
| `TheoremProof` | assembly; `entails` and `Unsat` via `entails_of_rup`, `unsat_of_lrupValid` |

Reused from `Soundness/Analysis/`: `goldilocks_prime` (via `BitColumn`), `ramp_column_eq`,
`stepCount` and its lemmas, `filter_range_eq_range'`, `filterRange_length_succ`,
`natCast_inj_of_lt`, `entails_of_rup`/`satClause_of_rupChain`, `unsat_of_lrupValid`.
