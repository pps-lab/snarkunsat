# LRUP Verification AIR — Specification (v4)

A single-stage AIR family for verifying trimmed, RUP-only LRAT (UNSAT) certificates over Goldilocks, with LogUp buses as the only non-local mechanism.

---

## 0. Preprocessing contract

The AIR assumes its input satisfies five invariants, established by a linear pass before trace generation. The constraint system is exactly as rigid as this normal form.

1. **Trimmed, RUP-only.** Run `lrat-trim`; reject RAT lines; discard deletions (no liveness condition anywhere below).
2. **Early-conflict truncation.** While replaying each chain, if hint $i < k$ has no surviving literal, terminate the chain at $i$: promote $D_{h_i}$ to the conflict slot, drop the rest.
3. **Subsumed-weakening elimination.** A chain of length 1 (zero units) derives a clause subsumed by its single hint; delete the line, rewrite later citations to cite the hint, re-truncate, repeat to fixpoint. Afterward **every chain has ≥ 1 unit and exactly one conflict, at the end**.
4. **Exactly one empty clause, and it is last.** For *completeness*: T_derived has no rows for ⊥, so a mid-proof empty clause is unrepresentable (it would break the T_derived id ramp). Trimming guarantees the invariant.
5. **Bounds** (checked in `validate_proof_shape`): input ids $0..n{-}1$ consecutive; derived ids consecutive from $n$; $n + L < 2^{32}$; no empty input clause; every chain has at most $2^{b}$ units, $b$ = `RANGE_BITS` = 20 (§1): $k_j \leq 2^{20}$, i.e. at most $2^{20} + 1$ hints with the conflict. A completeness bound only: the largest unit-order lookup value is $\mathtt{hidx} - 1 - \mathtt{s\_u} = k_j - 1$ (the last unit hint citing a clause literal, $\mathtt{s\_u} = 0$), so $k_j \leq 2^{b}$ keeps every such value inside T_range. Enforced by `lrup_trace::check_chain_lengths` (`ChainTooLong`), which `validate_proof_shape` and trace generation (`TraceSource::new`) both run.

## 1. Conventions and encoding

**Field.** Goldilocks, $p = 2^{64} - 2^{32} + 1$. LogUp running sums and the algebraic Fiat–Shamir challenges live in the cubic trinomial extension $\mathbb{K} = \mathbb{F}_p[x]/(x^3 - x - 1)$, $|\mathbb{K}| = p^3 \approx 2^{192}$; no witness column does. *(A degree-5 binomial extension, $x^5 - 3$, $p^5 \approx 2^{319.5}$, buys nothing at 128 bits under unique decoding and costs 5/3 the width of every extension column.)*

**Proven security target.** 140 bits per proof under unique decoding: 128 bits, plus $\log_2 N_{\max} = 10$ for a union bound over the at most $N_{\max} = 2^{10}$ proofs of one certificate (shard proofs and every recursion proof), plus 2 bits of headroom; Poseidon2's 128-bit design security caps the system as a whole at 128 bits. FRI at `log_blowup = 1` (rate $1/2$, $-\log_2 \tfrac{3}{4} \approx 0.415$ proven bits/query): 285 queries + 22 bits of query grinding $\approx 140.29$ bits. Commit-phase, batching, lookup and OOD grinding are 0 bits, so no field-size term is boosted. The field-size terms, per proof, from the unique-decoding formulas of `p3-security` 0.9.0-rc.2, at a shard of $\leq 2^{25}$ rows per table (LDE $|D| \leq 2^{26}$) and, in brackets, at the two-adic ceiling ($2^{31}$ rows, $|D| = 2^{32}$, the tallest table this field commits at this rate):

- **FRI batching** $(F - 1)\,|D| / |\mathbb{K}|$, $F \leq 186$ batched (column, point) pairs — the 78 base-equivalent columns of the five tables at $\zeta, \zeta\omega$, plus $\leq 2$ quotient chunks of 3 base columns per table at $\zeta$: $2^{-158.5}$ [$2^{-152.5}$].
- **FRI folding**, per round, arity $\leq 8$: $7(|D| + 1)/|\mathbb{K}|$: $2^{-163.2}$ [$2^{-157.2}$]; over all 9 [11] rounds $2^{-160.0}$ [$2^{-153.7}$].
- **DEEP/ALI**: $(4k + 2)/|\mathbb{K}|$ per table of height $k$ (degree 3, 2 quotient chunks), summed over five tables at the cap: $2^{-162.7}$ [$2^{-156.7}$]. ALI's $\#\text{constraints}/|\mathbb{K}|$ is below $2^{-185}$.
- **LogUp** $N (W + 2)/|\mathbb{K}|$, $N$ = interaction rows over *all* shards (one pair serves every shard, §9), $W = 4$: $2^{-151.4}$ at $N \approx 2^{38}$ (a $2^{35}$-row T_hint; T_range's $2^{20}$ rows per shard add at most $2^{30}$ over $2^{10}$ shards, which does not move the exponent). T_range is below the $2^{25}$-row cap, so the other terms stand as stated.

Each term is below $2^{-148}$ and clears the 140-bit target by more than 11 bits; with them the per-proof error stays below $2^{-140.28}$, and the union bound over $2^{10}$ proofs gives at least 130 bits. **Unique decoding is required:** at $|\mathbb{K}| \approx 2^{192}$ the list-decoding (Johnson) analyses carry proximity-gap terms of order $|D|^2/|\mathbb{K}|$ ($2^{-140}$ at $|D| = 2^{26}$, $2^{-128}$ at $2^{32}$, before constants), so no bits are claimed in that regime and queries are never traded against the Johnson radius. **Ceiling: about 150 bits**, set by the LogUp term (and by batching at the two-adic ceiling); the 140-bit target stays below it. Poseidon2 width 12 with 6-element (384-bit) digests and capacity keeps binding off the critical path. *(The ZK configuration requires `log_blowup` ≥ 2. `zk_config.rs` shares the challenge field, width-12 hash and challenger with `config.rs` but keeps its own FRI parameters (`log_blowup: 2`, 128 queries, 16-bit query grinding), which the analysis above does not cover.)*

**Literals.** Variables $1, \dots, m$; $x_v \mapsto v$, $\lnot x_v \mapsto p - v$ (written $-v$). Negation is field negation; $0$ is never a literal.

**Ids.** Input clauses $0 \dots n{-}1$; derived lines consecutive from $n$. Bound: $n + L < 2^{32}$.

**Range table.** T_range holds the values $0 \dots 2^{b}{-}1$, $b$ = `RANGE_BITS` = 20 (`lrup-air/src/range.rs`), so $2^{20}$ rows in every proof. Every number below written $2^{b}$ is this table's height.

**Positions.** Literals of a clause sit at positions $1 \dots |C|$ in canonical (file) order; the final position is flagged `is_last` (providers) / `last` (consumers). No table stores $|C|$. Position $0$ is reserved for T_input pad rows and is never reachable by a consumer.

**Unit indices.** The unit-producing hint copies of a chain are numbered $\mathtt{hidx} = 1 \dots k_j$ by the H8 ramp; the unique unit row (H4) of the copy at index $i$ carries the learned literal $u_i$, and its MEM provide carries the **negation** $\lnot u_i$ (computed in the interaction as $-\mathtt{lit}$; no stored-negation column exists). "The unit learned at index $i$" is well-defined by position in the ramp.

**Copy-boundary indicator.** In T_hint, $\Delta := \mathtt{line}[i{+}1] - \mathtt{line}[i]$ is 1 exactly on the final row of a line's final copy. It is an expression over the two-row window, used only in transition constraints.

**Public values.** T_derived: (`id_start`, `id_end`, `is_final`). T_hint and T_conflict: (`id_start`, `id_end`). `id_start` $= n$ anchors the derived-id ramps — the verifier must *derive* it from the public clause count rather than accept it, since a prover-chosen `id_start` can shadow input clause ids (§3); `id_end` is welded to the traces (H9/C8) and *defines the terminal condition* via D7, additionally revealing $L = \mathtt{id\_end} - n$; `is_final` $\equiv 1$ in the monolithic baseline and becomes a per-shard public only under §9. Globals: $n$, $m$, the formula (public CNF; committed-CNF variant noted in §2).

**Leakage.** The verifier learns prover-chosen upper bounds (power-of-two buckets by default; coarser by padding policy) on $L$, $\sum_j |C_j|$, $\sum_j \sum_i |D_{h_i}|$, $\sum_j |D_{h_{k_j}}|$, and (committed-CNF mode) $\sum_i |C_i|$. No max-width statistic is revealed anywhere. All heights and `id_end` are paddable, so exact values are a minimum-padding prover's choice, not a structural leak.

**Named preconditions** (each checkable by inspection; re-verify on any field or bound change):

- **P1 (id-gap disjointness).** Acceptance set of the gap decomposition $\mathtt{lo} + 2^{b}\mathtt{hi}$, both limbs in $[0, 2^{b})$, is $[0, M]$, $M = 2^{2b}{-}1 = 2^{40}{-}1$; maximum forgeable deficit is $D = 2^{32}{-}1$ (from id integrality, *not* from the range check). Require $M + D < p$: $2^{40} + 2^{32} < 2^{64}$ ✓ (any $b \leq 31$ satisfies it; completeness needs $2^{2b} > n + L$, §6, so $b \geq 16$ at $n + L < 2^{32}$, and $b \geq 15$ under the implementation's id bound $2^{29}$). `lo` is an interaction expression and, in T_hint, `hi` is the expression $\mathtt{hidx} - 1 - \mathtt{s\_u}$ evaluated on the unit row; the limbs are each range-checked exactly once per copy, so P1 applies as stated.
- **P2 (unit-order disjointness).** On **non-unit** rows: acceptance set $[0, 2^{b})$; deficit bounded by the largest genuine `hidx` value (a non-unit row's `s_u` must equal a provider index — 0 or a ramp-generated `hidx`), which the H8 ramp bounds by trace height. Require $2^{b} + H < p$: $2^{20} + H < 2^{64}$ for every committable height $H \leq 2^{32}$ ✓. On unit rows the same lookup is the `hi` limb and P1 governs it; unit-row `s_u` is never used as an index.
- **P3 (multiplicity height bound).** $\sum_i w_i h_i < p$ over all `bounded` bus terms in the batch — checked exactly by the framework; at $p \approx 2^{64}$ never binding.
- **P4 (per-tuple global count).** No single tuple queried $\geq p$ times. Monolithic: implied by P3. (Under §9: total citations of any clause $< 2^{64}$ — unreachable.)

**Pad-fill contract.** Transition constraints are *ungated*; each witness table's padding region is filled deterministically so every constraint holds there (§3 gives each fill). Exactly one constraint (H4's `seen` recurrence) is gated by $\mathtt{is\_real}[i{+}1]$ because no fill can satisfy it. All padding is a suffix (`is_real` non-increasing), and `is_real[0] = 1` on every witness table. T_input is preprocessed and has no `is_real`; its pad rows are the fixed tuple $(0, 0, 0, 0)$.

## 2. Tables

Five tables, all committed in one round. Heights are per-table powers of two (independent; the framework commits mixed heights in one tree). Widths are never padded.

**T_input** — one row per literal of each input clause. Preprocessed: `(id, pos, lit, is_last)`; pad rows `(0, 0, 0, 0)`. Main: `(use)` — the citation count, free witness. *(Committed-CNF variant: the structure columns move to main, T_derived's constraint block D1/D2/D5/D6 is reused with `is_last` in the reset role, and a Poseidon2 chip binds them to $\mathrm{com}_F$.)*

**T_derived** — one row per **clause literal** of each non-terminal derived line. The terminal ⊥ has no rows here.

| col | meaning |
|---|---|
| `id` | derived clause id |
| `pos` | $1 \dots \lvert C_{\mathtt{id}} \rvert$ |
| `lit` | the literal |
| `is_last` | 1 on the clause's final row (equals the id step, D1) |
| `use` | citation count of $C_{\mathtt{id}}$ (free witness) |
| `mult` | MEM demand landing on this row (free witness) |
| `is_real` | padding flag |

**T_hint** — one row per literal of each unit-producing hint copy; **copies line-major and consecutive, `hidx`-ordered within each line, one copy per $(\mathtt{line}, \mathtt{hidx})$ — enforced by H8/H9, not by convention.** Columns:

| col | meaning |
|---|---|
| `line` | the line whose chain this copy belongs to |
| `h` | cited clause id |
| `hidx` | unit index of this copy, $1 \dots k_{\mathtt{line}}$ |
| `pos` | $1 \dots \lvert D_{\mathtt{h}} \rvert$ |
| `lit` | the literal |
| `is_unit` | 1 on the copy's unit row |
| `s_u` | **non-unit rows:** unit index of the base row certifying `lit` false ($0$ = clause literal of $C_{\mathtt{line}}$ via T_derived; $\geq 1$ = unit learned at that index of the same line). **Unit row:** $\mathtt{hidx} - 1 - \mathtt{hi}$, encoding the high limb of the copy's id gap. |
| `seen` | running unit count within the copy (H4) |
| `last` | 1 on the copy's final row |
| `mult` | MEM demand on this row's unit provide (free witness; forced 0 off unit rows and in padding) |
| `is_real` | padding flag |

Every line has ≥ 1 unit (§0.3), so every id $n \dots \mathtt{id\_end}$ appears; T_derived covers $n \dots \mathtt{id\_end} - \mathtt{is\_final}$. The terminal line's hint block exists (⊥ has a chain); only its clause literals don't.

**T_conflict** — one row per literal of each conflict copy, **copies in line order, one per line** (enforced by C1/C8, not by convention): `(line, h, pos, lit, s_u, last, hi, is_real)`. `hi` is the high limb of the id gap, meaningful on `last` rows only. No unit machinery, and **no unit-order range check**: a conflict is checked after the full chain, so any base row is legal.

**T_range** — preprocessed value column $0 \dots 2^{b}{-}1$ ($b$ = `RANGE_BITS` = 20, so $2^{20}$ rows, in every shard); main: one free witness multiplicity column `mult`. No local constraints.

**Widths.** Base-field-equivalent width = main + $3\times$(LogUp aux columns) at the degree-3 extension of §1; aux = 1 accumulator + one fraction column per packed interaction group (packing is same-bus only, two degree-1-tuple terms per column at the degree-3 budget).

| table | main | aux ext cols | base-equiv width |
|---|---|---|---|
| T_hint | 11 | 4 | 23 |
| T_conflict | 8 | 4 | 20 |
| T_derived | 7 | 3 | 16 |
| T_input | 4 prep + 1 | 2 | 11 |
| T_range | 1 prep + 1 | 2 | 8 |

T_hint dominates every real trace, so it is the table that sets peak memory.

## 3. Local constraints

Booleanity is listed per table and not repeated. First-row constraints: `is_real[0] = 1` on every witness table (footnote for §9: a shard containing only the terminal line would have an empty T_derived; the planner must not create one).

Constraint labels are stable identifiers cited by the code and tests, so they are not contiguous: I1, I2, D3, D4, H3, H5, C4 and C5 are unused.

### T_input

**No local constraints.** The preprocessed columns are setup data. A pad row's tuple $(0, 0, 0, 0)$ is unreachable because every active consumer row has $\mathtt{pos} \in [1, N]$ (H2/C3 ramp from a row-0 anchor of 1).

**Verifier obligation (not a constraint).** §6's induction assumes T_input and T_derived own disjoint id ranges — a single id answerable from both tables lets a copy splice position 1 from the input clause and position 2 from the derived clause, a clause that exists nowhere. Nothing in the AIR enforces this: it holds because $\mathtt{id\_start} = n$ is *computed by the verifier* from the public clause list and enters the transcript as a public value. A verifier that instead reads `id_start` out of the proof is unsound. (Under the committed-CNF variant, $n$ stops being public and this becomes an in-circuit obligation.)

### T_derived

Booleans: `is_last`, `is_real`. Row 0: $\mathtt{id} = \mathtt{id\_start}$ and $\mathtt{pos} = 1$.

$$
\begin{aligned}
&\text{(D1)} && \mathtt{id}[i{+}1] - \mathtt{id}[i] - \mathtt{is\_last}[i] = 0\\
&\text{(D2)} && (1-\mathtt{is\_last}[i])(\mathtt{pos}[i{+}1]-\mathtt{pos}[i]-1) = 0, \qquad \mathtt{is\_last}[i]\,(\mathtt{pos}[i{+}1]-1) = 0\\
&\text{(D5)} && (1-\mathtt{is\_real}[i])\,\mathtt{is\_real}[i{+}1] = 0; \quad (1-\mathtt{is\_real})\,x = 0 \ \ x \in \{\mathtt{use}, \mathtt{mult}\}\\
&\text{(D6)} && (\mathtt{is\_real}[i]-\mathtt{is\_real}[i{+}1])(1-\mathtt{is\_last}[i]) = 0; \quad \mathtt{is\_real}[N{-}1](1-\mathtt{is\_last}[N{-}1]) = 0\\
&\text{(D7)} && (\mathtt{is\_real}[i]-\mathtt{is\_real}[i{+}1])\,\big(\mathtt{id}[i] - (\mathtt{id\_end}-\mathtt{is\_final})\big) = 0; \quad \text{last-row variant}
\end{aligned}
$$

D1/D2 make `is_last` exactly the clause-final flag: `id` is constant on a clause's rows, `pos` runs $1 \dots |C|$, and `is_last` = 1 on precisely the row with $\mathtt{pos} = |C|$. This is what makes the COPY tuple's fourth slot trustworthy on the T_derived side. D5's zeroing of `use`/`mult` in padding is **load-bearing** even though monolithically the pad id is uncitable: under §9 the pad id $\mathtt{id\_end}+1$ of a non-final shard is the next shard's `id_start`, and its MEM tuples $(\mathtt{id}, 0, \cdot)$ would land in that line's clause-literal namespace. D7 is the terminal condition: in the final shard T_derived stops one id early — the terminal line has no clause literals, i.e. is ⊥ — and simultaneously binds `id_end` to the trace. **Pad fill:** `id` steps once to $\mathtt{id\_end}-\mathtt{is\_final}+1$ then holds; `pos` ramps from 1 (D2 is ungated); everything else 0.

### T_hint

Booleans: `is_unit`, `seen`, `last`, `is_real`. Row 0: $\mathtt{line} = \mathtt{id\_start}$, $\mathtt{hidx} = 1$, $\mathtt{pos} = 1$, $\mathtt{seen} = \mathtt{is\_unit}$. Write $\Delta := \mathtt{line}[i{+}1] - \mathtt{line}[i]$.

$$
\begin{aligned}
&\text{(H1)} && (1-\mathtt{last}[i])(x[i{+}1]-x[i]) = 0 \quad x \in \{\mathtt{h}, \mathtt{hidx}\}\\
&\text{(H2)} && (1-\mathtt{last}[i])(\mathtt{pos}[i{+}1]-\mathtt{pos}[i]-1) = 0, \qquad \mathtt{last}[i]\,(\mathtt{pos}[i{+}1]-1) = 0\\
&\text{(H4)} && \mathtt{is\_real}[i{+}1]\cdot\big(\mathtt{seen}[i{+}1] - (1-\mathtt{last}[i])\,\mathtt{seen}[i] - \mathtt{is\_unit}[i{+}1]\big) = 0; \qquad \mathtt{last}\cdot(\mathtt{seen}-1) = 0\\
&\text{(H6)} && (1-\mathtt{is\_real}[i])\,\mathtt{is\_real}[i{+}1] = 0; \quad (1-\mathtt{is\_real})(1-\mathtt{is\_unit}) = 0; \quad (1-\mathtt{is\_real})\,x = 0 \ \ x \in \{\mathtt{last}, \mathtt{mult}\}\\
&\text{(H7)} && (1-\mathtt{is\_unit})\,\mathtt{mult} = 0\\
&\text{(H8)} && (1-\mathtt{last}[i])\,\Delta = 0; \qquad \mathtt{last}[i]\,(1-\Delta)\,(\mathtt{hidx}[i{+}1]-\mathtt{hidx}[i]-1) = 0; \qquad \Delta\,(\mathtt{hidx}[i{+}1]-1) = 0\\
&\text{(H9)} && (\mathtt{is\_real}[i]-\mathtt{is\_real}[i{+}1])(1-\Delta) = 0; \quad (\mathtt{is\_real}[i]-\mathtt{is\_real}[i{+}1])(\mathtt{line}[i] - \mathtt{id\_end}) = 0;\\
&&& \mathtt{is\_real}[N{-}1]\,(1-\mathtt{last}[N{-}1]) = 0; \quad \mathtt{is\_real}[N{-}1]\,(\mathtt{line}[N{-}1] - \mathtt{id\_end}) = 0
\end{aligned}
$$

H4 is the **one gated constraint** in the system (degree 3): padding must have $\mathtt{is\_unit} = 1$ (so the MEM-consume multiplicity vanishes there — and H6's `mult` zeroing keeps the MEM *provide* inert too), and no `seen` fill satisfies the ungated recurrence under booleanity. H4's "exactly one unit row per copy" is load-bearing **twice**: for unit-index uniqueness (§4) and for gap-check coverage — the id-gap lookups fire on the unit row, so every copy is gap-checked exactly once.

**H8 is the ramp, stated over $\Delta$.** The first conjunct says `line` is constant within a copy (it stands in for a `line` term in H1). On a copy-final row, `hidx` either steps by one ($\Delta = 0$) or resets to 1 ($\Delta = 1$). **Booleanity of $\Delta$ is implied and not emitted:** off copy-final rows $\Delta = 0$; on a copy-final row with $\Delta \notin \{0, 1\}$ the last two conjuncts force $\mathtt{hidx}[i{+}1] = 1$ and $\mathtt{hidx}[i] = 0$, but `hidx` $\geq 1$ by induction from the row-0 anchor. Consequences, all structural: T_hint contains **exactly one copy per $(\mathtt{line}, \mathtt{hidx})$ with $\mathtt{line}$ ranging over $[\mathtt{id\_start}, \mathtt{id\_end}]$ and $\mathtt{hidx}$ over $1 \dots k_{\mathtt{line}}$, in order** — existence, uniqueness, integrality, and $\mathtt{hidx} \geq 1$, with no bus. A hint block for an *input* id is unrepresentable (the ramp cannot reach below `id_start`).

**H9.** The first transition conjunct forces $\Delta = 1$ at the real→pad boundary, which via H8 forces $\mathtt{last} = 1$ there (copy atomicity); the second is the end binding. The last-row variants do not use $\Delta$: it is meaningless on the last row (the window wraps to row 0), and a real last row ending a copy of line `id_end` is by definition the end of the final chain.

**Pad fill:** `line` steps once to $\mathtt{id\_end}+1$ then holds ($\Delta = 0$ in padding, forced by H8 with $\mathtt{last} = 0$); `hidx` $= 1$ throughout (set by the boundary reset, held by H1); `pos` ramps from 1 (H2 ungated); $\mathtt{is\_unit} = 1$; everything else 0 (in particular $\mathtt{s\_u} = 0$, though every padding interaction is gated off regardless).

### T_conflict

Booleans: `last`, `is_real`. Row 0: $\mathtt{line} = \mathtt{id\_start}$ and $\mathtt{pos} = 1$.

$$
\begin{aligned}
&\text{(C1)} && \mathtt{line}[i{+}1] - \mathtt{line}[i] - \mathtt{last}[i] = 0\\
&\text{(C2)} && (1-\mathtt{last}[i])(\mathtt{h}[i{+}1]-\mathtt{h}[i]) = 0\\
&\text{(C3)} && (1-\mathtt{last}[i])(\mathtt{pos}[i{+}1]-\mathtt{pos}[i]-1) = 0, \qquad \mathtt{last}[i]\,(\mathtt{pos}[i{+}1]-1) = 0\\
&\text{(C6)} && (1-\mathtt{is\_real}[i])\,\mathtt{is\_real}[i{+}1] = 0; \quad (1-\mathtt{is\_real})\,\mathtt{last} = 0\\
&\text{(C7)} && (\mathtt{is\_real}[i]-\mathtt{is\_real}[i{+}1])(1-\mathtt{last}[i]) = 0; \quad \mathtt{is\_real}[N{-}1](1-\mathtt{last}[N{-}1]) = 0\\
&\text{(C8)} && (\mathtt{is\_real}[i]-\mathtt{is\_real}[i{+}1])(\mathtt{line}[i] - \mathtt{id\_end}) = 0; \quad \text{last-row variant}
\end{aligned}
$$

C1 is the ramp idiom: T_conflict contains **exactly one copy per id in $[\mathtt{id\_start}, \mathtt{id\_end}]$, in order**. `last` is a column here (unlike T_hint's $\Delta$) because it is read by interactions (COPY tuple, RANGE gates), and interactions must not read the next row (§7). There is no unit row to host `hi`, so it is a column. **Pad fill:** `line` steps once to $\mathtt{id\_end}+1$ then holds; `pos` ramps from 1; everything else 0.

## 4. The buses

**Three buses.** Domain separation is the framework's: each bus name gets a challenge prefix one power above any payload slot — no tag constants in tuples; distinct names suffice. Tuples on one bus share width and element order (define both once, consumed by every side).

**The organizing principle.** A bus earns its keep by *value correspondence* — matching literals to positions (COPY), literals to unit indices (MEM) — never by cardinality alone. Pure existence/uniqueness obligations are enforced by public-anchored ramps (D1, H8, C1), which cost no fraction columns. The dual observation: **where a bus already carries a value correspondence, it can absorb a local check for free** — copy completeness rides COPY's fourth slot instead of a width column plus a local check, and the id-gap identity rides the RANGE tuple instead of a `lo` column plus a local identity. Absence from a provider table is also an enforcement mechanism: the terminal id owns no clause literals, so a terminal hint claiming $s_u = 0$ demands a tuple nobody provides.

**Count discipline.** `Count::provided` (weight 0, exempt from P3) *exactly* for the free witness multiplicities: `use` (T_input, T_derived), `mult` (T_derived, T_hint, T_range). Everything else is `Count::bounded(expr, 1)` with `expr` a product of constrained booleans. `LookupBus` (`table_entry`/`lookup_key`) for all three buses. Signs belong to the wrapper methods, never hand-applied.

| bus | provider | tuple | mult | consumer | tuple | mult |
|---|---|---|---|---|---|---|
| COPY | T_input; T_derived | $(\mathtt{id}, \mathtt{pos}, \mathtt{lit}, \mathtt{is\_last})$ | `use` (provided) | T_hint; T_conflict | $(\mathtt{h}, \mathtt{pos}, \mathtt{lit}, \mathtt{last})$ | b(`is_real`) |
| MEM | T_derived; T_hint | $(\mathtt{id}, 0, \mathtt{lit})$; $(\mathtt{line}, \mathtt{hidx}, -\mathtt{lit})$ | `mult` (provided) | T_hint; T_conflict | $(\mathtt{line}, \mathtt{s\_u}, \mathtt{lit})$ | b($1{-}\mathtt{is\_unit}$); b(`is_real`) |
| RANGE | T_range | $(v)$ | `mult` (provided) | see below | | |

RANGE consumers (all tuples degree 1):

| table | name | value | mult | meaning |
|---|---|---|---|---|
| T_hint | R_ord | $\mathtt{hidx} - 1 - \mathtt{s\_u}$ | b(`is_real`) | non-unit row: $\mathtt{s\_u} < \mathtt{hidx}$; unit row: `hi` limb |
| T_hint | R_gap | $\mathtt{line} - 1 - \mathtt{h} - 2^{b}(\mathtt{hidx} - 1 - \mathtt{s\_u})$ | b($\mathtt{is\_unit}\cdot\mathtt{is\_real}$) | `lo` limb, unit row only |
| T_conflict | — | $\mathtt{hi}$ | b(`last`) | `hi` limb |
| T_conflict | — | $\mathtt{line} - 1 - \mathtt{h} - 2^{b}\,\mathtt{hi}$ | b(`last`) | `lo` limb |

**Packing.** Every multiplicity is degree ≤ 2 with degree-1 tuples, so any two same-bus interactions pin at degree $\max(1 + 2,\ 2 + 1) = 3$, within budget. T_hint: COPY (1 col), MEM consume+provide (1), R_ord+R_gap (1) → 3 fraction columns + accumulator. T_conflict: COPY (1), MEM (1), two RANGE (1) → 3 + accumulator. T_derived: COPY (1), MEM (1) → 2 + accumulator. The R_gap gate is $\mathtt{is\_unit}\cdot\mathtt{is\_real}$ rather than `is_unit` alone because padding has $\mathtt{is\_unit} = 1$ and its gap value ($\mathtt{id\_end}$ under the pad fill) need not be in range; the degree-2 gate costs nothing at this packing.

T_hint's MEM provide is sent from *every* row with the raw `mult` column as its (provided) multiplicity; H6/H7 zero `mult` off unit rows and in padding, so non-unit and pad rows provide with multiplicity 0. A T_hint unit row consumes on COPY, provides on MEM, and runs both RANGE lookups simultaneously — different buses or different tuples, no interaction.

How the pieces interlock:

- **COPY** makes each copy a complete, exact, ordered replica of the cited clause. A consumer copy is the rows $1 \dots P$ of one `h` (H1/H2 from the row-0 / reset anchor $\mathtt{pos} = 1$), with `last` = 1 on row $P$ only. Its tuples match $C_h$'s provider rows only if every $(\mathtt{pos}, \mathtt{lit})$ agrees and $(h, P, \cdot, 1)$ is provided — i.e. $P = |C_h|$, because D1/D2 (T_derived) or setup (T_input) put `is_last` = 1 exactly on the final position. Prefix copies end on an `is_last` = 0 position; overlong copies reach a position that doesn't exist. Exact integer counting — challenge-free.
- **`use` needs no constancy constraint.** Each complete copy of $h$ consumes each of $C_h$'s tuples exactly once, so the demand on every row of $C_h$ equals the number of copies of $h$. Balance forces each row's `use` to that common value. A row-by-row lie only unbalances.
- **Unit indexing is structural, not bus-borne.** H8 forces the copies of line $j$ to carry `hidx` exactly $1 \dots k_j$, one each; H4 forces exactly one unit row per copy; that row is the unique MEM provider at $(j, i, \lnot u_i)$. So a consumer naming $(j, s_u, \mathtt{lit})$ with $s_u \geq 1$ can match only the unit learned at index $s_u$ of line $j$.
- **MEM + R_ord** are the RUP membership check with acyclicity: each non-unit hint literal names a base row (clause literal at $\mathtt{s\_u} = 0$ via T_derived, or the unit at index $s_u$ via T_hint's own provide), and $\mathtt{hidx} - 1 - \mathtt{s\_u} \in [0, 2^{b})$ forces $\mathtt{s\_u} < \mathtt{hidx}$ (P2). Conflict literals skip the order check. $\mathtt{hidx} \geq 1$ (H8) keeps the index-0 namespace exclusively T_derived's.
- **Conflict existence** is structural: C1/C8 force exactly one conflict copy per line.
- **Id integrity**: `h` inherits integrality from COPY (it must equal a provider id — T_input's are setup data, T_derived's ramp from a verifier-derived public start); T_hint's `line` and `hidx` from its own ramp; T_conflict's `line` from its ramp. The two RANGE limb lookups — on T_hint's unit row (`hi` read through `s_u`) and on T_conflict's last row — give $\mathtt{h} < \mathtt{line}$ as integers (P1): the clause DAG is acyclic. The unit row's `s_u` is a free witness whose only role is to carry `hi`: it feeds no MEM consume (gated by $1 - \mathtt{is\_unit}$), so it cannot be confused with an index.

## 5. Worked example

Formula ($n = 4$, $m = 2$): $C_0 = (x_1 \lor x_2)$, $C_1 = (x_1 \lor \lnot x_2)$, $C_2 = (\lnot x_1 \lor x_2)$, $C_3 = (\lnot x_1 \lor \lnot x_2)$. Line 4 derives $(x_1)$ from hints $[0, 1]$; line 5 derives $\bot$ from $[4, 2, 3]$. Publics: `id_start` 4, `id_end` 5, `is_final` 1.

Replay — line 4: assume $\lnot x_1$; $C_0$ gives unit $x_2$ ($u_1$); $C_1$ conflicts. Line 5: $C_4$ gives unit $x_1$ ($u_1$); $C_2$ gives unit $x_2$ ($u_2$); $C_3$ conflicts.

**T_input** `(id, pos, lit, is_last | use)` — eight rows, no padding at height 8: $(0,1,1,0|1)$ $(0,2,2,1|1)$ $(1,1,1,0|1)$ $(1,2,-2,1|1)$ $(2,1,-1,0|1)$ $(2,2,2,1|1)$ $(3,1,-1,0|1)$ $(3,2,-2,1|1)$.

**T_derived** — one row (line 5 is ⊥ and absent; D7 boundary: id $= 5 - 1 = 4$ ✓):

| id | pos | lit | is_last | use | mult |
|---|---|---|---|---|---|
| 4 | 1 | $1$ | 1 | 1 | 2 |

**T_hint** (H8 ramp: line 4 → one copy, line 5 → two copies; H9 boundary: line $= 5$ with $\Delta = 1$ into padding ✓). $\Delta$ and the gap limbs are derived, shown for reading. On unit rows, $\mathtt{s\_u} = \mathtt{hidx} - 1 - \mathtt{hi}$:

| line | h | hidx | pos | lit | is_unit | s_u | seen | last | mult | *Δ* | *R_ord* | *R_gap* |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 0 | 1 | 1 | $1$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 (order) | — |
| 4 | 0 | 1 | 2 | $2$ | 1 | 0 | 1 | 1 | 1 | 1 | 0 (`hi`) | 3 |
| 5 | 4 | 1 | 1 | $1$ | 1 | 0 | 1 | 1 | 2 | 0 | 0 (`hi`) | 0 |
| 5 | 2 | 2 | 1 | $-1$ | 0 | 1 | 0 | 0 | 0 | 0 | 0 (order) | — |
| 5 | 2 | 2 | 2 | $2$ | 1 | 1 | 1 | 1 | 1 | 1 | 0 (`hi`) | 2 |
| *pad ×3* | 0 | 1 | 1,2,3 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | gated | gated |

Gaps $\mathtt{line} - 1 - \mathtt{h}$ are $3, 0, 2$, all with $\mathtt{hi} = 0$; e.g. the last unit row has $\mathtt{s\_u} = 2 - 1 - 0 = 1$ and $\mathtt{R\_gap} = 5 - 1 - 2 - 2^{b}\cdot 0 = 2$. (Every unit row here is also its copy's last row; that is a coincidence of the example, not a requirement.)

**T_conflict** (C1 ramp: line 4 copy then line 5 copy; C8 boundary: line $= 5$ ✓):

| line | h | pos | lit | s_u | last | hi |
|---|---|---|---|---|---|---|
| 4 | 1 | 1 | $1$ | 0 | 0 | · |
| 4 | 1 | 2 | $-2$ | 1 | 1 | 0 |
| 5 | 3 | 1 | $-1$ | 1 | 0 | · |
| 5 | 3 | 2 | $-2$ | 2 | 1 | 0 |

**Bus balances, checkable by eye:**

- **COPY.** Provided — T_input: all eight tuples ×1; T_derived: $(4,1,1,1)$ ×1. Consumed — hint $(4,0)$: $(0,1,1,0), (0,2,2,1)$; conflict $(4,1)$: $(1,1,1,0), (1,2,-2,1)$; hint $(5,4)$: $(4,1,1,1)$ — a one-row copy, closed because its only row has `last` = 1 and so does the provider's; hint $(5,2)$: $(2,1,-1,0), (2,2,2,1)$; conflict $(5,3)$: $(3,1,-1,0), (3,2,-2,1)$ ✓.
- **MEM.** Provided — T_derived $(4,0,1)$ ×2; T_hint unit rows $(4,1,-2)$ ×1, $(5,1,-1)$ ×2, $(5,2,-2)$ ×1. Consumed — hint $(4,0)$: $(4,0,1)$; conflict 4: $(4,0,1), (4,1,-2)$; hint $(5,2)$: $(5,1,-1)$; conflict 5: $(5,1,-1), (5,2,-2)$ ✓.
- **RANGE.** T_hint R_ord: five lookups of $0$ (two order checks, three `hi` limbs). T_hint R_gap: $3, 0, 2$. T_conflict: `hi` $0, 0$; `lo` $2, 1$. So $\mathtt{mult}[0] = 8$, $\mathtt{mult}[1] = 1$, $\mathtt{mult}[2] = 2$, $\mathtt{mult}[3] = 1$; 12 lookups total ✓.

## 6. Soundness, compactly

Suppose all constraints and bus balances hold and, toward contradiction, $\sigma \models F$. Ids are consecutive (D1/H8/C1 from public anchors) and every citation satisfies $\mathtt{h} < \mathtt{line}$ as integers (RANGE limb lookups on T_hint's unit row and T_conflict's last row + P1; H4 guarantees every hint copy has the unit row that hosts its check), so induct on line id $j$: assume $\sigma$ satisfies every clause of id $< j$. H8 gives line $j$ exactly the hint copies $\mathtt{hidx} = 1 \dots k_j$, one each; H4 gives each copy exactly one unit row; C1/C8 give exactly one conflict copy. Each copy is a complete exact replica of its cited earlier clause (COPY with the end-of-clause flag in the tuple, §4). Suppose $\sigma$ falsifies $C_j$ — every T_derived row of id $j$ holds a $\sigma$-false literal. Inner induction on unit index $i$: hint $i$'s non-unit literals certify (MEM) into base rows with $\mathtt{s\_u} < i$ (R_ord + P2) — clause literals of $C_j$ at $s_u = 0$, or the unit provides of copies at indices $< i$, all $\sigma$-false (outer hypothesis; inner IH). Since $\sigma \models D_{h_i}$, its remaining literal $u_i$ is $\sigma$-true, so the unit row's MEM provide $(j, i, \lnot u_i)$ carries a $\sigma$-false literal — closing the inner induction. So every MEM provider of line $j$ is $\sigma$-false; the conflict copy's literals all certify (any index) — $\sigma$ falsifies $D_{h_k}$, contradiction. Hence $\sigma \models C_j$ for all $j$. In the final shard, D7 stops T_derived at $\mathtt{id\_end} - 1$: line $\mathtt{id\_end}$ has no clause literals, i.e. is $\bot$, and $\sigma \models \bot$ is absurd. $F$ is UNSAT.

Not required: that flagged units are genuinely non-falsified; that the ramp order equals the solver's propagation order; any knowledge of chain lengths or clause widths (neither is stored anywhere); that `use` is constant per clause (implied by balance, §4). The only probabilistic step is LogUp itself: error $O(\text{total tuples}/p^3)$ — concretely $N(W+2)/p^3 \approx 2^{-151}$ at $N \approx 2^{38}$ tuples over all shards (§1) — negligible against the 140-bit per-proof budget (§1), and the term that caps the design at about 150 bits.

Completeness: a §0-normalized proof fills every column mechanically — hint copies laid out line-major in propagation order, `last` on each copy's final row, `mult` on each unit row set to its citation count, unit-row `s_u` set to $\mathtt{hidx} - 1 - \lfloor (\mathtt{line}-1-\mathtt{h}) / 2^{b} \rfloor$; at most $2^{b}$ units per chain (§0.5) keeps R_ord in-table on non-unit rows, and $n + L < 2^{32} \leq 2^{2b}$ keeps both limbs in-table on unit rows (`hi` $< 2^{12}$).

## 7. Plonky3 compilation (verified against the pinned rev)

**Pinned set.** "Verified" in this section means against exactly this set; the soundness note is tied to it, and nothing upgrades implicitly.

- Plonky3 `=0.9.0-rc.2`: every `p3-*` requirement exact (a bare `"0.9.0-rc.2"` is a caret requirement and would admit `0.9.x`), `lrup/Cargo.lock` committed, build and test with `--locked`.
- `p3-batch-stark`: the vendored fork (`lrup/vendor/p3-batch-stark/FORK.md`), based on crates.io 0.9.0-rc.2 — sha256 `d07e21283453e50263631faf8376c1c402501b376110ab7ebb7b32489e9aaf1f`, upstream git `fe5e46d7`.
- Toolchain 1.95.0 (`lrup/rust-toolchain.toml`).
- Plonky3-recursion: submodule `recursion-zk/Plonky3-recursion` at `fba1d26` (upstream base `3a69ba61` plus the fork patches in its `FORK.md`), on the fork `The-Ashwin-Karthikeyan/Plonky3-recursion`.
- `lrup/scripts/check-pins.sh` (run by `.github/workflows/pins.yml`) fails on any drift in the p3 versions or the submodule commit.

**Round structure.** One `prove_batch`: commit all main traces (one mixed-height MMCS tree; preprocessed traces are committed at setup) → squeeze one $(\alpha, \beta)$ → framework generates permutation traces (one shared accumulator + fraction columns per table; same-bus interactions pack greedily up to the degree budget, never across buses — `p3-lookup` `pack_same_bus_with_degree`, called by `p3-batch-stark`'s `CommonData` at the largest degree that keeps the quotient chunk count, 3 here) → quotient + FRI. One terminal per AIR; the verifier checks the terminals sum to zero (sharded: §9).

**Instances.** Five AIRs: `InputAir` (struct carries the CNF — the preprocessed trace *is* the formula), `DerivedAir`, `HintAir`, `ConflictAir`, `RangeAir`. Publics per §1; `id_start`/`id_end`/`is_final` are *publics, not struct fields*, so one circuit serves every proof.

**Interactions read the current row only.** p3-lookup evaluates interaction expressions over a two-row window that wraps at the last row (`logup.rs`, `(i + 1) % height`), so a next-row read inside a tuple or multiplicity would be evaluated against row 0 on the last row. The AIR keeps every next-row read ($\Delta$, ramps) inside transition constraints, which the framework masks on the last row. This is why T_hint's copy-boundary indicator can be the expression $\Delta$ but T_conflict's `last` and T_derived's `is_last` are columns (see §10).

**Config (proven-140 point; `lrup-backend-p3/src/config.rs`).** `Val = Goldilocks`; `Challenge = CubicTrinomialExtensionField<Goldilocks>` ($x^3 - x - 1$; `p3-goldilocks` implements `CubicTrinomialExtendable`). Hash: `Poseidon2Goldilocks<12>` (width 12, S-box $x^7$, $R_F = 8$ full and $R_P = 22$ partial rounds, `p3-goldilocks`' reference round constants `default_goldilocks_poseidon2_12()`: the Grain-LFSR constants of Poseidon2's `generate_constants.py`, shared with the recursion library and identical on every platform; a known-answer test in `config.rs` pins them); leaves `PaddingFreeSponge<_, 12, 6, 6>` (rate 6, capacity 6, 6-element digests); nodes `TruncatedPermutation<_, 2, 6, 12>`; binary (`N = 2`) `MerkleTreeMmcs` with 6-element digests and cap height 0, FRI codewords through `ExtensionMmcs`. Fiat–Shamir: `DuplexChallenger<_, _, 12, 6>`. FRI: `log_blowup: 1`, `max_log_arity: 3`, `num_queries: 285`, `batch_proof_of_work_bits: 0`, `commit_proof_of_work_bits: 0`, `query_proof_of_work_bits: 22`, `log_final_poly_len: 0` — FRI folds to a constant. `StarkConfig::new` leaves `lookup_proof_of_work_bits` and `ood_proof_of_work_bits` at 0. *(See the note in §1 on the ZK configuration.)*

**One root per commitment.** Every commitment a certificate carries (main, permutation, quotient, ZK random, each FRI commit-phase commitment, in every shard) must have exactly one Merkle root, and the verifier rejects any other count before the STARK verifier runs (`lrup-backend-p3/src/caps.rs`): the challenger absorbs a cap's roots with no length prefix (0.9.0-rc.2's `DuplexChallenger`), so extra roots would let the prover move message boundaries in the transcript after seeing challenges. In 0.9.0-rc.2 `MerkleTreeMmcs` rejects a cap whose root count differs from what the dimensions and cap height fix (`check_cap_size`, on `verify_batch` and on the pruned `verify_multi_batch` path FRI uses). That covers every commitment `caps.rs` checks — main, permutation, quotient and ZK random as rounds of the PCS opening, every FRI commit-phase commitment in `verify_fri` — so rc.2 rejects every wrong count on its own (the call chain is in the `caps.rs` module doc). It does so only at query time, after the transcript has absorbed the commitment (and, sharded, after a padded main cap has entered the shard binding, the binding tree and the cross-shard transcript), so `caps.rs` is the check that rejects before anything is absorbed.

**Degree audit** (`cargo test --release -p lrup-backend-p3 --test audit4_degree -- --nocapture`). p3 counts the row selector in a constraint's degree: `is_first_row` and `is_last_row` are degree 1, `is_transition` degree 0. The degree-3 base constraints are therefore H4's gated recurrence and H8's $\mathtt{last}\cdot(1-\Delta)\cdot(\mathtt{hidx}'-\mathtt{hidx}-1)$ (both under `is_transition`), plus the six degree-2 bodies under `is_last_row`: the last-row halves of D6 and D7 on T_derived, of H9 (two) on T_hint, and of C7 and C8 on T_conflict (the tool reports T_derived #12, #14; T_hint #13, #21, #25, #26; T_conflict #12, #14). Everything else is degree ≤ 2 with its selector. All bus multiplicities degree ≤ 2 with degree-1 tuples; fraction pins degree ≤ 3 at two-term packing. So T_derived, T_hint and T_conflict have maximum degree 3 and T_input and T_range degree 2 (LogUp only): 2 quotient chunks per table non-ZK ($\log_2$ = 1, so `log_blowup = 1` suffices), 4 under ZK.

**Memory.** Peak scales with T_hint's base-equivalent width, 23 per row (§2).

**Pad-fill contracts** (§3 per table) are applied in `lrup-backend-p3/src/matrix.rs` when the main traces are built at their padded heights, after exact-height generation in `lrup-trace`; mutations for negative tests apply pre-padding. Trace-gen notes: hint copies must be emitted line-major, in propagation order within each line (a streaming pass, not a sort); T_input's preprocessed pad rows are `(0, 0, 0, 0)`; the unit row's `s_u` is computed from the copy's gap, not left as don't-care.

## 8. Negative tests

Positive controls: the §5 example; one mid-size real LRAT. Mutations (each targets one mechanism):

1. **Prefix copy** — drop a hint copy's last literal and set `last` on the new final row. *(Rejected by COPY imbalance — no provider row $(h, j, \cdot, 1)$ with $j < |C_h|$.)*
2. **Overlong copy** — append a row at $\mathtt{pos} = |C_h| + 1$ and move `last` to it (COPY: the old final row now consumes `last` = 0 against a provider `is_last` = 1, and the new row has no provider).
3. **Forward unit reference** — $\mathtt{s\_u} \geq \mathtt{hidx}$ on a non-unit row with all other bookkeeping patched (R_ord).
4. **Duplicate unit index** — mutate `line`/`hidx` so two copies of one line carry the same `hidx` (H8 arithmetic over $\Delta$).
5. **Missing conflict copy** — delete a line's conflict rows, patch MEM/RANGE/`use`; rejection from the C1 ramp / C8 end binding.
6. **Truncated final line** — cut T_hint before the final chain's last row (H9: $\Delta = 1$ and `line` = `id_end` at the boundary).
7. **Unit certified on wrong bus** — recast a unit-clause copy's unit literal as a MEM lookup ($\mathtt{is\_unit} = 0$): fails H4's $\mathtt{last}\cdot(\mathtt{seen}-1)$. *(The copy also loses the row hosting its gap check — confirm H4, not RANGE, is what fires.)*
8. **Duplicate line id** — two hint blocks claiming one id (unrepresentable under H8; mutate to confirm).
9. **Self/forward citation** — $\mathtt{h} \geq \mathtt{line}$. *(Two variants. The unpatched hint-side mutation re-aims a copy at the ⊥ id and is caught by COPY, since ⊥ provides nothing. The load-bearing variant is fully patched: a conflict copy re-cites the line's own clause $C_{\mathtt{line}}$ with COPY, MEM, `use` and the in-range RANGE values all rebalanced, so the only remaining violation is the `lo` limb of the gap $-1$ — pinning P1.)*
10. **Non-empty terminal** — forge T_derived rows for id `id_end` in the final shard (D7).
11. **Two units in one copy** — `seen` booleanity via H4.
12. **Chain for an input id** — mutate the row-0 anchor to confirm the suite would catch its absence.
13. **Range-table forgery** — perturb one `mult` bucket ±1 on the honest trace (terminal sum).
14. **Circular unit support** (end-to-end forgery) — two mutually-supporting units; everything balances except one forward R_ord lookup.
15. **Index-0 masquerade** — a unit row's provide re-aimed at $(\mathtt{line}, 0, -\mathtt{lit})$ requires $\mathtt{hidx} = 0$; mutate to confirm.
16. **Non-uniform `use`** — on a multi-literal clause cited twice, set `use` to $(3, 1)$ instead of $(2, 2)$: rejected by COPY imbalance, confirming that no `use`-constancy constraint is needed.
17. **Pad-row provide** — give a T_input pad row $(0, 0, 0, 0)$ a nonzero `use`: rejected by COPY imbalance, because no consumer can ever balance it — every active consumer row has $\mathtt{pos} \geq 1$ by the H2/C3 ramp. Confirms T_input needs no `is_real`.
18. **Out-of-range `hi` on a unit row** — set a mid-copy unit row's $\mathtt{s\_u} = \mathtt{hidx}$ (so $\mathtt{hi} = -1$, and R_gap's value becomes $\mathtt{gap} + 2^{b}$). Both limbs leave $[0, 2^{b})$ — by P1, no choice of unit-row `s_u` moves the excess into only one limb — so RANGE rejects.

## 9. Sharding

Shards are contiguous line ranges; segments and copies are atomic (D6/H9/C7 pin boundaries — T_hint shard boundaries fall on $\Delta = 1$ rows, so chains never straddle shards). COPY/MEM/RANGE are location-blind and only aggregate balance matters across shards. All shards share one $(\alpha, \beta)$: commit every shard's main traces, bind all roots, squeeze once, then prove shards independently. The aggregator checks: every shard verifies under the shared challenges; all terminals sum to zero; id ranges are contiguous from $n$; exactly one `is_final`, last; T_input appears exactly once (or partitions $[0, n)$ exactly); no shard contains only the terminal line. The padding-zeroing of `use`/`mult` (D5) and of `mult` (H6) is what keeps a shard's pad id $\mathtt{id\_end}+1$ — the next shard's `id_start` — from injecting COPY or MEM tuples into its neighbour; it must not be "optimized away" on monolithic grounds. `use`-constancy is unnecessary across shards: each clause has exactly one provider shard and every copy, wherever it lives, is complete.

**The shared draw** (tree-shaped so that a 2-to-1 aggregation tree can recompute it). Shards $1 \dots K$:

1. $\mathit{binding}_i$ is the shard's transcript prefix — shape (instance count, trace / public / preprocessed widths, lookup and PoW parameters), per-instance `degree_bits`, main commitment, publics, preprocessed commitment — and $\mathrm{encode}$ is the fork's canonical encoding (`ShardBinding::to_field_elements`): tagged `SBND` v1, every list length-prefixed, every integer a canonical field element. It is injective and prefix-free.
2. $d_i = \mathit{binding\_digest}_i = H(\mathrm{encode}(\mathit{binding}_i))$, $H$ the Poseidon2 W12 padding-free sponge of §7 (`PaddingFreeSponge<_, 12, 6, 6>`). Prefix-freeness is what makes a padding-free sponge collision-resistant on encodings.
3. $B$ is the RFC 6962-style left-balanced Merkle root of the digests: $\mathrm{MTH}(d_1) = d_1$; for $K > 1$, $\mathrm{MTH}(d_{1..K}) = C(\mathrm{MTH}(d_{1..k}), \mathrm{MTH}(d_{k+1..K}))$ with $k$ the largest power of two $< K$ and $C$ the 2-to-1 truncated-permutation compression of §7 (`TruncatedPermutation<_, 2, 6, 12>`). No leaf or node prefixes: $K$, absorbed below, fixes the tree shape, so every node's role is fixed by its position and another leaf list with the same $K$ and $B$ is a collision in $H$ or $C$. The recursion aggregation tree must compute exactly this shape and this $C$.
4. Cross-shard transcript, protocol `p3-batch-stark/SHRD` v1, instance label the bus count then each bus's name and width in sorted-name order: absorb $K$ (one canonical base element, $K \geq 1$), absorb $B$ (6 elements), lookup grind (`lookup_proof_of_work_bits`, 0 here), squeeze $\alpha$, squeeze $\beta$.
5. Each shard's transcript (upstream's batch transcript with its own domain separator) replays $\mathit{binding}_i$ and then **absorbs** $(\alpha, \beta)$ — 3 base elements each — in place of grinding and sampling them, and continues as upstream from the permutation commitment. A shard proof carries no lookup grind witness.

**Soundness of the draw.** The pair is squeezed after $K$ and $B$ are absorbed; $B$ fixes every $\mathit{binding\_digest}_i$ in order ($C$ collision-resistant), each digest fixes its binding ($H$ collision-resistant on the prefix-free encoding), and each binding holds its shard's main commitment. So $(\alpha, \beta)$ is squeezed after every shard's main commitment is fixed, and no trace can adapt to it. Absorbing the pair chains each shard's constraint challenge, $\zeta$ and opening argument to the whole set. Shard and standalone transcripts have different domain separators, so neither proof verifies as the other. The one LogUp round, and its error (§6), is over all shards' tuples together.

**Certificate format.** The sharded certificate carries the magic `LRUPSHD2`; `LRUPSHD1` is not accepted.

**Implementation.** `lrup-backend-p3/src/sharded.rs` over a vendored fork of `p3-batch-stark` 0.9.0-rc.2 (`lrup/vendor/p3-batch-stark/FORK.md`); the transcripts are the fork's, $H$, $C$ and the tree are the backend's. The aggregator rules on contiguity, `is_final`, and T_input hold by construction: the verifier derives every shard's `id_start`, `is_final` (last only) and T_input placement (shard 0 only) from the shards' `id_end`s. One addition to the above: bus offsets must be assigned by bus name across all shards, not by first appearance within a batch (upstream's rule), because shards without T_input would otherwise shift them. For the same reason, no local buses are allowed. The LogUp multiplicity bound $\sum_i w_i h_i < p$ is checked over all shards together.

## 10. Considered and rejected

- **Per-copy unit literal `u` in place of `seen`** (with $\mathtt{is\_unit}\cdot(\mathtt{lit} - u) = 0$, provide $(\mathtt{line}, \mathtt{hidx}, -u)$). Sound — soundness needs only *at most* one distinct unit literal per copy — and it would ungate H4 and retire H7. But it is column-neutral and gives up *exactly one* unit row per copy, which the `hi`-in-`s_u` fold depends on. Net loss of one column.
- **Folding T_conflict into T_hint as a final zero-unit copy.** Removes a table and makes §0.3 optional, but conflict rows would pay T_hint's wider row and the order lookup, and a zero-unit copy has no row to host `hi`. Net loss in committed area.
- **$\Delta$-style substitution for flags read by interactions** (T_derived `is_last` $= \mathtt{id}' - \mathtt{id}$, T_conflict `last` $= \mathtt{line}' - \mathtt{line}$). The interaction window wraps on the last row, so the flag would read garbage there whenever the table has no padding; fixing that needs a guaranteed pad row. Revisit only with a reserved-pad-row policy.
- **Merging the R_ord and R_gap lookups into one degree-2 tuple.** Degree-2 tuples push the two-term pin to degree 4, breaking packing; two degree-1 lookups in one fraction column are strictly cheaper.
