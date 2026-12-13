# Audit map and reproducibility

This directory is self-contained apart from the specified tools. It counts **148 named Lean theorems: 91 new here and 57 reused verbatim**, not 148 new results. The two main statements are [`Marginal.cyclic_obstruction`](Cycle.lean) and [`Marginal.cyclic_realization`](Frontier.lean). Both deal with integer $P\ge1,p\ge2$, real $0\le\eta\le1$ and $0<\delta<1$. The lower theorem also permits $\delta\ge1$. Neither proof assumes the result of running a numerical program.

## Reproduce

Use Python 3.12 (tested 3.12.16), standard library only. From this directory:

```sh
bash verify.sh --cpu
```

For Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, use a built [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its dependencies. Set `M2_TOOLS` to the absolute parent of `lean-4.36.0-linux` and `mathlib4`, or supply absolute `PATH` and `LEAN_PATH` entries. No network calls or package installation.

```sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh --fresh
```

Normal verification checks the SHA-256 manifest, byte-identical regeneration of [EXACT.json](EXACT.json), and clean copies of only the project Lean sources in a temporary directory. Each module is elaborated with `--trust=0 -DwarningAsError=true`, each named theorem's axiom list is checked against `propext`, `Classical.choice` and `Quot.sound`, and every module is replayed with `leanchecker -v`. The record must match [LEAN.txt](LEAN.txt) byte for byte. The second command also runs `leanchecker --fresh -v Replay` on all transitive imports. That additional replay was run to completion. `--emit-lean` is for generating the Lean record only, not the audit command.

## What the formal statements prove

### Lower: arbitrary controllers

[Cycle.lean](Cycle.lean) defines `RingMachine` with an explicit finite phase type, initial private name, transition and stop-plan functions on phase and private name. The sole external counter is the number of processed letters modulo $P$. Input lists are newest-first so cons means one new write. The machine cannot inspect a list. A `RingTest` supplies the actual positive word state at most 1, the law $y(w)x(w)^p=1$ for the deterministic inverse-age recursion and the raw expected-loss inequality at **every** word. These are not geometric packing hypotheses. The roots are unique. The lift stores the phase alongside the name and identifies its stop plans on every word. The public relaxation uses the same private alphabet.

A stop plan includes a unit command and two arbitrary pairs of reports, in units of $1/4$. The finite post-read writer followed by its two answers induces such pairs by composition. This elementary interpretation is written; the lower theorem directly permits the stronger model of arbitrary pairs. `actualLoss` explicitly averages over both independent signs, noisy observation and late question. The uniform lower bound is reached through the earlier common-date pack, real-offset marking, speed-uniform constants and stationary repetition arguments. The controller-to-width implication is formal; it does not take a preexisting count inequality as a parameter.

### Upper: finite realization, not just local inequalities

[Frontier.lean](Frontier.lean) proves existence of a type $M$, a `Fintype` instance, and a successful `RingTest` with the stated cardinality upper bound. `twoPost` asserts that every phase and code uses the same two sign answer pairs. Passing just the sign to a two-label final table realizes these pairs; this interpretation does not require retaining the old name, epoch, action or phase. The proof constructs valid chart records and proves same-phase injectivity, initial coverage, **one common successor for every truth covered by a given record and input**, and error control. The chart compiler chooses a single transition and stopping plan per table entry, and proves the resulting name and physical risk invariant on all input words. This is a mathematical existence proof, using classical choice over static tables, not extraction of an efficient computable implementation for arbitrary real parameters.

New modules and named theorem counts:

| Module | Count | Formal content |
|:--|--:|:--|
| `Cycle` | 4 | Cyclic phase, exact product lift and combined obstruction. |
| `Roots` | 12 | Existence of positive inverse roots by the intermediate value theorem, identities, monotonicity and physical word dynamics. |
| `Drive` | 11 | Neutral contraction reserve, rounded-speed error, invariant guard and algebraic loading contraction. |
| `Compile` | 3 | Phase decoder, common update table and all-word chart-to-risk compilation. |
| `Gears` | 11 | Period-compatible extra increment and budgets including the zero-gap endpoint. |
| `Alignment` | 9 | Integer alignment, wraparound, maximal safe cells and containment-preserving promotion. |
| `Packing` | 3 | Disjointness, failed-parent lower width and gap in output coordinates. |
| `Index` | 6 | Finite rank bounds and per-lane injection. |
| `Grid` | 2 | Truncated inverse-power grid, cardinal bound and per-anchor rounding reserve. |
| `State` | 6 | Record bounds, phase-wise code injectivity and one-sided tracking. |
| `Renew` | 9 | Re-anchoring, change of lane, overflow and restart, uniformly over all covered truths. |
| `Ride` | 12 | Neutral, loading and wrap transitions; initial state; complete realization. |
| `Frontier` | 3 | Alphabet counts, explicit uniform constant and quantified existence. |

The ten files `Signal`, `Words`, `Marks`, `Controller`, `Public`, `Stationary`, `Uniform`, `Physical`, `Auto` and `Calendar` are byte-for-byte the earlier [marginal-memory foundation](https://github.com/20171806011/EM-FloatFormer/tree/2c85e822d3a56c36265c9af18972fe38d59b597d/research/causal-marginal-memory). The first eight contain the earlier 45-theorem lower chain. The last two contain 12 earlier local upper lemmas, of which this proof uses the neutral multiplier and age/cell estimates; the rest are retained intact for provenance. `Replay.lean` is an import root.

**Written only:** the analytical interpretation of the algebraic maps, geometric baseline, elementary minimization and bit/asymptotic corollaries, and the interpretation of sign-indexed answers as a post-read writer and table. In contrast to the earlier package, the upper existence and its cardinality bound in the phase model are not left to a written grid-count argument. Taking $P=1$ or letting an absolute clock emulate a sufficiently large $P$ also backs both earlier endpoint orders, without editing that earlier work.

## Independent exact graph audit

[oracle.py](oracle.py) neither loads Lean nor reads the saved answers. Its compiler is for $p=2$ only. Set $e=1/r$ (the script's `e` is not the modeled increment), $\delta=32/e$, and use the following ten rational instances:

| $e$ | $P$ | $\eta$ |
|:--|:--|:--|
| 64 | 1, 3, 17, 67 | 0 |
| 64 | 1 | 1 |
| 64 | 3 | 7/10 |
| 64 | 5 | 5/13 |
| 64 | 7 | 7/8 |
| 128 | 11 | 3/20 |
| 128 | 23 | 1/128 |

The script enumerates all declared legal phase-record pairs, including unreachable ones. In units of $1/D$ with $D=2^{22}\lceil P/\eta\rceil$ for positive gap and $2^{22}$ otherwise, caps and all relevant widths have integer ticks. A live noncapped cell has width at least $r/(8\cdot2^{3/2})>r/32$ by the failed-parent inequality and $s\ge1/2$; the generator goes below this. A cap is also enumerated directly. At fixed width it starts at the first safe aligned endpoint with $s+w\ge1$ and stops at the age cap or where even the most left-shifted parent would be safe. Actual parent tests, speed guards and code collision checks follow. The separate high-grid range includes all $0\le k\le\lfloor N/P\rfloor$. Per-phase peak and reachability counts describe this implementation, not the optimal size.

The invariant verifier checks the actual state coordinate $z=x^2$. In it each input is an increasing rational fractional-linear map. The center square $U$ is rational. The lower endpoint is $\max(0,\sqrt V-T)^2$ with rational $V,T$, or zero for overflow. The verifier checks **directly**, not via the proof's reserve lemmas, that the interval is nonempty, every $x$ in it lies within $\delta$ below the center, and both image endpoints lie inside the next interval. Upper comparisons are rational. After positive-denominator cross multiplication the lower comparison has sign

$$
A+B\sqrt C+(D'+H\sqrt C)\sqrt K.
$$

The script checks signs of the two groups first; only opposite signs require squaring and reducing to one radical. It handles zero radicands and exact ties. Closing the lower endpoint at zero can only strengthen the test. The root contains $z=1$. Monotonicity and graph closure prove the bounds for arbitrary lengths on these instances, including cycles. The single-read consequence uses the separately proved chord identity.

Results: **222,024** legal phase-record pairs, **888,096** directed letter edges, **163,312** wrap edges. The reachable subgraphs contain **157,040** pairs, **105,248** wrap edges, **39** grid-to-young and **272** young-to-late neutral transitions. The nondividing example $P=3,\eta=7/10$ has $\beta=3/5$ and actually reaches both changes of mode. Each table hash includes the initial code and the phase, code, center square and four successor codes in enumeration order. Counts and hashes are CPU results, not Lean claims. The general theorem allows irrational $\eta$ and arbitrary integer $p\ge2$; no numerical extrapolation is needed.

## Scope relative to related clock results

The earlier [marginal endpoint comparison](https://github.com/20171806011/EM-FloatFormer/blob/2c85e822d3a56c36265c9af18972fe38d59b597d/research/causal-marginal-memory/UPPER.md) allows an absolute calendar or none. Its concrete check of certain period-$N$ dyadic cases did not give a rate for an externally prescribed $P$, a construction for incommensurate $P,\eta$, or this complete realization proof. The [partial-clock rotation model](https://github.com/20171806011/EM-FloatFormer/blob/291275cd0a46083406a007974639ba32011b1bc1/research/causal-rotation-partial-clock/README.md) uses a different fixed-horizon problem with real inputs and late bounded noise. No Diophantine phase condition, known final date, stochastic encoder, hardware timing claim or general classification of nonexpanding systems is part of the result here.
