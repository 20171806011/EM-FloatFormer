# Provenance, verification and boundaries

## Relative to earlier models

* [Spectral one-read model, 6c868d6](https://github.com/20171806011/EM-FloatFormer/blob/6c868d6c4346e3bbe9de6ea2762f91e8d58c1e51/research/causal-spectral-memory/THEOREM.md): the same rank-one, late-square-loss timing, full-support input stream and all-stop worst conditional excess. Its [analytic proof](https://github.com/20171806011/EM-FloatFormer/blob/6c868d6c4346e3bbe9de6ea2762f91e8d58c1e51/research/causal-spectral-memory/ANALYTIC.md) uses a common block derivative bound strictly smaller than 1. This is exactly the hypothesis removed here. The [smooth example](https://github.com/20171806011/EM-FloatFormer/blob/6c868d6c4346e3bbe9de6ea2762f91e8d58c1e51/research/causal-spectral-memory/SMOOTH.md) instead drops analyticity, retains strict contraction and hides counters in narrow pulses. Its adversarial marking argument motivates ours. Here analytic signals are visible immediately at every point; the empty test already realizes the full distance. A common-date **real offset** pack, varying the lengths of loading and drift prefixes, gives the extra $1/\eta$ factor in the rate-dependent count. The aligned timestamp construction gives the matching upper order. No general novelty claim is made for counting by an adversarial path.
* [Unary irrational rotation, e2cefeb](https://github.com/20171806011/EM-FloatFormer/blob/e2cefeb219c4fd0fea5b4e32a0f34bfaf1e03e74/research/autonomous-rotation-memory/README.md) considers a given initial phase and a fixed horizon. [Record-sequence comparison, 54e2b53](https://github.com/20171806011/EM-FloatFormer/blob/54e2b53b37527dc525ca8c99aa3e7f2dfc479555/research/causal-rotation-round4/MODEL.md) and [partial public phases, 291275c](https://github.com/20171806011/EM-FloatFormer/blob/291275cd0a46083406a007974639ba32011b1bc1/research/causal-rotation-partial-clock/README.md) use additive real inputs, a known terminal date and bounded coordinate noise. Our system is a compact interval with four discrete inputs, forgetting at every step, no rotation, no Diophantine restriction and no final date. The public clock depends only on the number of writes; it is neither a random source nor a channel carrying any input data.

This is a bounded analytic family, not a classification of nonexpansive systems. There is no stochastic encoder, distribution-averaged solution, physical energy claim, measured device or two-read extension. Parameter $p$ is an integer; $\eta$ is real. The stated comparison constants are uniform in $\eta,\delta$ for each $p$. The rates count names up to constant factors. Exact finite optima are not inferred from the implementations.

## Reproduction

Python 3.12.16, standard library only:

```sh
bash verify.sh --cpu
```

For the formal replay use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and the prepared [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Set `M2_TOOLS` to the absolute parent of `lean-4.36.0-linux` and `mathlib4` with built dependencies, or provide absolute `PATH` and `LEAN_PATH` entries. No downloads.

```sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh --fresh
```

The normal run checks `SHA256SUMS` and byte-identical regeneration of `EXACT.json`, copies only the project Lean sources to a fresh temporary directory, compiles with `--trust=0 -DwarningAsError=true`, checks the dependencies of every named theorem against `propext`, `Classical.choice` and `Quot.sound`, replays each module with `leanchecker -v`, and compares `LEAN.txt` byte for byte. The second command also replays all transitive imports of `Replay` in a fresh kernel. The `--emit-lean` option generates a record and skips comparison; it is not the audit command.

## 1. Lean lower bounds: from arbitrary machines to width

The two entry points in [Physical.lean](Physical.lean) are `Marginal.public_obstruction` and `Marginal.autonomous_obstruction`. They quantify over any finite physical name type and any `Test`. It includes arbitrary deterministic next-name and stop-plan functions. The public version may use the length in both. The private condition makes **both** functions independent of length. The input word is represented newest symbol first for recursive cons updates. The policy does not have access to that list. Only the recurrence determining its name does.

A `Test` supplies the actual state of each word, positivity, upper bound 1, the exact inverse-age relation $y(w)x(w)^p=1$, and the loss inequality on **every word**. These are the experiment's defining law and success requirement, not a geometric separation or preexisting count bound. The inverse age is computed from the four letters in [Words.lean](Words.lean). A stopping plan grants a unit vector and arbitrary answer pairs for both signs; every admissible finite post-read code yields such a plan by composing its write and answer maps. This last reduction to unrestricted answers and identifying the unique positive roots with the physical maps are written steps. No finite post-read bottleneck is used to obtain the lower bounds.

| Source | Named theorems | Formal content |
|---|---:|---|
| `Signal.lean` | 8 | Unit command, exact chord and comparison, common-plan separation for arbitrary answers, one-label obstruction and center risk. |
| `Words.lean` | 8 | Inverse-age dynamics and common-date reachable loading grids, including packed offsets. |
| `Marks.lean` | 5 | Real-offset path, reservoir, disjoint marks at each date, finite summation to width. |
| `Controller.lean` | 4 | Power and inverse-age discrepancy, actual name and stopping-plan comparisons. |
| `Public.lean` | 5 | Letterwise reachability, age-band bound, construction of the marking game, width estimate and baseline pack. |
| `Stationary.lean` | 6 | Repeated input, periodic recurrences, finite contradiction and stationary width. |
| `Uniform.lean` | 4 | Algebraic combination of both terms including $\eta\le\delta$ and $\eta=0$. |
| `Physical.lean` | 5 | Physical bias, direct averaging over both truth bits, noisy sign and late question, benchmark, both all-word lower bounds. |

These **45** named theorems include the full lower-bound chain for the stated real parameter range. In the internal normalized stopping plan, answer coordinates are multiplied by 4 before storage and divided by 4 for the actual squared loss.

## 2. Lean upper lemmas and written constructions

* [Auto.lean](Auto.lean), **4**: neutral discrepancy budget, rounding invariant, neutral and loading transitions. These lemmas take the listed rounding, monotonicity or contraction hypotheses. The shell grid construction, derivative facts and name count are written.
* [Calendar.lean](Calendar.lean), **8**: safety under advancement, inverse-age comparison, cell approximation and discarding of future speed increments, overflow, lower age bound, double-width parent estimate and addition of the error allowances. These are exact real inequalities, using integer powers in place of roots. They do not construct all real dyadic cells or a time-indexed finite machine inside Lean.

Total **57**; `Replay.lean` imports the three branches. Analyticity, reachable-closure and metric arguments, uniform polynomial forgetting, alignment, maximal-cell promotion, calendar ranking, geometric summation and the assembly of the two constructive policies are written in [MODEL.md](MODEL.md) and [UPPER.md](UPPER.md). The upper bounds are not presented as end-to-end Lean synthesis.

## 3. Exact CPU checks, independent of the formal proof

[oracle.py](oracle.py) reads neither Lean sources nor saved records. It uses integers and rational fractions. The controller checks establish **inductive invariants**, not success only along sampled histories.

* **867** physical comparisons recompute both truth bits, read probabilities and late losses, including nonodd answer pairs.
* **164,784** stationary transitions over 12 machines: $(p,J)=(2,3),(2,4),(3,2),(5,2)$ and $\eta=0,1/7,1$. The grid step parameter is $\tau=2^{-J}=\delta$. For **every** grid label, even unreachable ones, both endpoints of $[\widehat x-\tau,\widehat x]$ are mapped in the rational coordinate $z=x^p$. Every one of the four transitions lands inside the next label's interval. The initial state is a grid endpoint. This proves all-word closure at the tested parameters.
* **1,635,528** public transitions over **408,882** distinct (public phase, physical label) pairs for six $p=2$ machines. For $\delta=1/2$ test $\eta=0,1/8,1/2,1$; for $\delta=1/4$ test $\eta=0,1/8$. This is a separately compiled finite-period controller: its calendar phase is the integer date modulo $(8/\delta)^2$, not stored as part of a physical name. The cost is the maximum count at one phase, not the number of dated pairs. At the last phase the unmodified update wraps to the first, and that edge is tested too.
* The calendar generator uses dyadic endpoints in units of $1/1024$ at these parameters. A **separate** verifier uses no calendar approximation bound. For each reachable dated label it takes $U=\widehat x^2$ and finds a conservative lower endpoint $L$ in multiples of $2^{-20}$ by rounding down in forward propagation (overflow may start at zero). The finite descending propagation terminates. It then checks by direct cross-multiplication that $z=1$ is in the root interval, each interval maps into the indicated next interval under **every** letter, and $\sqrt U-\sqrt L\le\delta$. The last comparison uses $(\max(0,U+L-\delta^2))^2\le4UL$. Monotonicity in $z$ proves closure for all lengths, including wraparound. No controller stores this verification interval.
* These concrete graph sizes, closure tests and physical examples are CPU results. They are not proof by extrapolation to other parameters. The general estimates come from the lower-bound chain and constructive arguments, not the number of examples in [EXACT.json](EXACT.json).
