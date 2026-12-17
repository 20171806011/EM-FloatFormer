# Late parity sensing: a seven-mode three-bit frontier

**What is optimized?** A six-bit binary history is encoded once, *before*
the question and sensor mode arrive. A later adversary names any parity
of the history and one of seven overlapping three-dimensional sensing
menus. Each fresh measurement costs one bit and is independently flipped
with probability $p$. What is the least possible worst-case error, allowing
**any deterministic old encoder** and randomized query-time control?

**Answer.** At three old bits, one probe or two parallel probes give
$1/4+p/2$. Two sequential probes with feedback give $3p/2-p^2$.
The reduction is **$(1/2-p)^2$**, strict at every $0\le p<1/2$. Three
**linear** old bits give only random guessing even with arbitrarily
many probes. Delete *any one* of the seven possible modes and three
linear old bits plus one probe attain $p$. The four-bit, one-probe
linear solution also attains $p$ for all seven modes. The former
separation is not visible in results for single modes, nor even in
all proper subfamilies looked at separately.

The linear sensing menus are not delivered wholesale. One cannot
inspect a three-bit view before picking which parity of it to read.
For any query the **same** locked label and online decision rule
work across all inputs and modes. No old seed, uncounted history or
stochastic old encoder is available.

| Old bits | No probe | One probe | Two parallel | Two with feedback |
|---:|---:|---:|---:|---:|
| 0–2 | 1/2 | 1/2 | 1/2 | 1/2 |
| 3 | 1/2 | $1/4+p/2$ | $1/4+p/2$ | $3p/2-p^2$ |
| 4–5 | 1/2 | $p$ | $p$ | $p$ |
| ≥6 | 0 | 0 | 0 | 0 |

**More than integer bits.** For $p=1/8$ the exact optimum for every
old alphabet budget $K$ is as follows. The full functions of $p$ are
in [PROOF.md](PROOF.md). These are analytic or finite-game values,
not empirical proportions.

| $K$ available labels | One | Parallel pair | Adaptive pair |
|---:|---:|---:|---:|
| 1–7 | 1/2 | 1/2 | 1/2 |
| 8–9 | 5/16 | 5/16 | 11/64 |
| 10 | 5/16 | 1115/4096 | 11/64 |
| 11–12 | 5/16 | 23/88 | 11/64 |
| 13–15 | 3/10 | 23/128 | 5/32 |
| 16–63 | 1/8 | 1/8 | 1/8 |
| ≥64 | 0 | 0 | 0 |

For example, at **20%** tolerated error and **12.5%** sensor noise the
three sensing protocols need respectively **16, 13, 8 old labels**.
A single-bit precision comparison (4, 4, 3 bits) hides the 16-to-13
gain. For $m$ blocks, with one target block named late and probes
confined to it, optimal rates converge to **4, $\log_2(64/5)$, 3
bits/block**, even allowing arbitrary joint old encoding. At zero
noise with zero tolerance the same three label thresholds apply.

## Structural content

1. A general cell theorem for late linear menus and parity tasks reduces
   one-block feasibility to a cover by cells, and gives the asymptotic
   memory rate from the largest feasible cell. A Bayes recursion plus
   duality avoids enumerating controllers. A circuit lemma identifies a
   low-error interval where **no nonlinear old code can beat a linear
   code with one probe**, for arbitrary binary linear menus.
2. Seven particular menus turn the compatibility condition into
   pairwise separation by a quadratic form. All maximal-size cells
   are rigid graphs of a quadratic map plus affine corrections.
   This forces a common eight-point hard task even when the old
   encoder is not prescribed.
3. A two-query noisy parity tree solves the problem. A fair private
   tilt of its second mask makes an incorrect first receipt cost
   exactly half an error in expectation. A matching eight-witness
   lower bound holds **before** seeing the policy or crossover.
4. For non-binary label budgets, small dual certificates and explicit
   cells close the intermediate frontiers. All seven modes are
   required for the nonlinear-versus-linear gap.

## Reproduction

No downloaded inputs, remote inference, physical traces, GPU, or model
weights. Python 3.10+ standard library. For the formal replay use the
official x86-64 Linux Lean 4.36.0 toolchain directly on `PATH` (not
proxy binaries); `verify.py` checks executable digests, works in a
fresh temporary directory and needs no Mathlib.

```sh
sha256sum -c SHA256SUMS
python3 -B oracle.py > replay.json && cmp replay.json results.json
python3 -B verify.py > replay.log && cmp replay.log lean.log
```

The CPU program checks 6,432 partial truth tables, all 512 normalized
linear cache matrices, all origin packets, ten polynomial game
certificates, 1,720,320 noisy affine transport cases, and 1,290,240 history/mode/query/protocol/code/rate
cases at $p=0,1/8,1/2$. The game certificates use coefficient-wise
identities and inequalities over the **whole** crossover interval,
not a finite grid. The 246 general-circuit numerical spot checks do
not replace the written proof.

```python
from controllers import lock, distribution
m = lock(23, 8)                         # no mode or query here
tickets = distribution(m, 8, 4, 4, "adaptive", 1, 6)  # p = 1/(2+6)
```

Draw a tree according to its positive integer tickets, then use its
first mask and the second mask selected by the first noisy receipt.
`controllers.py` contains the sampler weights, not an RNG or a
probabilistic simulation. The measurements are parity sensors, not
access to the full source.

## Verification boundary

- [Plane.lean](Plane.lean) has **78** named theorems. `verify.py` compiles
  with `--trust=0` and warnings as errors, audits all printed axiom
  dependencies (standard Lean principles only), and runs `leanchecker`
  normally and with `--fresh`. See [lean.log](lean.log).
- Formal coverage includes the three-bit encoder dichotomy, support
  obstruction, rigid graphs, fixed late witness, weighted adversarial
  lower counts, constructive noisy attainments per source, pair and
  alias bounds, four-bit linear recovery and the omitted-mode
  construction. No claim that the **entire** paper is formalized.
- Probability normalization, private-random-tape reduction, general
  cell and circuit theorems, arbitrary alphabet and block results are
  written arguments. The intermediate game and packing certificates
  are exact **Python checks**, not Lean results.
- This is a finite synthetic information model. It does not establish
  physical calibration, any property of a real RF/LLM system, a
  general continuous-world theorem, or priority over all prior work.
