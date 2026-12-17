# A closed endpoint doubles the report discrepancy

**四个标签，最优预测误差 1/32。** 同一时刻，若只比较后验差
**严格小于** 1/4 的两段历史，最小最坏报告差是 1/16。把“严格小于”
换成“小于等于”，代价就变成 1/8。跃变发生在边界本身，不是越过
它之后。这里的 1/4 是后验距离；1/16 与 1/8 是下一符号概率的报告差。
证明使用真实可达的有限观测词，不是把二进网格补成连续实数。

## One boundary, fixed source

In passive P4 the binary filter starts at x=1/2. Symbols A,B,L,H
have respective probabilities (1+2x)/8, (3−2x)/8, 1/4, 1/4 and
update x to 0, 1, x/2, (1+x)/2. Predict p(x)=1/8+x/4, the probability
of the next A. Accuracy e bounds the absolute error for every finite
history, including the empty word. A deterministic controller stores
only one of four labels; both transitions and reports may use time.

Minimize the supremum of the absolute difference in reported probabilities
over all *same-length* pairs with |x−x′|≤δ. For **1/32≤e<1/24** the
optimum is

    (1/4−2e)/3      if 0≤δ<1/4,
    3/16−2e         if 1/4≤δ<1/2.

For the strict test |x−x′|<1/4 the first line applies. The second line
strictly exceeds the first throughout this accuracy range. A stationary
construction achieves each bound even across times. The right-hand
range is just the neighborhood after the specified crossing: **no result
at δ=1/2 or beyond** is asserted. No other sensor, action or extra
observation is used. Lower bounds do not assume stationary decoding or
monotone partitions.

## Exact witnesses

Work in posterior units r=4e and convert a report y back by 1/8+y/4.
The [rigidity package](../lv5-passive-rigidity-20261213/README.md)
proves that at one common late time each rank j=0,1,2,3 is used on
*both* actual endpoints x=j/4 and (j+1)/4. In particular, the following
four incidences occur at that time:

| coordinate | rank | illustrative word for the stationary construction |
|---|---:|---|
| 0 | 0 | ALL |
| 1/4 | 0 | BLL |
| 1/2 | 2 | ALH |
| 3/4 | 2 | BLH |

These representative words are written in chronological order. Each
has mass 1/64. A time-dependent controller need not use those ranks at
depth three: the proof instead takes two endpoint histories at the
late time provided by the earlier finite-grid argument, and extends
each by two real arrivals. The resulting ranks are defined in one
shared naming. No convergence of labels or readouts is needed.

For a closed radius of 1/4 the two middle rows may be compared. Their
reports also have to work for the first and last rows. Hence y₂−y₀
is at least 3/4−2r. At baseline e=1/32, BLL and ALH for the stationary
rule report 5/32 and 9/32 respectively. Their true next-A probabilities
are 3/16 and 1/4. It is specifically the **reported** gap that doubles.

For smaller radii, including the strict endpoint, all adjacent rank
pairs are already comparable because they share an endpoint. Thus
three gaps together must span at least 1−2r. The prior all-pair
lower bound applies without any new density or continuity assumption.

To attain these bounds use the closed-quarter-cell rule from the
[base package](../lv5-passive-q-20261213/README.md): start at rank 2,
reset to 0 or 3 on A or B, and map j to floor(j/2) or 2+floor(j/2)
on L or H. For the smaller-radius case use equally spaced reports from
r to 1−r. A separation strictly below 1/4 permits only equal or adjacent
ranks. For the closed endpoint and its right neighborhood use

    r,    1/4+r,    3/4−r,    1−r.

Each report is accurate on its entire closed cell. At distances strictly
below 1/2 ranks differ by at most two, so the largest possible gap is
3/4−2r. Dividing by four gives the claimed probability costs.

## What was checked

[Quarter.lean](Quarter.lean) checks the exact one-boundary result over
rational budgets, radii and reports. Theorems `closed_left`,
`strict_quarter`, `closed_right`, `quarter_jump`, `sharp_at_baseline`
and `conversion` include the boundary conventions and unit conversion.
`Exact` supplies a stationary upper policy comparing even different
lengths, versus a causal lower bound comparing only equal lengths.
Ordered pairs give both directions of each absolute difference. All
12 new theorem reports use propext, Classical.choice and Quot.sound; see
[AXIOMS_Quarter.txt](AXIOMS_Quarter.txt). This is one result with helper
lemmas, not 12 independent discoveries. Ten prior modules (99 named
statements) are read only, pinned by hashes and rebuilt from source.

Written extension to real parameters: the finite lower proof uses exact
coincidences and the pair at exact distance 1/4. Alternatively, round
all posterior-unit reports down on one rational mesh, leave the labels
unchanged and enlarge the accuracy and proposed gap by arbitrarily
small rational slack. Any strict violation persists for a sufficiently
fine mesh because the formulas depend continuously on accuracy within
the given range. Use the diagonal test for the smaller lower bound, or
the closed rational 1/4 test for the larger one. Thus rounding never
changes the comparison at the boundary. The cell argument for the upper
rules works over the reals unchanged. Matrix interpretation is inherited
from the P4 base result. The script is a diagnostic, not a formalization
of the hidden process.

[exact.py](exact.py) computes the hidden joint masses from the integer
transition matrices and checks every word through length five, including
empty (1,365 total). It reproduces both the coordinate recursion and
the conditional symbol probabilities, then checks three accuracy levels
and four comparison tests (closed 1/4±2⁻²⁰, open 1/4, closed 1/4).
Results are in [exact.json](exact.json); the conclusions for arbitrary
histories come from Lean, not enumeration. Predictions were recorded in
[PREREG.md](PREREG.md), with a local content hash.

## Reproduction

Use Linux, Bash, GNU tools including prlimit and taskset, Python 3.10+
standard library, and an installed Lean 4.36.0 release with leanchecker
(commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). In this directory:

```bash
PASSIVE_Q_DIR=/absolute/path/to/lv5-passive-q-20261213 \
PASSIVE_RIGIDITY_DIR=/absolute/path/to/lv5-passive-rigidity-20261213 \
LEAN_BIN_DIR=/path/to/lean-4.36.0-linux/bin bash verify.sh --quick
```

Omit path overrides when both predecessor folders are siblings under
the indicated names and the installed tools are already on PATH. The
default quick check validates the package and both dependency manifests,
recomputes the exact JSON, recompiles the full chain serially with
`-j1 -s4096 -M1100 -t0 -DwarningAsError=true`, compares all twelve new
axiom lines byte for byte, and runs `leanchecker -v Quarter`. It uses
an isolated temporary build directory and a single CPU. Optional
`--fresh` also checks the previous modules individually and runs
`leanchecker --fresh -v Quarter`. The check needs no network or Lake.
