# The price of continuing: an unbounded one-flip width ratio on one passive source

同一条随机信号，预测“下一字母是 0”和预测“下一字母是 1”。
两题的答案数相同，连每次新读数能分开哪些字母也完全相同。
但只要每次最多翻转一个寄存器位，两题的**最小位宽之比可以任意大**。
这是两个分别部署的预测器，不是让一个预测器同时作答。

最小参数例子是八字母、两槽。两题平时各要六位无约束记忆。
若从空历史起只验前两次更新，第一题用十二位就能过；
若要求永远按同一规则接收新信号，则最少要十四位。第二题只要七位就能一直运行。
短测和持续更新之间的差距来自**下一步还要有路可走**。
在第一题里，八条前向分支中最多一条可立即退回原码字。
第二题的八条分支却都能原路返回。

## Scope and main results

Choose integers r≥3, k≥2 and d=2^r with L=kr≤d−1. Write Q=d^k=2^L.
For every history, including the empty one, the error budget is absolute
probability error 0≤ε<1/(4dQ). The threshold shrinks with the problem;
this is **not** a fixed-accuracy asymptotic. Exact prediction is included.

| Property | X: last k letters | Y: XOR walk |
|---|---:|---:|
| Event to predict on the common source | next 0 | next 1 |
| Distinct forecasts at tick L, separately | Q | Q |
| Minimum unrestricted labels / fixed bits | Q / L | Q / L |
| Partition of the next letter at every history | d singletons | d singletons |
| Perpetual width with ≤1 toggle per input, k=2 | **2(d−1)** | **d−1** |
| Perpetual width, all admissible k | max{2(d−1), kd/e} ≤ b_X ≤ k(d−1) | **b_Y=d−1** |

Here e in kd/e is Euler's number, not the error budget. The formal
integer version for X proves **dk(t−1)^t ≤ b_X t^t for every integer
t≥2**, in particular **dk<3b_X**. The limit is a written corollary.
For any integer m≥0, choosing r=k=3m+5 gives b_X>m b_Y. The X
upper bound is an explicit online implementation. For k>2 we give
bounds, not an exact optimum.

* [Proof and the time-horizon distinction](PROOF.md).
* [Lean statements](Result.lean): two_slots, bounds and family.
  [Mass law and letter partitions](Source.lean), [simultaneous time](Reach.lean),
  [weighted converse](Cube.lean), [integer envelopes](Lower.lean),
  [persistent obstruction](Persistence.lean), [cyclic writer](Bank.lean).
* [Scope of verification](VERIFY.md), [exact cross-checks](exact.json),
  [prior local lock](PREREG.md). Reproduce with **bash verify.sh --fresh**.

## The single positive source

At each tick the next symbol a lies in {0,…,d−1}. X and Y start at zero.
The current integers X,Y in [0,Q) give the masses of letters 0,1,2,3 and
each remaining letter, respectively:

    2Q+X,  2Q+Y,  2Q−X,  2Q−Y,  2Q.

Divide by 2dQ. All probabilities are strictly between 1/(2d) and
3/(2d). On receipt of a, both statistics change:

    X ← d (X mod d^(k−1)) + a
    Y ← Y XOR g(a)
    g(0)=0;   g(i)=2^(i−1) for 1≤i≤L;
    g(i)=2(i−L)+1 for L<i<d.

So X is a sliding buffer initialized with zeros. Y is a walk generated
by all L unit directions, the zero direction and (where needed) distinct
additional odd vectors. The source never changes with the choice of task.
It emits indefinitely; it is not driven by an experimenter's actions.

The benchmark is the next-event law given the full sequence so far.
No fresh letter can be supplied to the decoder. A deterministic controller
gets public time and one persistent binary word. On an arrival the writer
may inspect that word and the letter, then flip one bit in either direction
or stay. The report sees only the resulting word and time. No extra ticks,
saved output, advice, external states, actions or persistent work tape are
free. Read and combinational work are unpriced. Logical aliases, arbitrary
unused physical states and clock-dependent decoding are allowed. A public
clock is not a free permutation of hardware between arrivals.

## Examples

The stronger finite X column below combines the local first-branch and
reverse-block counts proved in writing; these finite thresholds were
computed by exact integer arithmetic. The Y column is exact.

| d | k | Unrestricted bits, each | X lower | X construction | Y |
|---:|---:|---:|---:|---:|---:|
| 8 | 2 | 6 | 14 | 14 | 7 |
| 16 | 3 | 12 | 31 | 45 | 15 |
| 32 | 5 | 25 | 86 | 155 | 31 |
| 256 | 31 | 248 | 3,201 | 7,905 | 255 |
| 1,024 | 100 | 1,000 | 38,982 | 102,300 | 1,023 |

In the last row the exact integer count forces a ratio greater than 38.
This is a bound on a manufactured family of mathematical sources, not a
measurement of a chip, a general energy law, or a real RF experiment.
The table does not charge for digital precision in the readout, and
the last row requires ε<2^−1012. The theorem is about absolute error
in the reported probability, not expected classification regret.

## Context

The comparison extends the separate four-then-d fork example: here
every update has the same d-way structure, yet the two costs have an
unbounded ratio. The sliding data graph is not new. [Jiang, Bohossian
and Bruck, *Rewriting Codes for Joint Information Storage in Flash
Memories*](https://people.engr.tamu.edu/ajiang/floatingJournal.pdf)
already study buffers preserving the last symbols. Their flash cell
levels advance in one direction before erasure. [Trajectory codes](https://people.engr.tamu.edu/ajiang/Publications/TrajectoryCodesJournal.pdf)
model legal updates by a data graph. [Ahlswede and Zhang](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/63.pdf)
allow disjoint classes of physical representatives and worst-case write
costs; [Hamming matrix embedding](https://ws2.binghamton.edu/fridrich/Research/large_payloads-spie.pdf)
gives the standard one-change syndrome ingredient. Unlike an
[average switching objective](https://cecs.uci.edu/~papers/compendium94-03/papers/1996/islped96/pdffiles/15_1.pdf),
our toggle constraint is per arrival, in both directions, for an
unbounded horizon. We make no literature priority claim.
