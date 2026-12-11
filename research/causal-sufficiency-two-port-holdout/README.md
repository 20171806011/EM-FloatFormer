# When the late cache has to fill the reachable neighborhood

The [frozen prediction](PREDICTION.md) specifies an independent two-port
holdout with real inputs and a late question. Its exact answer is:

| Contract | Minimum peak number of labels | Minimum coding width |
|---|---:|---:|
| One allowed complementary read, unrestricted writes | 3 | 2 bits |
| Same reads, a two-bit register with one toggle per load | 4 | 2 bits |
| No later read, unrestricted writes | 9 | 4 bits |

In the second row a three-label cap is infeasible **even though binary
rounding hides the difference**. This is about the actual reachable
state set and legal transitions, not about physical energy.

## Proof for the holdout

Each coordinate lives in three closed bands, of width 1/16 and with
gaps 7/16. The corresponding midpoints can be recovered with error
at most 1/32 if the band is known. Conversely no answer within 1/16
can serve two distinct band centers. Restrict to the nine center
worlds for lower bounds; the upper algorithms use the bands for all real
inputs. In the lower bound a branch declining its allowed read can be
given the same read and ignore it without reducing feasibility.

Write f(i) for the early label and g(f(i),j) for the late label.
If two distinct i have the same f, hold j fixed and query x. Both
the late label and the returned y are identical, a contradiction.
For fixed i, hold x at its center and query y: the function j ↦ g(f(i),j)
is injective for the same reason. Swapping x and y in the late
cut yields the other injectivity condition: for fixed j, late labels
are distinct across i. Thus the two-dimensional table uses distinct
labels within every row and every column. Three labels are necessary.
With unconstrained changes, store i until j arrives, replace with
(i+j) mod 3, and use the one read to subtract the known band.
With no reread a shared label on any two distinct grid worlds fails
one of the two queries, and storing both bands suffices.

Two one-bit loads from the zero word have an extra restriction.
The first label must distinguish all three rows, so it uses each
member of {00,01,10}. Each of these centers has only three permitted
successors including itself. Its row therefore uses **all** of them.
The union contains all four two-bit words. The XOR table, using
00,01,10 for each input band, attains the bound: it toggles at most
one bit on each stage and its rows and columns are injective. For
an arbitrary physical labeling of the bands, either read reveals
the appropriate band, never the identity of an otherwise hidden
clock or candidate policy.

## The same principle gives a two-step sumset theorem

Let the writable register be a finite additive group G, initially zero.
Let B be a nonempty subset of G containing zero. A permitted load
from u goes to any word in u+B. Both input alphabets have |B| labels.
The two late questions ask for one input, with a known complementary
read only. Use deterministic control. Define the additive notation
in an abelian group, or with ordered addition in a nonabelian group.

**Theorem.** Every valid controller uses exactly B as its reachable
first-cut labels and exactly B+B as its reachable second-cut labels.
Consequently the peak number of labels is |B+B|. Without the write
restriction, the exact optimum is |B|.

The first injectivity argument forces saturation of the first
neighborhood: an injection of |B| rows into the |B| available words
hits all of them. For each first word u, the second injectivity argument
saturates u+B. This implies the lower bound and describes the entire
late state set, not just its size. Reachability at each step excludes
any words outside the indicated sets. For the upper construction,
identify each input alphabet with B, write u for the first input,
and u+v for the second. The move is permitted. The complementary
read allows cancellation, via left or right addition of an inverse.
For the unconstrained optimum use addition modulo |B| in a separate
abstract alphabet. This is a known Latin-table construction; the
resource statement is about coupling it with a prescribed write graph.

For a d-bit register, with h simultaneous toggles allowed per load,
B is the binary Hamming ball of radius h. The XOR of two such words
has weight at most 2h. Conversely split the support of any word of
weight at most 2h into two parts of size at most h. Thus the exact
second width is sum_{j≤min(2h,d)} binom(d,j). At h=1 this is
1+d+binom(d,2), versus d+1 when arbitrary writes are allowed.
The coding-width gap is log₂ d+O(1) as d grows. That is not a claim
of this many additional **installed** bits: the physical d-bit
register is given and the one-toggle mechanism is assumed.

This is a saturation theorem, not a general criterion for arbitrary
write graphs below their allowed fanout, variable-cost actions, adaptive
measurements at earlier cuts, or stochastic losses. The coupling
between simultaneous late questions and the labelled transition
graph, not a metric on final pairs alone, forces the expansion.
It is complementary to the
[finite joint-risk characterization](https://github.com/20171806011/EM-FloatFormer/tree/e5ce95b5545830fa8e759c2bc9b921bc1b5bc073/research/causal-sufficiency-risk-frontier)
and the
[continuous scalar write constraints](https://github.com/20171806011/EM-FloatFormer/tree/a811ea1de38d2fd17ae35481d21d3d2a16c50ee4/research/causal-sufficiency-innovation-geometry).
No global priority claim is made.

## Independent checks and replay

The enumeration tests legal programs using actual receipt-conditioned
sets of compatible outputs and exact rational interval intersections.
It does not use injectivity, Latin tables, or the lower-bound theorem to
prune. The model and its predictions were fixed in PREDICTION.md
before the enumeration. That file's SHA-256 begins 5c0bd4c089db.
There are 72 valid unrestricted three-label programs and 144 valid
two-bit physical programs; the latter all use four terminal labels.
The finite no-read incompatibility check uses all distinct world pairs.
The sumset script independently checks 44 Hamming-ball parameters.

Using Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and Python 3.10+:
put matching binaries on PATH and built dependencies on LEAN_PATH,
then run `sha256sum -c SHA256SUMS && bash verify.sh`.
17 Lean declarations cover the band separation inequality, generic
decoding injectivity and two-stage neighborhood saturation, the
two-bit table, and group cancellation. The continuous band construction,
Cayley specialization and Hamming-ball count are written. Lean output
and independent kernel replay status are checked by the script.
