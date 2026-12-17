# How many different ends can one observation hide?

This separate refinement fixes the gain. It distinguishes **the largest
number of jointly feasible ends** from the largest distance between any two.
At the first ambiguous scale the diameter is two ticks, yet there are at most
two candidates, not three. Merely solving all pairwise overlap tests can give
the wrong number of follow-up questions.

## Model and answer

Known start s, row width R, all integer ends e with s<e≤N, and fractional
occupancy x_j(e) of [s,e) in row j. N is a multiple of R. At least two
complete rows follow the start row. The gain G>0 is known and fixed. The
unknown pedestal b is in a closed interval of width W and is shared by every
row and anchor. Data are within ε of b+Gx_j(e). Two independently provided
zero/full readings are within η₀ of b and η₁ of b+G, with 0≤η₀,η₁≤ε.
All residuals in these boxes are permitted. We count distinct ends, not
different calibrations for one end. Put

    g = G,   h = 2Rε,   c = R min(W,2η₀,2η₁),   q = floor((h+c)/g).

In the **thin regime q<R**, over all possible observations including anchors,
the largest cardinality of the feasible set is exactly

    K = 1 + min(2q, floor((2h+c)/g)).                            (1)

There is no assumption that the feasible set is an interval. Pairwise
confusable ends can differ by 2q ticks; that does not establish that all
2q+1 intervening candidates can generate the same observation.

### Why the shared pedestal matters

Use scaled levels, multiplying all readings and pedestals by R. An occupancy
change of k ticks gives a center change gk before the pedestal shifts.
For two feasible ends, the corresponding scaled pedestals differ by at most
c. On a single row their occupancy counts can therefore differ by at most q.
There cannot be a whole changed row between extreme ends. If both ends lie
in one row the count is ≤ q+1, which is ≤ (1).

Otherwise, place the origin at their intervening row boundary. Let the
earliest and latest ends be −u and v, with u,v≤q, and pick a feasible
intermediate end i of minimum absolute distance m from zero (it may be an
extreme). Relative to the boundary profile, the two changed occupancy counts
move by min(i,0) and max(i,0); this holds even if the left row is the
truncated start row. Comparing the left row for −u and i, and the right
row for i and v, yields

    g [u + min(i,0)] ≤ h + b₋ − bᵢ,
    g [v − max(i,0)] ≤ h + bᵢ − b₊,

where b's here denote scaled pedestals. The **same bᵢ cancels**, hence
g(u+v−m) ≤ 2h+c. The number of candidates is at most u+v−m+1:
map negative i to u+i and nonnegative i to u+i−m. This strictly increasing
integer map has image inside [0,u+v−m]. This proves both upper bounds.

To attain the bound, choose the seam after the first *complete* row following
the start row. Set T=K−1, u=floor(T/2), v=T−u. Both are ≤q. Let
X=max(0,ug−h), Y=max(0,vg−h). Then X+Y≤c: each term alone is ≤c and
if both are positive use Tg≤2h+c. Translate the pedestal origin so that
[−Y,X] fits inside its scaled prior interval. Give left and right seam rows
the boundary-profile readings shifted by −h/2 and +h/2 respectively.
For −k, 0≤k≤u, use scaled pedestal max(0,kg−h); for +k, 0≤k≤v, use
−max(0,kg−h). On each affected row these fit within h/2 since c≤h.
Give every unchanged row and both anchors their common base signals plus
(X−Y)/2, the midpoint of the possible pedestals. The error on these
coordinates is at most (X+Y)/2, within both anchor bounds and the data
radius. Thus the **same readings** support all T+1 ends.

### Independent criterion for a proposed set, even outside the thin regime

For any ordered finite set of ends and scaled row counts tᵣ(i)=R xᵣ(i),
assign each forward pair i<j the weight

    w(i,j) = max(0, maxᵣ[g(tᵣ(j)−tᵣ(i))] − h).

The selected ends admit one common observation iff the greatest sum of
weights along an increasing chain is at most c. To see necessity, retain
only positive-weight edges of any chain and bridge each intervening gap by
extending the next edge backwards to the previous retained end. This cannot
decrease any retained weight because occupancies are nondecreasing.
Each positive weight forces a pedestal drop at least its size; telescope
against width c. Conversely, choose each scaled pedestal to be the largest
weight of a chain **starting** there, translated by the prior lower bound.
These values are nonincreasing, have total range at most c, and enforce
all the required drops. Any two predicted row centers then differ by at
most h in either direction, and the anchor distances also fit. In each
coordinate the closed observation intervals have common intersection
(maximum lower endpoint ≤ minimum upper endpoint); take one value there.
No enumeration of all observations is needed.

Example: G=1, R=128, ε=η₀=η₁=1/512, W≥1/256. The ends 127,128,129
with s=0 pass every pairwise test. Each 1-tick edge passing through 128
requires a scaled pedestal drop of 1/2, but c=1/2; their sum 1 is too
large. Formula (1) gives K=2. If the offset interval contains ±1/512,
the readings (510,2)/512 on the two seam rows, zero elsewhere and anchors
(0,1) have feasible set exactly {127,129}. The example is synthetic.

## Optional information consequence: a new noiseless comparison channel

**Additional assumptions:** the agent knows the exact feasible set F,
including holes, and can request fresh, noiseless binary comparisons
“is the true endpoint ≤ t?” for any legal integer t, without changing that
endpoint. Computation and storage of F are uncharged. No such channel is
asserted to be present in any recording or neural system.

With these assumptions the worst-case number of adaptive comparisons for
zero error is ceil(log₂ K). The lower bound follows from K leaves needed
for one common observation, and a median split of the remaining **ordered
candidates** realizes it for every F. If thresholds must all be chosen
before seeing any comparison outcome (but after knowing F), the answer
instead is K−1: m thresholds produce at most m+1 distinct monotone patterns,
and testing all but the last candidate attains this. For the example one
bit is enough, not the two bits suggested by filling the missing center.
These are comparison counts, not costs in bytes, energy or real sensor
operations. No claim about noisy comparisons or learning F itself.

## Verification

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py > /tmp/tail-count-cpu.txt && diff -u audit.txt /tmp/tail-count-cpu.txt
python3 -B verify.py > /tmp/tail-count-kernel.txt && diff -u kernel.txt /tmp/tail-count-kernel.txt
```

Use Python 3.11+ with assertions enabled; for the kernel check put Linux
Lean 4.36.0 release binaries directly on PATH. No Mathlib or network needed.

- `Count.lean`: nine theorems at trust=0 with ordinary and fresh leanchecker
  replay and axiom output. In common-scale integer arithmetic these cover
  two- and three-candidate drop inequalities, the compressed index range and
  strict order, the resulting bound on its largest index, and the balanced
  consecutive construction with its admissible spread. `Fit` uses the lower
  endpoints of both row strips relative to the boundary signal.
- **Written, not formalized:** passage to real parameters, full record to
  seam reduction, counting via the order-preserving injection, common
  unchanged-row and anchor observations, the chain theorem and optimal
  threshold-query counts. The kernel check does not certify the Python code.
- `audit.py`: enumerated all 186,236 nonempty endpoint subsets across 388
  small designs (integer and half-integer starts), using direct difference
  constraints and negative-cycle elimination, independent of (1).
  Two-cycles reject pair-inconsistent sets immediately; remaining sets are
  also checked against the chain criterion. 14,902 subsets were feasible;
  1,094 passed pairwise but failed jointly. The maximum matched (1) in all
  designs; using 2q+1 as count overstates the bit bound in 78. A separate
  40,028 subsets in the broad regime gave 25,756 feasible and 14,272
  infeasible, with the chain and negative-cycle tests agreeing throughout.
  Another 2,048 cases at R=128 checked the common-data construction on
  three rows, adaptive search depth and distinct nonadaptive comparison
  patterns at every candidate. These are finite
  algebraic checks, not physical data or new capture experiments.
