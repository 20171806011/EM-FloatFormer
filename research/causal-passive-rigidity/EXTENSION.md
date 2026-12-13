# Which cell boundaries can two histories share?

This note is a **written corollary**, not a kernel replay of the general
joint region. It uses the checked all-even tail theorem and the earlier
closed-cell construction. The distinction between powers of two and other
even capacities, and the separate costs, were predicted in PREREG.md.
The mixed-budget inequality is subsequent.

Keep the definitions of e,M,D from [README](README.md). For every even
q≥4, feasibility is the same in the weak and strong regimes. Always
require e≥1/(8q) and M,D≥0. At e≥1/[8(q−1)], no further conditions
are needed: use the odd (q−1)-cell machine. Below that threshold:

* If q is a power of two, require exactly

      M ≥ 1/(2q) − 2e
      (q−1)D ≥ 1/4 − 2e
      M + (q−2)D ≥ 1/4 − 2e.

* If the odd part of q is greater than one, require exactly

      M ≥ 1/(2q) − 2e
      D ≥ 1/(2q) − 2e.

The q=4 specialization was proved in Lean separately. The hypotheses here
do not include q=2. In particular same-time ties with a public clock at
q=2 have their own earlier threshold. For odd q the stationary q-cell
optimum already has both discrepancies zero.

## Lower bounds using one common late time

Use posterior units r=4e, m=4M, d=4D, and write w=1/q. Work in the
coherent late naming from `coherent_tail`. Begin after an actual reset
to 0 (A) or 1 (B). In these names the starting ranks are 0 and q−1.
Continue by T symbols from L,H. For n=2^T and u the binary integer whose
first received digit is least significant (L=0, H=1), the output ranks
are respectively

    A then T digits:   x=u/n,      label floor(qu/n),
    B then T digits:   x=(u+1)/n,  label floor((q(u+1)−1)/n).

This follows by induction from halving the current rank plus 0 or q,
rounding down. In the second line the numerator of the underlying
coordinate is one more than the digit integer. The two histories used
at an interior point i/n thus have digit integers i and i−1. Their
ranks are distinct exactly when n divides qi. The distinct ranks are
then qi/n−1 and qi/n.

For T≥1 this always supplies both central ranks at x=1/2. The report
of left-central rank q/2−1 is also used at a coordinate at most
1/2−w+1/n: take the first grid point at or above 1/2−w, on the A side.
Similarly right-central rank q/2 is used at a coordinate at least
1/2+w−1/n on the B side. Use n≥q. The two reports must differ by at
least 2w−2r−2/n. This holds at a common time for every sufficiently
large T; passing to the numerical bound m,d≥2w−2r does **not** assume
convergence of the policies or reports. At free optimum e=1/(8q),
the upper bound 2e on the probability gap coincides with this limiting
lower bound after conversion.

If q is a power of two, choose n=q. At that one time each adjacent
pair of ranks reports on both sides of its common boundary. Telescoping
from 0 to 1 gives (q−1)d≥1−2r and m+(q−2)d≥1−2r. Moreover the bound
m≥2w−2r is already attained as a lower bound on this mesh: the two
outer coordinates are exact neighboring boundaries. The independent
condition d≥2w−2r follows from (q−1)d≥1−2r and r≥w/2.

## Upper bounds valid for arbitrary times

Use the stationary free rule from the predecessor. Rank j implies
x in [jw,(j+1)w]. The nominal posterior report (j+1/2)w may move
anywhere within ±(r−w/2) without violating accuracy. All x attained by
finite histories are dyadic. A difference at identical x can therefore
occur only across a cell boundary i/q that is dyadic.

For q a power of two, put

    t = min(m,(1−2r)/(q−1)),      s = (1−2r−t)/(q−2).

Start the report sequence at r, increase by s at each adjacent edge
except the central one, and by t there. The last value is 1−r.
We have 0<t≤s≤w: the upper bound on s follows from t≥2w−2r.
Also s≤d by the two summed constraints. Deviations from the nominal
midpoints decrease from r−w/2 to −(r−w/2), hence every cell is accurate.
The central and all-pair budgets hold globally.

Otherwise write q=2^a u with u odd and u≥3. Only i divisible by u
give dyadic boundaries. These are isolated edges: no cell participates
in two. At each such edge move the two incident midpoints toward each
other by r−w/2 each. The resulting difference there is 2w−2r; keep the
remaining cell midpoints unchanged. The story ends here because all
other boundaries are unreachable, even when comparing different times.
This construction explains why two capacities with the same even
parity can have different tradeoffs.

[extension.py](extension.py) checks the formulas and boundary pairs on
finite grids, not the unbounded limit or all possible controllers.
