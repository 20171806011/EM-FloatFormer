# How much posterior fidelity follows from terminal decision fidelity?

## Setting and conventions

Take the fixed named feasible tree of the terminal-settlement problem, or
any two finite experiments with common binary prior π. The random posterior
probability p of mode 1 has laws μ, ν on a common subinterval of [0,1] of
length L; both means equal π. This compares terminal values with the decoder
optimized separately in each experiment. It is not a bound on the regret
of one decoder applied unchanged to the other's named transcript, or on
composing an adaptive interface after the meter reading.

Write f=Fμ−Fν and G(t)=∫(p−t)₊ d(μ−ν)(p). Set

    H = max |G|,    W = W₁(μ,ν),    E = ∫ f² dt,    m = max(π,1−π).

D is the supremum of the absolute difference between optimal Bayes risks
for the same finite terminal loss table, entries in [0,1], allowing any
finite number of actions. No claim without a loss normalization. Then

    H ≤ D ≤ 2H ≤ W,
    W² ≤ L E ≤ L osc(G) ≤ 2 L H,
    W² ≤ 2 L m D.

If G has one sign (convex order), the last two upper bounds improve to
L H and L m D. For general pairs a finite-scale correction is

    W + (2√2 − 2) H ≤ √(2 L H).

The square-root exponent and leading constants for H and for fair-prior D
are sharp, including inside strictly positive meter experiments. The
correction has equality at a discrete family of scales; we make no claim of
the complete fixed-H frontier or sharpness at each asymmetric prior.

## 1. Basic identities

For finite laws G is continuous piecewise linear with derivative f away
from atoms, and vanishes outside the common interval by equality of means.
Also W=∫|f|dt: any coupling crosses each cut in absolute mass at least
|f|, and the common-quantile coupling reaches every cut bound at once.
Hence total variation of G is W; travel from zero to maximal magnitude
and back costs at least 2H. Cauchy gives W²≤LE. Integration by parts,
or summing the changes of Gf across jumps and intervals, gives

    E = ∫G dν − ∫G dμ ≤ max G − min G.

This also proves the one-sign refinement since G includes zero.

## 2. Exact all-loss formula

Let λ be a finite nonnegative atomic measure of slope drops on [0,1].
The exact formula is

    D = max |∫G(t) dλ(t)|,
        subject to ∫t dλ ≤ 1 and ∫(1−t) dλ ≤ 1.

Indeed the Bayes envelope is the lower envelope of lines joining the two
mode-specific loss entries. At each kink t the active slope decreases by
λ_t. Crossing that kink raises the active line's endpoint at 0 by t λ_t
and lowers its endpoint at 1 by (1−t) λ_t. The stated budgets are thus
necessary. Conversely start with endpoint pair (0,1) and apply the drops
in increasing t. All line endpoints stay in [0,1], and successive lines
cross at their prescribed t, making the piecewise linear envelope their
minimum. Endpoint kinks can be discarded since G vanishes there. Affine
terms have identical averages so only the hinge terms contribute.
Interpolation onto adjacent knots of G preserves the objective and both
budgets; adding endpoints 0 and 1 gives a finite polytope. A vertex uses
at most two positive weights: three supported weights admit a nonzero
perturbation preserving both budget sums in both directions. Therefore at
most three actions witness the maximum. The oracle enumerates one-support
vertices and those two-support vertices where both budgets bind.

A unit atom at any t is feasible; every feasible λ has total mass ≤2.
This proves H≤D≤2H. Moreover μ/m and ν/m are feasible, hence each integral
of G against a posterior law has magnitude at most mD. The energy identity
gives E≤2mD (or ≤mD for a single sign). For π=1/2 this yields W²≤L D
(or W²≤L D/2 in the ordered case). These bounds do not assert comparable
fidelity for log loss or any other unbounded scoring rule.

## 3. Finite-scale correction

Assume H>0. Partition G into maximal rising and falling runs, assigning
flat stretches to adjacent runs. Write ℓᵢ for the length, Aᵢ for the
absolute change, and bᵢ for the largest magnitude of the slope on each
run. The signs alternate. Selecting a maximal-magnitude slope on each
run, between the two exterior values f=0, gives 2Σbᵢ ≤ TV(f) ≤ 2:
the variation of the CDF difference is at most the sum of the two
probability masses. Thus Aᵢ ≤ ℓᵢ bᵢ and Cauchy gives Σ√Aᵢ ≤ √L.

Each A lies in [0,2H]. The two chords of √A at 0,H,2H give

    √A ≥ A/√(2H) + (1/√H − 1/√(2H)) min(A,2H−A).

For run endpoint values x,y in [−H,H], both A=|x−y| and 2H−A bound
the change ||x|−|y|| from above. The folded path |G| starts at zero,
reaches H at a run endpoint and returns to zero. Thus the sum of the min
terms is at least 2H. Sum the chord inequality and multiply by √(2H) to
obtain the correction. Degenerate L=0 or H=0 forces W=0.

## 4. Attainment and the resource interpretation

For n≥1, choose the successive values of G to be 0, then n alternating
extrema +H,−H,…, then 0. Write S=Σ√Aᵢ=√H[2+(n−1)√2]. Set H so that
S²=L, and choose lengths ℓᵢ=S√Aᵢ. Then each slope magnitude is √Aᵢ/S,
so the slope jumps, including at the two ends, have total absolute mass
2 and signed sum zero. Their positive and negative parts are probability
laws μ and ν. The CDF gap is precisely the chosen slope and its integral
is zero, so both means agree, and the gap of their call transforms is G.
For a centered support their common mean is 1/2 by reflection, which
either fixes or interchanges the laws. Consequently

    H = L/[2(n−1+√2)²],   W = 2nH.

All correction inequalities are equalities. In particular W²/(2LH)
tends to 1; W²/(L D) tends to 1 by the already proved fair-prior bounds.
The rational equal-speed variant uses first and last lengths L/(2n) and
the others L/n: slopes alternate with magnitude 1/(n+1), H=L/[2n(n+1)],
W=L/(n+1), giving the same limiting constants. For one-sign G, place μ
at the n equally spaced cell midpoints and ν half at each adjacent end
of each cell with identical total mass per cell. Then W=L/(2n) and
H=L/(4n²); W²=L H and fair-prior D=2H by the inequalities.

To realize even unequal atom masses, take any coupling of the two laws,
with a distinct hidden spend s for every positive coupling cell and common
marginal q_s. In each world use that cell's corresponding coordinate as
P(mode 1|s). A centered interval strictly inside (0,1) ensures both modes
attain the common maximum of these spend labels; set the cap to that
maximum and allow no extra spend. The same terminal noisy meter in both
worlds returns y conditionally on s via (1−e)1[y=s]+e q_y with 0<e<1.
Every readout has positive probability even conditionally on s. The
resulting posterior at y is (1−e)p_y+eπ, contracting L, H and W by the
same factor and preserving the correction and all equalities involving
only these quantities at the contracted scale. This is a common meter and
cap within each pair; the number of labels can grow with n. No extra
observations, physical deployment or training are posited.

## 5. Context and reproducibility

The call-transform viewpoint is classical. Gushchin & Borzykh (2017),
[§§2,4, in particular Eq. 26](https://www.vmsta.org/journal/VMSTA/article/99/text),
discuss integrated distributions and binary Bayes testing via likelihood
ratios; their varying-prior formula is not our normalization of D.
Boutsikas & Vaggelatou (2002),
[Proposition 7](https://doi.org/10.1239/aap/1025131222), give the
crossing-count bound W≤2kH for equal means and k CDF-gap sign changes.
The zigzags attain it. We make no literature priority claim.

Run with Lean 4.36.0 and leanchecker on PATH, Python 3 and standard
libraries: `sh verify.sh`. The kernel-checked integer scan covers arbitrary
finite jump and travel lists, summation by parts, the area-weighted
Cauchy bound, atom-bounded energy and the conditional two-sided loss
bound, plus four auxiliary finite algebra steps. Scale rational widths by
a common integer N and atom masses by M: scanned L,f,G,W,E,P,Q then have
factors N,M,NM,NM,NM²,NM²,NM². In lossBound its integer parameter D is a
bound on scaled atom sums (corresponding to m times the real D above),
not directly the all-loss distance. Mapping probability laws to the
scan, optimal transport, the whole LP argument, run geometry, sharpness
and realizability are written proofs, not formalized end to end.
The separate rational replay covers 96 alternating, 24 ordered and 11
off-center pairs, with a two-budget LP oracle and the radical correction
checked by sign-aware squaring, not by floating-point estimates.
