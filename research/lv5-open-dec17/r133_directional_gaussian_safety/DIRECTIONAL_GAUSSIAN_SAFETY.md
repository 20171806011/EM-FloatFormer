# R133｜为何平均信息最优，仍可能漏掉最需要的一条方向
## Declared stochastic contract
Per independent root, X~N(0,A), Z~N(0,Σ) independent with A,Σ positive definite;
observe Y=X+HZ+N once, N~N(0,D) independent, D positive semidefinite. H may
have low rank and mix calibrated nuisance modes across every coordinate.
A late signed query is a known unit vector q and asks for qᵀX, not its
magnitude. For each possible q the same promised pilot design supplies the same
lawful vector of root-matched side readings U, not a union of different
task-specific experiments. Candidate pilot l has public cost c_l, known
direction w_l and independent Gaussian noise variance γ_l²>0. Select a finite
multiset offline, at a hard summed cost B, before the archive is installed.
Actions are not based on payload, realized pilots or task choice unless the
later full-raw boundary explicitly allows it. m independent roots, one common
fixed-length archive, worst separately expected MSE for each advertised q;
q cannot secretly depend on the unobserved realized batch. This is no simultaneous
root-by-root deviation bound and no claim about physical waveform phase.
At fixed chosen pilot design rows can be taken after sealing; no input Y reread.

## Exact matrix frontier for arbitrary archives and fixed pilots
Define precision and posterior matrices:
    Σ_U = (Σ^−1 + Σ_l w_l w_lᵀ/γ_l²)^−1 ,
    C = A + D + H Σ_U Hᵀ ,
    Λ = A C^−1 A,    D0=A−Λ.
For an arbitrary family of advertised q with error thresholds τ(q), the
asymptotic infimal archive rate per root in bits is the exact program
    minimize ½ log₂(det Λ / det K),
    0 ≺ K ≼ Λ,
    qᵀ(D0+K)q ≤ τ(q) for every q.
For worst unit-sphere MSE τ the last constraints become D0+K≼τ I. For a finite
query list this is a convex log-det maximization, with a common pilot-dependent
positive definite matrix. No feasible positive definite K means no finite rate;
the singular limiting region can still describe infinite-rate floors. Choosing
the best fixed pilot multiset at cost B is then a finite outer minimization,
not a claim of a tractable search when the menu is succinct or huge. Costs,
precision and posterior lower bound are distinct from bits; no measured energy.

**Converse.** Conditional Y innovation Y−E[Y|U] has covariance C.
L=E[X|Y,U]=A C^−1(Y−E[Y|U]) is an independent-of-U Gaussian with covariance
Λ; the residual X−L is independent of both observations, output state and
coins. Given archive M and bought U, posterior means for all q come from one
vector E[L|M,U]: no loss in replacing arbitrary decoders by these best MSE
decoders. The average across roots of their estimation-error covariances is
K (0≼K≼Λ). Each directional error is therefore qᵀ(D0+K)q. For any joint
archive, B_arch≥I(L^m;M|U^m). Bound conditional differential entropy by
the sum of Gaussian maximal-entropies of errors, then log-det Jensen across
roots. This gives m/2 log₂(detΛ/detK); the same applies to independent
shared randomness by conditioning and including it in the averaged K. Singular
K costs infinite rate for nonsingular Λ.

**Construction.** Whiten L by Λ^−1/2, rotate to diagonalize
Λ^−1/2 K Λ^−1/2, and encode each coordinate of this same linear transform
of A C^−1Y (known from raw Y without the pilot mean) with scalar Gaussian
decoder-side Wyner–Ziv. The decoder uses the transformed conditional mean
from U to reconstruct the innovation directions, and inverts the fixed
transform. Innovations are independent, and deterministic separate posterior
decoders have zero conditional error mean and uncorrelated errors conditional
on the pilot vector. This attains K in the asymptotic limit. Finite positive
slack can be staged in finite blocks with ADC precision and deterministic fixed
lookup approximations as R131: l roots × d early fixed-precision operands,
append mode labels, then drop all raw operands; side buffers, transforms,
lookup and late sublabel reads are charged. Reconstructing arbitrary q can
use every stored mode label; this is no result under a separate small
late archive-read cap. Primary codings used, not claimed new:
[Wyner–Ziv 1976](https://doi.org/10.1109/TIT.1976.1055508),
[continuous Gaussian extension 1978](https://doi.org/10.1016/S0019-9958(78)90034-7),
[indirect coding](https://doi.org/10.1109/TIT.1962.1057738).

### Nonorthogonal constraints genuinely need covariance, not scalar diagonals
Take achievable A=2I, C=4I, hence Λ=D0=I in dimension two, with two late
directions e1 and q+=(1,1)/sqrt(2) and error thresholds 3/2 and 5/4.
In the (+,−) basis write K=[[x,z],[z,y]], so x≤1/4, x+y+2z≤1,
and K≼I. For each x≤1/4 and y≤1−x, z=0 gives max determinant at fixed x,y.
If y>1−x, best z=(1−x−y)/2 gives derivative x+z≥x/2 with respect to y,
so take largest allowed y. Writing u=1−y, condition K≼I becomes
(u−x)²≤4(1−x)u, with smallest allowed u=(1−sqrt(1−x))². The resulting
det=x−u increases on [0,1/4], so x=1/4, max det=sqrt(3)−3/2.
The computed K is positive definite and has eigenvalue 1. Restrict instead
to diagonal residual covariance in the original coordinate basis:
q+ bounds their sum by 1/2; the best determinant is 1/16, both entries 1/4.
Thus optimal covariance rotation cuts the rate from 2 bits to
½ log₂[1/(sqrt(3)−3/2)] per root, with the same two lawful scalar tasks.
This is not treating sign q and −q as two distinct squared loss constraints.

## Scalable rank-three failure of average-based repair
For d≥16 choose A=I,D=I/4; set v=5/4 and normalize eigenvalues by λ*=4/5.
Choose an arbitrary fixed orthonormal set of **three** nuisance directions
(one hard, two easy) and H aliasing along those modes. In an orthonormal mode
basis let dimensionless precision P=v/Var(Z_i|U), so normalized explained
variance is f(P)=P/(1+P). The d−3 clean modes have normalized eigenvalue 1.
Hard prior P=d^−2, pilot increments 1/(5d); each easy prior P=1, increments
4/d. This precisely corresponds to a calibrated independent Gaussian pilot of
that mode with variance v divided by its increment. All pilots cost one; total
budget d, archive R=d bits/root. No extra costless mixed pilot; rotating these
directions across banks preserves the claims.

**Average explained variance can fail.** If any hard pilot is used, there is
an easy mode with at most (d−1)/2 pilots. Write its increment gain as
(4/d)/[(1+P)(1+P+4/d)]; since the sides of the denominator are ≤4−2/d
and ≤4+2/d, its gain exceeds 1/(4d). Removing one hard ticket loses at most
1/(5d), so every trace-optimal design omits the hard axis.

**Even optimized actual average MSE can fail.** For every allocation the
hard normalized eigenvalue is ≤f(d^−2+1/5)<.17. At R=d the average
water level in normalized units is at least 2^(−2d/(d−3))>.18 from the
clean modes, and at most 1/4 since none of the normalized modes exceeds 1.
Thus the hard mode never receives archive rate and both easy modes always
receive positive rates. Moving any hard ticket to either easy improves the
achieved average distortion strictly even if archive rates are held fixed.
So every sphere-average-optimal pilot design also omits the hard axis.
Worst named-direction MSE for these designs is at least
1−(4/5)/(d²+1), regardless of the archive. Neither argument requires a particular
ordering of q or the archive's internal representation.

**Worst-direction alternative with the same bill.** Spend all d pilots on the
hard axis: now every normalized explained eigenvalue is at least 1/6.
One bit/mode via the mode codec leaves a residual quarter of every eigenvalue;
hence the worst expected MSE over *every* signed unit direction, not only
three named axes, is at most 1−(4/5)(3/4)(1/6)=9/10. This is an achievable
upper vs a lower for average-optimal allocation, not the exact optimum of the
worst-denominator discrete pilot choice. The disparity persists as d grows
with fixed nuisance rank and no altered average read budget.

## Where adaptive experiments do and do not fit
Under a different **full-raw** contract, Y itself is available at late decode;
with common pilot choices based on Y, prior tickets and independent coins, the
posterior covariance conditioned on the full realized causal transcript is the
fixed-design Gaussian covariance for that transcript's realized row multiset.
Proof: conditional on Y the initial posterior is Gaussian; each selected row
adds its known precision. Selection is determined by already conditioned
values and coins, so the realized selection adds no extra likelihood factor.
Thus for expected MSE vectors over the same common set of directions, any
adaptive policy yields a convex mixture of fixed-pilot covariance vectors;
the same mixture is implementable by sampling the design before observations,
within the same hard cost cap. For scalar Bayes loss no adaptation can beat
the best fixed design; minimax direction loss can favor mixtures, not necessarily
one fixed design. This argument does not cover per-direction adaptive contracts,
posterior-tail constraints, rate-limited nonlinear archive M (which can induce
a non-Gaussian conditional posterior), or payload-dependent noise. Those are
different active-experiment problems; do not use the present max-det region as
their converse. No device or physical signal was run.
