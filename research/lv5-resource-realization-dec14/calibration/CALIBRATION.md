# Held-out calibration does not automatically transfer a resource frontier

This is a causal calibration theorem, not a new test statistic for an RF
recording. The latent uncertainty and all densities below are specified
mathematically. There is no hardware evidence or novelty claim.

## 1. Exact equality has a support obstruction

The target model is θ. A separate calibration stage exports only a charged
finite label C. Conditioned on θ, deployment starts independently of all
calibration observations. Its policy may depend on C but not on discarded
samples, θ, a retained random tape or an omitted copy of calibration
state. Use a class A_R of feasible causal deployment policies with hard
resources R. Let

    g_θ(π) = L_θ(π) − inf_{a∈A_R} L_θ(a) ≥ 0.

The same calibrated controller's regret at θ is exactly
Σ_c Pr_θ(C=c) g_θ(π_c). Hence exact transfer at every model is equivalent
to finding a single policy for each c that is oracle optimal at every
model supporting c, with all table/label costs still charged. For positive
finite calibration laws, even with adaptive probing and a shared legal
menu, the observations are mutually absolutely continuous across models
by induction on the path. All reachable c then have the same support.
If the oracle-optimal faces have empty intersection, finite calibration
cannot exactly transfer the oracle frontier even when the model can be
learned consistently. If a common optimizer exists and is admissible,
calibration is unnecessary for that objective. A nonnegative exposed
Lagrangian gap may replace g; matching an oracle cost point then also
requires its budget feasibility and complementary slackness.

A quantitative two-point obstruction follows immediately. For a pair
θ,φ, put κ=min_π(g_θ(π)+g_φ(π)), or use an infimum. Worst regret is at
least

    κ/2 · Σ_c min(Pr_θ(C=c),Pr_φ(C=c)).

Sum the two regrets and retain only their common mass term. Thus
pairwise information lower bounds concern the actual exported certificate,
not a hypothetical learner with access to all calibration samples.

## 2. A controller-independent exact minimax transfer

General finite calibration observation/certificate c has probabilities
p_c(θ), and each causal policy's deployment risk ℓ_θ(π) belongs to a fixed
linear space F of functions of θ. The calibration functions p_c belong
to a second space E. Let a finite group H act on models, permute the
calibration certificates, and transport policies without changing their
resources. Assume the model prior μ is H-invariant, and

    p_{h c}(h θ)=p_c(θ),    ℓ_{h θ}(h π)=ℓ_θ(π).

Suppose all H-invariant functions in the span of products E·F are constant.
If posterior-optimal policies can be selected H-equivariantly, their risk
is H-invariant and in E·F, hence constant and exactly minimax:
it attains the Bayes lower bound under μ at *every* θ. More generally,
the same applies to a jointly Bayes-optimal vector of policies for finitely
many expected costs whose transported functions satisfy the same condition;
then Bayes budget feasibility implies pointwise model feasibility for that
vector. One sufficient way to get the selection is to choose policies for
orbit representatives fixed by their stabilizers and transport them, or
equip the policy class with allowed mixing that respects all resources.
The result does not grant free randomization, continuous states, action
rotation, or an oracle in deployment. If any cost function has a surviving
nonconstant invariant frequency, its average cannot replace its
pointwise constraint. This is an exact finite-interface condition, not
the statement that discretization is generically exact.

## 3. A rotating noisy class and its exact digital calibration

Model phase φ∈R/(2πZ) is unknown. Deployment truth x is a fair ±1;
when stated separately the same rule also controls each truth. First
a latent angle U, unobserved by the controller, has law

    (1+x ρ cos(u−φ)) du/(2π),     0<ρ<1.

After that, an arbitrary finite-horizon controlled experiment conditional
on U has no further φ or x dependence. It may have memory, other latent
variables, strictly noisy continuous senses, adaptive probing and finite
online handoffs. For a causal policy π put

    a_π(u)=E[its final ±1 answer | U=u],
    v_π=∫ a_π(u) (cos u,sin u) du/(2π).

Fair binary error is 1/2−(ρ/2)e_φ·v_π. In a rotation-closed hard resource
class with attained torque radius T_R=sup_π||v_π||, the known-φ optimum
is 1/2−ρ T_R/2. For statements about infima one can use approximating
rotations. Rotation-closed here means fixed rotations of a controller are
implementable with the same counted execution resources, e.g. by compiling
all needed variants into the fixed sensing/action interface and charging
their ROM and selector. A fixed digital deployment ADC not permitting
those rotations need not satisfy it. This reduction works for any
downstream controlled sequence, not just one read.

Calibration takes n independent observations W with density
1+κ cos(w−φ) relative to dw/(2π), 0<κ<1. They are independent of
x,U and of deployment conditional on φ. An M-bin physical ADC centered
at a_j=2πj/M has probabilities

    Pr(J=j|φ)=(1+ξ cos(a_j−φ))/M,
    ξ=κ sinc(π/M),   sinc t=sin(t)/t.

No raw angle survives the ADC. Export the histogram c of n bin readings.
It has at most binom(n+M−1,M−1) labels. Calibration can stream counters
(≤ M ceil(log2(n+1)) bits, plus input and any clock/control), or store the
two three-bit inputs in the numerical example. The decoder stores a
finite table of selected precompiled controllers. Count the certificate
and any live state while they coexist. Under the uniform phase prior
define P_c(φ)=Pr(c|φ), q_c=∫P_c and u_c=∫e_φ P_c/q_c; integrals use
normalized Haar measure. The controller does **not** calculate the
real posterior or read φ during execution. Off-line polynomial bin
integration gives finitely many directions and magnitudes for the ROM.

P_c has trigonometric degree ≤n; the response has degree ≤1.
Rotating by 2π/M permutes histograms and rotates their posterior
directions. Choose a rotated torque-maximizer along u_c, and an
uninformative constant answer when u_c=0 (it has zero torque; for a
per-truth version use an admissible fair decision instead). The risk is
M-periodic in the sense of angle shift 2π/M, with degree ≤n+1, so is
constant when M≥n+2. Uniform-prior Bayes lower bound for every
calibration/decision rule reading those same n ADC samples follows by
conditioning on the sufficient histogram; the per-certificate torque
has radius ≤T_R. Thus the exact minimax fair error is

    1/2−(ρ/2) T_R γ_{n,M},     γ_{n,M}=Σ_c q_c ||u_c||.           (1)

The factor is independent of the downstream resource class. For any
fixed time/memory/cap vector one needs precisely the torque threshold
given by (1); the oracle controller can be reused, but never for free
as an uncharged parameter input. For a continuum κ or ρ interval,
the single-read rule below is amplitude-independent, so minimax
gain uses the interval's lower endpoints. For n=2 the posterior
direction is proportional to e_{a_i}+e_{a_j}, independent of κ; numeric
weights and the budget allocation in §5 are not asserted amplitude-free.

**Aliasing is real.** M=3,n=2 with complete count export yields the same
posterior directions e_i on repeated bins and −e_k if k is the missing bin
of a distinct pair. For unit-radius torque, the directional gain is

    C(φ)=2ξ/3−(ξ²/12)cos(3φ).

Indeed z_i=e_φ·e_i satisfy Σz_i=0, Σz_i²=3/2, Σ z_i³=3 z_1 z_2 z_3 and
z_1 z_2 z_3=cos(3φ)/4. Summing self and distinct-pair probabilities times
their chosen signed projections gives the formula. This is also minimax,
not just a bad choice of posterior policy. The discrete prior uniform
on the three bin centers makes the minimax candidate Bayes-optimal:
its unnormalized conditional direction for (i,i) is
(ξ+ξ²/4)e_i, and for (i,j), i≠j, it is (−ξ/2+ξ²/4)e_k. They point
in the same chosen directions and the prior is supported at worst φ.
The exact minimax factor is therefore 2ξ/3−ξ²/12, below the pooled
uniform prior value 2ξ/3.

## 4. Irreducible finite export despite consistent model learning

Fix K final certificate labels, allowing any calibration algorithm.
At every phase, the convex combination of its K torques projects no
higher than the best among those K fixed torques. Some phase is at least
π/K from all their directions (largest uncovered gap). If K≥2 this
bounds worst gain by (ρ/2) T_R cos(π/K); for K=1 the bound is zero
after allowing the uninformative answer. It includes K=2, where two
antipodal directions cannot beat guessing uniformly. No amount of
calibration restores the known-model risk with finite K at nonzero torque.

The bound is asymptotically sharp for every fixed K≥2. A fixed M≥3
ADC supplies E e_{a_J}=(ξ/2)e_φ by root-of-unity cancellation. The
sample mean has expected squared distance ≤1/n from this mean.
Normalize and export the index of the closest regular K-direction
to the estimate. A fixed choice at the zero mean is harmless:
the normalized direction's expected Euclidean error is ≤4/(ξ√n)
by the triangle inequality for normalization. A regular K-direction
has projection ≥cos(π/K) on the estimate, so uniform gain is at least

    (ρ/2)T_R [cos(π/K)−4/(ξ√n)]

(or use guessing if larger). Runtime only updates a digital finite
histogram; a finite compiled certificate table can do the final mapping.
Thus finite-resolution calibration **is consistent**, while export
capacity causes a permanent resource gap. Near the oracle the unavoidable
factor loss is order K⁻² from 1−cos(π/K). For perfect finite-K feasibility
a statistical learner, parameter estimate, or larger optional read budget
alone is not enough.

For **one** calibration observation the minimax factor is exactly
κ K sin(π/K)/(2π) for K≥3, even compared against arbitrary continuous
raw calibration gates with K outputs. Conditional on raw w, the
posterior mean is (κ/2)e_w and w is uniform under the uniform phase prior.
The mean support function of K points in the unit disk is at most
(K/π) sin(π/K). To prove this, replace the points by boundary points
without decreasing the maximum average support (convex in each point);
for successive angular gaps Δ, the support integral is Σ sin(Δ/2)/π,
then apply concavity with ΣΔ=2π. The regular K-sector ADC and corresponding
rotated torques attain this average and have constant risk by §2's
no-alias condition. For K≤2 the minimax gain is zero by the geometric
converse. Thus the optimal raw single-read performance is matched with one finite
physical sector gate.

## 5. Why the certificate must encode confidence, not just a direction

To expose a true cross-stage resource effect, use a two-live-read instance
with expected read budget. Deployment first chooses a fixed probe reference
β based on C. The latent downstream sign is S=sign(cos(U−β)); it remains
unobserved. Given S, the first read and optional second read are
independent with densities 1+S ρ₀ y relative to dy/2 on [−1,1],
0<ρ₀<1. All later physics depends only on S. This is an orientation
action, not a query returning U or φ. It can be physically addressed
by the finite precompiled reference menu. After the first value, continue
with one of r finite labels or answer; the value itself is discarded.
Conditional on C and fair x, S is fair. The correlation is

    E[x S | φ,C] = (2ρ/π) cos(φ−β).

If the base sign estimator has fair error e, the main risk equals
1/2−(ρ/π)cos(φ−β)(1−2e), by the binary channel composition.
Take as base the exact sensing-only formula proved in the preceding
transfer package (ACTIVE.md). For optional read probability s, its
optimal fair advantage is

    A(s)=(ρ₀/2) [1+s−s²+(1−1/r²)s³/3],
          0≤s≤L=r/(r+1),

and saturates at L. The rule continues on |Y|≤s in r equal intervals
and uses the interval mean as the second response offset. Its read rate
is s for either sign. For a brief independent derivation of the
needed lower bound, affine first-stage moments are fixed-mass interval
extremized by sorting terminal response means. If l,w are stop masses,
t_j live masses of sum s and c=l−w, the optimized signed-score bracket
above 1 is at most s−s²+s³/3−Σ t_j³/3−(1−s)c². Jensen and the
centered equal intervals give equality and the formula; maximizing
over s≤budget caps it at L. This is a fair-prior bound, so applies
when individual certificate branches spend above the overall cap.

With digital counts as above, put z_c=||u_c||. For *one common controller*
under aggregate per-model read cap b, the exact fair minimax error
when M≥n+2 is

    1/2 − (ρ/π) max_{0≤s_c≤L, Σ q_c s_c≤b} Σ_c q_c z_c A(s_c).   (2)

Lower bound: conditional on the full ADC histogram, no subsequent
recognizer of S can have absolute correlation above A(s_c), and the
uniform-prior optimal angle is its posterior direction or opposite.
Average cost of any feasible policy is ≤b; granting the full histogram
to the comparator only enlarges its allowed policy family. If a controller
chooses β via private coins independent of the held-out world after C,
condition on them and use concavity of A to replace budget mixtures
in the upper bound by their mean. More generally any order/transient
statistic of the ADC samples has no extra phase information given counts.

Construction: use the posterior direction and the optimal s_c.
It is a single finite certificate-indexed controller. Choose s_c by
one common nonnegative price λ: s_c=0 when z_c A'(0)≤λ; for a
positive interior allocation solve z_c A'(s_c)=λ; at zero price
saturate at L for z_c>0. Zero-posterior cells need no second read or orientation: answer +1 iff
|Y|≤1/2 on the first affine receipt. The odd tilt integrates to zero on
the symmetric band, so this is an exactly fair decision for either S,
independent of β and without an extra coin.
A is increasing and strictly concave before L, so λ meets the budget
unless all informative cells are saturated. The supporting tangent
proves optimality by summing the priced inequalities. This use of a
posterior norm is a design-time allocation in a finite table, not free
posterior storage. The chosen allocation respects rotations. The risk
has degree ≤n+1, and reads (because symmetric for each S) degree ≤n;
both become constant in φ. The achieved risks and budgets are also
the same for each x, by symmetry of the downstream sign estimator.
No constraint requires a realized per-trajectory read count below two.

### Digital confidence counterexample, with exact optimal allocation

Take n=2, M=6, ξ=1/2 (there exists κ=ξ/sinc(π/6)<1), r=2 and
b=3/400. Calibration raw angles are never stored. The histogram types
are index cyclic distance 0,1,2,3. Their total prior masses and
posterior norms are exactly

    q = (3/16, 17/48, 5/16, 7/48),
    z = (4/9, 4√3/17, 4/15, 0).

This follows by multiplying the two likelihood lines: prior mass is
proportional to 1+ξ² cos(a_i−a_j)/2, and the posterior numerator
to ξ(e_i+e_j)/2. Types 0 and 2 share the *same* six posterior
directions, equally likely in those directions under the prior,
but their norms differ. With full counts the optimum spends s=1/25
on type 0 only. Indeed with F(s)=2A(s)/ρ₀ the normalized price is
(4/9)F'(1/25)=2303/5625, strictly above the other positive weights.
The value inside the max in (2) is

    (ρ₀/24)(2+√3+2401/62500).

If only the exact posterior **direction** is exported (and a zero
flag), types 0 and 2 fuse into mass 1/2 with mean norm 1/3, and
no deployment action can condition on the missing type. Its posterior
direction still gives the correct phase estimate. The sharp optimum
now spends s=9/425 only on type 1. Its normalized derivative
(4√3/17)F'(9/425)>1/3, so the remaining types get zero. This produces
a strictly smaller advantage: F(1/25)−1>√3[F(9/425)−1].
Both controllers attain the corresponding Bayes values uniformly and
have exact per-φ budget b. Even exact best-direction calibration does
not transfer the optimal **timing** frontier. A finite added confidence
label suffices here; arbitrary posterior real storage does not.

The example uses a six-bin calibration ADC and at most 21 histogram
labels (5 bits), finite reference angles, comparator thresholds for
deployment and a binary handoff in the high-confidence branch. State
the comparator resource separately; fixed uniform deployment ADC
usually needs slack, and no bitwise physical calibration is claimed.
The formal spine checks the rational supports, conditional costs,
strict witness, overlapping-support obstruction and alias algebra.
General compact-group transport, integrals, Fourier cancellation,
true continuous read sorting and digital geometry are written proofs.
