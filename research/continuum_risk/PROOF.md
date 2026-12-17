# From a projection collision to actual continuum risk

## What changed

A noise-window crossing is now a genuine averaged-risk obstruction under
an explicit coupling condition on the ACTUAL encoder cells. The proof
controls repeated use of states, and produces a common query. It applies
to arbitrary measurable nonlinear readers. For tangent actions (and the
specified small perturbations), a fixed positive crossing mass gives
risk Omega(sigma^3/h)=Omega(r^(5/4)), much larger than r^2.

The condition is NOT proved for every encoder. Moreover the same complete,
continuous-source cache can fail with tangent actions but succeed at ALL
queries with action zero. Section 6 gives that counterexample and accounts
for its cost: coefficient9/8, so it is no improved upper bound. It excludes
silently dropping the action condition in the crossing argument.

A complementary new stability result has a matching coefficient1 when
endpoint actions differ by O(sigma), even with arbitrary encoders and
readers. The EXACT equal-action case was already inherited from A2 and is
not counted as new. Constants for growing action spread and a positive-mass
version are tracked in SHARED_ACTION.md.
The unrestricted continuum optimum remains in[7/8,1]; no limit is asserted.

## 1. Inherited experiment and quantifiers

Fixed baseline acf03eacdabb4c5337b425031281f5820259e715. Put L=ln2,
X=(s,v,z) in[0,L]^2 x[0,1], with density exp(s+v) in[1,4],
F(s)=s+exp(s), T_t=z-tF(s). The exact-state encoder sends M before
learning t in[0,1]. After t, one action a(M,t) in[0,1] is chosen before
one fresh read Y=v-a s+sigma Z, Z standard Gaussian independent of source
and all pre-read seeds. The decoder g(M,t,Y) is arbitrary measurable.
Risk R(t)=E[(g-T_t)^2], requirement sup_t R(t)<=r^2, sigma=sqrt(r).
This is not E sup_t and no extra observation is made in any construction.

All policies are jointly measurable. Outputs may be clipped to
[-F(L),1] without increasing risk; the interval has diameter<4. Thus
conditional risks and all integrals below are finite and Fubini applies.
Independent randomness is conditioned on first and averaged afterwards;
we never assert one seed simultaneously has all the original risk bounds.

Set h=sqrt(sigma)/2. Pairs below must share an anchor s0 and satisfy
0<=s,s'<=L, s,s' in[s0,s0+h], c=1+exp(s0) in[2,3]. Define
W=z-cv and R_s=F(s)-F(s0)-c(s-s0). Actual exponential Taylor bounds give
|R_s'-R_s|<=4h^2=sigma. No discrete surrogate replaces the source.

## 2. A measure of pairs with an explicit mass budget

Let pi be a finite measure on ordered pairs(X,X'), for fixed seeds, with:

1. Both marginal measures pi_1 and pi_2 are <=P, the actual source law.
2. Almost every pair has the SAME COMPLETE cache message, a common anchor
   as above, and |W'-W|<=sigma.
3. D=F(s')-F(s) satisfies 4sigma<=D<=3h, and A=z'-z satisfies
   D/4<=A<=3D/4. Let beta=pi(total).

These are properties of actual state mass, not dictionary candidates.
No lower density of each whole cache cell is assumed. One canonical
choice is: for each positive-mass cell C_m independently draw two states
from its conditional law, multiply their product measure by P(C_m), and
restrict to properties2--3. Before restriction both marginals equalP;
after restriction both are <=P. This works for arbitrary measurable
finite partitions. The construction does not require a measurable
argmin or a source-dependent sensing action.

Alternatively a message-preserving map with bounded Jacobian and source
density ratio supplies pi after scaling. Positive-volume example below
uses precisely this option. A finite positive-mass grid reproduction
can certify row/column budgets sum_j w_ij<=p_i, sum_i w_ij<=p_j.

For any nonnegative source loss f,

    integral [f(x)+f(x')] dpi <= 2 integral f dP.             (1)

This is the step that prevents pair counting from manufacturing evidence:
it is an ACTUAL measure theorem in PairBudget.lean, including maps of
both coordinate projections. The finite weighted form is also checked.
The same statement applies to the query-integrated source risk f(x).

## 3. A crossing has a positive-length dangerous query interval

For each pair define

    I(x,x')=[A/D+sigma/(2D), A/D+sigma/D] subset[0,1].        (2)

Its length is sigma/(2D). At every t inI,

    sigma/2 <= |T_t(x')-T_t(x)| <=sigma.                     (3)

There is no division by an action gap, and no finite query grid is used.
Both endpoints and the length ofI, (3), and the exact constant integral
are checked in Geometry.lean.

The exact original-sensor identity for ANY shared action a is

    c(mu_a'-mu_a) = (T_t'-T_t)-(W'-W)
                   +t(R_s'-R_s)+(t-a)c(s'-s).              (4)

If |a(M,t)-t|<=sigma/h onI, (3),(4) imply |mu_a'-mu_a|<=3sigma.
In particular this holds for a=t. Every pair uses the ONE action actually
selected for its complete message at the revealed query.

Let kappa=2 exp(-8)/sqrt(2pi)>0. On y in[mu-sigma,mu+sigma], the two
actual Gaussian densities with variance sigma^2 are at least
exp(-8)/(sigma sqrt(2pi)): distances to the means are <=sigma and<=4sigma.
For the common reader value d=g(M,t,y),

    (d-T)^2+(d-T')^2 >= (T'-T)^2/2.

Integrating the density-weighted inequality over that observation interval,
then enlarging to the full real line, proves for conditional noise risks

    R_t(x)+R_t(x') >= kappa*(T_t'-T_t)^2/2
                       >= kappa*sigma^2/8.                (5)

GaussianPair.lean checks the actual Gaussian density, BOTH integrations
(the finite interval and its domination by full loss integrals), and
all constants, for any reader with the stated integrability. This upgrades
the older pointwise-only Gaussian overlap kernel. The reader's Gaussian
risk is represented by the density integral; the complete protocol and
seed/disintegration assembly are still written, not an end-to-end Lean theorem.

Integrating(5) onI gives

    integral_0^1 [R_t(x)+R_t(x')] dt >= kappa*sigma^3/(16D).

Tonelli, (1), and D<=3h give

    integral_0^1 R(t) dt >= kappa*beta*sigma^3/(96h).        (6)

Hence sup_t R(t) has the same lower bound. For every strictly smaller
bound there exists ONE common t with larger total risk. No separate query
is selected for each hidden state, and the offending messages need not be
the same for all queries. The common-query inference is kernel checked.

On sigma=sqrt(r), h=r^(1/4)/2, a successful code satisfying these conditions
must therefore have

    beta <= (48/kappa) r^(3/4).                            (7)

A fixed positive beta is impossible at risk r^2. Short bad-query intervals
alone do not rescue such a cache: their integrated cost decays too slowly.
Constants are deliberately conservative, independent of r and messages.

## 4. Exactly what remains valid with completely free actions

Keep1--3, but do NOT assume the action is close to t. Define

    Lambda = integral dpi(x,x')
        length{t in I(x,x'): |a(M(x),t)-t|<=sigma/h}.

The same argument, now only integrating the eligible part of each window,
proves

    integral_0^1 R(t)dt >= kappa*sigma^2*Lambda/16.          (8)

This statement respects free message-dependent actions. A successful
protocol needs Lambda<=16r^2/(kappa sigma^2). There is no conclusion if
all these windows are avoided by the chosen actions. Obtaining either
positive Lambda or a storage penalty for avoiding it is the next missing
step. Formula(8) is written assembly from the checked pair/integration
kernels; it is not a separately fully formal operational theorem.

## 5. A concrete positive-mass cell criterion

Inside a complete cell, suppose its conditional (u=F(s),z) law assigns
probability at least p to EACH of two rectangles

    [u0,u0+D0/16] x[z0,z0+D0/16],
    [u0+D0,u0+D0+D0/16] x[z0+D0/2,z0+D0/2+D0/16],

where D0>=8sigma. Suppose also that the cell lies in one anchor and one
W-band of width sigma. Every ordered draw from the first rectangle to
the second satisfies the crossing conditions (with its own actual D).
The source is continuous throughout; the rectangles may contain many
fine grid cells and arbitrary measurable positive-density subsets.
Geometry.lean checks all ratios and margins. If such messages together
carry source probability eta, the conditional-product coupling has
beta>=eta p^2. Then(6) is a quantitative obstruction for their ACTUAL
mass, not for unused candidates of a first-cover dictionary.

We have NOT proved this criterion for the optimal translated-pattern
encoders in earlier stages. First-cover assignment can remove one of the
rectangles or make p tend to zero. This is an explicit unresolved input,
not an omitted inference or a proposed general lower bound.

## 6. A complete continuous-source cache that escapes by changing action

Here is a second, constructive test of the quantifiers. It works on the
same original compact source, all real t, one read, and sigma=sqrt(r).
Its coefficient is9/8 (worse than direct storage), so it is a counterexample
to an invalid converse upgrade, NOT a new efficient code.

Use full s-anchors [s0,s0+h), c=1+exp(s0), u0=F(s0),

    D=(F(s0+h)-F(s0))/2 in[h,3h/2],
    b=0 if F(s)<u0+D, else1,
    Ubase=F(s)-bD, Zbase=z-bD/2, W=z-cv,
    Delta=r/64, dW=D/64.

The complete cache is the anchor index plus the three integer floors
of (Ubase-u0)/Delta, Zbase/Delta, W/dW, and a mode bit.
Use Euclidean floors for negative coordinates. The final short anchor
is in direct mode, storing z,F(s) on the Delta grid and ignoring Y.
All source boundaries have assigned floor conventions. Full-anchor mode
has only two candidate branches, reconstructed from the quantizer midpoints:

    u_b=Uq+bD, z_b=Zq+bD/2, v_b=(z_b-Wq)/c, b=0,1.

Choose the ONE action a=0, observeY, choose the nearest v_b, and answer
clip(z_b-t u_b). Ties use b=0. The correct mean differs from its v_b by
at most (Delta+dW)/(2c); the candidate gap is D/(2c).
For all sufficiently smallr, Delta<=D/64. Therefore on

    |Z|<=D/(24sigma)

the chosen branch is correct: the combined mean/noise error is at most
D/128+D/24<D/(4c), since c<=3. The answer error is<=Delta uniformly for
EVERY real t. The Gaussian tail is at most
2exp(-D^2/(1152sigma^2))<=2exp(-1/(4608sigma)). Clipping bounds the
remaining squared error by16, giving

    sup_t R(t) <= (r/64)^2+32exp(-1/(4608sqrt(r))) <=r^2

for every sufficiently smallr. This is an all-scale eventual statement,
not a claim that the conservative guard is useful at every numerical r.
There are O(h^-1*r^-2)=O(r^(-9/4)) messages: O(1/h) anchors,
O(h/r) Ubase bins, O(1/r) Zbase bins, O(1/h) W bins. Thus coefficient9/8.
The final-anchor direct mode has O(r^-2) messages and does not change it.

### The very same cache genuinely fails with tangent actions

For each full anchor take states with u=F(s) in[u0,u0+D),
v in[L/4,L/2], z in[1/4,1/2]. For smallh, pair them by

    F(s')=F(s)+D, z'=z+D/2, v'=v+D/(2c).

Both states stay in the original compact source and the same anchor.
The branch flips but Ubase, Zbase and W are EXACTLY unchanged, hence
all complete cache labels are unchanged. This is not dictionary membership.
The map has Jacobian F'(s)/F'(s') in[2/3,3/2]; images of different
messages are disjoint. Source density is in[1,4], so pushing the restricted
source measure forward is dominated by6P. Scale the pair measure by1/6:
both marginals are <=P.

The lower-half s-length in each full anchor is at least D/3>=h/3.
Full anchors cover total length at least L/2 eventually. Therefore the
unscaled set has mass at least L^2/96, and beta>=L^2/576. Here A=D/2,
D in[h,3h/2], W'=W. Conditions2--3 hold eventually. With a=t, (6) gives
an actual unconditional continuum risk at least

    kappa L^2 sigma^3/(55296 h).

For this example there is an even stronger synchronized statement. Choose
ONE query t*=1/2+sigma/(2h), independent of the message and hidden state.
Since D in[h,3h/2], every paired answer gap lies in[sigma/2,3sigma/4].
The same Gaussian and marginal-budget argument, without query integration,
gives R(t*)>=kappa beta sigma^2/16>=kappa L^2 sigma^2/9216.
Escape.lean checks this common-query choice for all such D. Thus the
example's actual failure is Omega(sigma^2), although(6) is useful for
unsynchronized general cells.

No decoder improvement can remove that tangent-action lower bound.
Action zero avoids the particular crossing window near t=1/2 and lets a
nonlinear branch reader succeed with the identical cache. Pairing alone
therefore cannot justify keeping the same action in an unrestricted
lower-bound proof. The missing nuisance-coordinate storage costs bits;
this example does not say avoiding crossings is free.

Inverse-F existence/Jacobian, the complete quantizer/risk/count assembly,
and Gaussian tail integration are written steps. Escape.lean checks exact
branch/target/sensor identities, nearest-branch stability and target error.
The reproduction exercises the full encoder -> query -> single sensor
call -> reader API on continuous states, including paired states and
boundary cases. It is finite numerical evidence, not proof of (6) or its
positive source mass.
