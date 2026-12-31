# Pass 9 · Binary conversion with a prior fixed or unknown

**Verdict: PASS in the posterior-domain, optimal-tree experiment.** I checked [PC1–PC4](M1f_calibration.md), initially SHA-256 prefix 38D7A94EA44CF000, and the finite landmarks and endpoint wording in 95159392925B684A. I also checked the use of [RG4–5](M1e_regret.md) and the posterior support convention of [DR1](M1a_transfer.md). I did not assume that an arbitrary preassigned sensor has all posterior splits, or use an unresolved upstream result. The [independent verifier](../repro/check_referee_conversion.py) has no project imports.

## 1. Which quantity is minimized?

The single common number is the **conversion** $\lambda$, not the charge vector. The prior, compatible observations and nonnegative predictable charges can vary in the outer worst-case problem. The path bound is on the ratio between the two truth likelihoods at one leaf, not the oscillation of posterior log odds over all leaves. At fixed prior, putting $D=\Delta-\lambda I$, the regret of taking a maximizing information tree cannot exceed the range of $D$: any net information difference against the chosen tree is nonpositive. In the full domain select the two extreme splits as alternative, separately priced, one-read channels conditionally independent given truth, and charge each its information. Both tie for information optimum with stop, so the range is attained including ties. This argument does not reveal which world produced a reading and needs no conditional dependence. If ties at zero net are excluded one must distinguish a maximum from a limiting loss. PC2's two separate one-column examples do so.

For a direct check let $Y=1-2X$ be signed posterior bias, where $X$ is the posterior probability of class one. With the labels reflected as in PC1, $E Y=m$ and
$$
 \Delta=E(-Y)_+,\qquad I=E\Phi(Y)-\Phi(m).
$$
Ordinary bit loss is essential here. In the crossing regime the domain is $[-b,a]$, with $a=(x+m)/(1+xm)$ and $b=(x-m)/(1-xm)$, $x=\tanh(B/2)$. The endpoint chords of the two halves give, for every posterior law,
$$
 I\le(m+\Delta)\Phi(a)/a+\Delta\Phi(b)/b-\Phi(m)
   = S_B(m)+\kappa\Delta .
$$
Equality at zero gain uses masses $m/a$ at $a$ and $1-m/a$ at zero. Outside that regime the entire interval is nonnegative. Its two-point endpoint experiment is a symmetric sensor of conditional bias $x$ with output bias $mx$, so its information equals $\Phi(x)-\Phi(mx)$. Both computations coincide at $m=x$. Thus the no-gain term is an exact posterior obstruction, not a bound imported from a generally non-sharp continuity modulus.

The optimizer simplification in PC1 also survives the one-sided endpoint constraint. On the capped branch the divergence slope has numerator $\Phi(b)-\Phi(z)+(b+z)\Phi'(z)$, where $z\ge b$. If the slope is at most $\kappa$, then $\Phi(a)/a\ge z+z^2/(2b)\ge3z/2$. The bound $\Phi(a)/a^2\le\ln2<3/4$ forces $a>2z$, hence $m>z/2$ by $a\le b+2m$. The information of that pair plus $\Phi(m)$ is at most $\Phi(z)<m\Phi(a)/a$. This is before the zero-gain kink, excluding a strictly active tilt on the capped branch. Near $B=A_0$ with fixed biased prior the derivative lower bound has a positive numerator limit while $b\to0$. The $O(b^2)$ localization follows by dividing the $O(b)$ excess entropy distance by that derivative lower bound. At the limiting lower endpoint the divergence is $\ln[(p^2+(1-p)^2)/(2p(1-p))]=\ln\cosh A_0$. This verifies both PC1b constants, not uniformly down to $A_0=0$.

## 2. The common slope and strict gap

I attempted to enlarge the price width by simultaneously making the upper gain and lower information envelopes loose at the **same** prior. At $2\gamma=1/\lambda_B$, the previous chord inequality gives $D\ge-\lambda_B S_B(m)$ with equality, since $\kappa\le2g(q)<2\gamma$. The strict comparison $g(q)<\gamma$ follows by using the witness $\tanh g(q)$ in $M_B$; the upper comparison $\gamma<q$ follows from $g(2q)<q$ and the Legendre bound. In particular the fair-prior positive witness is admissible, not an unconstrained posterior outside the diameter. The Jensen bound uses $z=E|Y|=m+2\Delta$, not $|E Y|$.

At $m<z_0=\tanh\gamma$ the possible extra width above $\lambda_B M_B$ is bounded by $\lambda_B m(g(q+v)-\gamma)$. This is nonpositive, strictly negative for $0<m<z_0$, by evaluating $S_B$ at $z_0$ and using monotonicity of $g$. At $m\ge z_0$ Jensen forces the upper residual to zero. At $m=z_0$ equality of the width would force equality of the no-gain maximum there and simultaneously a strictly positive derivative, impossible at an interior maximum. This proves the upper bound without changing the order of the two optimization variables. The competing fair and no-gain witnesses give opposite strict inequalities for a lower and a higher price, confirming uniqueness. A strictly profitable harmful acquisition approaches the no-gain bound from below, whereas immediate stopping at a fair-prior information tie realizes the premature-stop bound.

For $z_0<m<x$ a slightly smaller slope still has $1/(2\lambda')<\operatorname{atanh}m$ and $2\lambda'g(q)<1$. It leaves the upper residual zero and strictly improves the negative-side width. At $m=0$ use the distinct unique slope of RG5b. For $m\ge x$ the local infimum is zero, not generally attained at a positive price. To rule out a sequence of local optima converging to the common value, only **upper** semicontinuity is needed: the feasible split graphs with finitely many atoms are closed on a compact ambient set; entropy differences are continuous on the support-degenerate boundary. Taking a supremum of differences at fixed slope over these graphs gives upper semicontinuity, which survives the infimum over slopes. The strict local gap therefore persists after maximizing over priors. At infinite diameter, $\Phi'(3/5)=\ln2$ and $(3/5)\ln2-\Phi(3/5)=\ln(5/4)$. The fair prior realizes the same optimal width; this is a genuine change at the limiting diameter.

## 3. Transition, limiting envelopes and units

For an independent monotonicity argument, with $s=q+v$ the factor $\cosh(2s-q)g'(s)$ in PC3 is
$$
 \frac{\cosh(2s-q)}{\cosh^2s}\,
 \frac{-\ln(1-\tanh^2s)}{2\tanh^2s}.
$$
The first factor is nondecreasing for $s\ge q$ by its log derivative. The second increases strictly by the positive power series of $-\ln(1-u)/u$. Thus the first branch of $S_B$ is strictly concave. Direct differentiation of $m\Phi(a)/a-\Phi(m)$ gives the same endpoint slope $-f(B)/(2\sinh B)$ as PC3; the verifier checks this against the hyperbolic form independently. In differentiating $f'/\sinh B$, the potentially negative term $-\coth B+B/\sinh^2 B$ is at least $-\tanh B$, so the sign-change argument is valid. The critical root is positive; zero is not counted. The small-$B$ expansion gives the fourth-order coefficient $-1/48+1/192-1/32=-3/64$ for $M_B$. Consequently $\gamma_B=B/2-B^3/12+O(B^5)$ and the coefficient for $U_B$ is $1/48-3/64=-5/192$.

I rederived the two limiting envelopes of PC4 via two-point mean-zero laws. Each law on $-i,j$ with $0<i,j\le1$ gives normalized information $x=ij$ and gain $T=i(j-r)_+/(i+j)$. At fixed $x>0$ maximize $x(j-r)_+/(x+j^2)$ over $j\in[x,1]$; the maximizing point can be taken as $\min(1,r+\sqrt{r^2+x})$. This gives exactly the two upper branches. Their derivatives agree at the join, and concavity ensures their upper bound survives mixtures. Finite mean-zero laws decompose into those pairs and zero by matching positive and negative first moments; compact moment reduction suffices. For the lower bound use the chord inequality in the chapter and the zero, $(-1,r)$ and $(-1,1)$ laws. Scaling the residual $D$ by $2/B$ changes its slope to $\lambda B/4$. The piecewise vertical-gap optimizer is at $x=\max(r,1/4-r^2)$ for $r<1$; it changes upper branches at $r=1/3$. Differentiation gives both price columns of the table and the maximum at $\sqrt2-1$. The endpoint $r=1$ has identically zero height and unique relaxed minimizing slope zero, not a unique maximizing coordinate.

The Taylor perturbation is uniform: the logistic derivative over the admissible logit interval differs from $1/4$ by $O(B^2)$, so a single inward shrinkage suffices for every limiting law. The entropy expansion changes normalized information by $O(B^2)$; the absolute-value kink changes normalized gain by at most the same order by Lipschitz continuity. The origin and a law with normalized information near one preclude unbounded optimal normalized slopes. Thus optimization preserves the uniform width estimate and the unscaled error is $O(B^3)$. The local versus common leading constants do not use the same normalization as a gain measured in nats.

## 4. Independent replay

    python -B -s -S -X utf8 repro/check_referee_conversion.py

    PASS PC1-4: 60 posterior envelopes, 14400 normalized pairs; critical diameter in (1.517886336690511571,1.517886336690511572)

I also ran the separate arithmetic probe on this script; it returned 44,385 observed expressions and no floating result. The binary log enclosure reduces a rational argument by powers of two into $[1,2]$, then uses 64 odd terms through degree 127 of $2\operatorname{atanh}z$ on a $2^{-190}$ grid. The tail is at most $2/(129\cdot3^{129}(1-1/9))<2^{-190}$. Monotone bisections retain both endpoints; the maximum of $S_B$ at an interior root uses its value at the left bracket as a lower bound and its tangent there as an upper bound. The critical number is isolated in the rational coordinate $\exp(B)$; the script tests the printed PC3 decimal cutoffs directly and independently encloses the common and fair prices at $B=\ln3$.

For the positive residual I did **not** use the PC2 Jensen upper bound as the optimum on the clipped branch. Up to additive constants the objective is the mean of $|Y|/2-\lambda\Phi(Y)$. When the negative maximizer is unavailable ($0<b<z_0$), solve for the positive point $y$ whose tangent passes through $-b$:
$$
 D(\mathrm{Ber}((1+b)/2)\Vert\mathrm{Ber}((1-y)/2))=2\gamma b .
$$
Its left side increases strictly with $y\ge0$ and the root lies between $b$ and $z_0$ by strict convexity of $\Phi$. The line supports the positive side by concavity and the negative side because its slope is positive while the objective decreases from $-b$ to zero. For $m<y$ use that endpoint and contact point, otherwise use the deterministic posterior (the tangent at $m$ supports both sides). The other branches use symmetric posteriors or zero gain. For the negative residual the verifier takes all corner pairs including zero when allowed. All four upper cases appeared. Values for six exact likelihood caps, three fixed-prior first crossings and three small apertures agreed with the analytic bounds. None of the finite comparisons substitutes for a limiting or all-priors proof.
