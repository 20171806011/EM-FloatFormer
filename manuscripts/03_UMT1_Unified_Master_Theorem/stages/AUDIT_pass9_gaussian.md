# Pass 9 · A joint failure on actual Gaussian pilots

**Verdict: PASS for UM1a under the UM1 observation and edit protocol.** The two relaxations pass strictly and the joint gain misses the target strictly, in either order, even with a full bank word and sign word available. This is a failure of the *conjunction of scalar tests*, not a failure of the UM1 criterion. I checked the density, quantifiers, budgets and orientations independently and give a second set of rational bounds below. No numerical approximation to a Gaussian integral or optimizer is needed.

**Review boundary.** SHA-256 prefixes of the inspected staged sources: M3j_master_law.md EE5A65DE7B124D8E (UM1, UM1a, scalar test in UM2), M3b_physical_joint.md F4D720D44887BFF8 (GX1), M3c_shared.md 1CA7C2EEFBF31723 (SC7b), M3d_interleaved.md 9652ED650C2B2390 (FI1), M3h_linear.md 230D97C21A59666C (SL3). I do not infer any finite-resource order law from this counterexample.

## 1. Does the negative example survive the full experiment?

At every positive even $n$ take $D=n/2$, so that $B=\mathcal L$. Take $K\ge d\ge2$, $H\ge d$, and **per-pilot** energy $1/K$. The old bank and calibration conditions are satisfiable at finite rate: take the clean bank words and calibration signs, no panel purchases, both old votes exact. This also makes all $K$ pilot slots available under either schedule. Every pointwise cap specified in UM1a is realizable, for example by $\rho_{\rm edit}=1$, $\sigma=\lambda$. The radius-only test drops the leakage constraint, and the energy-only test allows unit pointwise amplitude. Each uses a valid symmetric experiment: on the full sign records attach the oriented scalar reports below using a fixed pair of sites per parameter axis in SL3, not a parameter chosen after observing the record. The axis partner alone receives leakage equal to the report energy. Thus both relaxed achievements are genuine, not just two necessary inequalities satisfied by a fictitious posterior.

For necessity in the joint problem I tried allowing unequal policies and a pilot-dependent old vote. Reveal all the *potential* pilot data and the independent nonpilot primitives, including the calibration signs and the data needed to simulate the original policy, but not the latent frame or its noise. The vote is now known and has modulus one. The resulting posterior magnitudes are identical at every site. The minimal energy $t$ for gain $U$ under the cap in this enlarged experiment is common, even if the original design used unequal energies. The SL3 column projection then requires $nt/(t+\mathcal L)\le n/2$, i.e. $t\le B$. Conversely an optimizer of the radial problem is realized in the fully stored construction. Extra randomness cannot improve that scalar optimum: orient toward the posterior mean and average the amplitude conditional on its magnitude. This preserves the cross term, decreases energy and preserves the cap. Thus failure of the joint radial problem excludes all admissible designs, not just the paired-axis realization. The assertion is at the specified $K,\Gamma$ and features class; increasing total pilot energy is a different experiment.

## 2. Pilot normalization and the compact ranges used for the proof

Let $Y$ be the sum divided by $\sqrt K$, not the average. Given $g=\pm1$, $Y=g+W$ has proper complex noise of complex second moment one; $R=\operatorname{Re}Y$ has conditional variance $1/2$. The log likelihood ratio is $4R$, hence $V=|\tanh(2R)|$. Folding $X=|R|$ gives exactly the stated density: the factor $1/2$ in the prior is canceled by folding the two symmetric rows. $V$ has support closure $[0,1]$, but is almost surely in $(0,1)$, which is why positive-measure intervals are essential. The lower bound in SC7b applies since $K\Gamma=1$. In fact retaining just the real projection gives
$$
       1=(E gR)^2=(E[R\,E(g\mid Y)])^2\le(3/2)A.
$$
The stated $A\ge1/2$ is conservative. With $U=9223/25600=A(2c-c^2)$ this strengthens the bracket to $a=1/5<c<b=1/3$.

On $1/3\le X\le1/2$, use just the first density summand, $e^{-4/9}>1-4/9$ and $\sqrt\pi<2$. The mass exceeds $5/108$. Here $1/2<V<4/5$, since $e^{4/3}>1+4/3+8/9>3$ and $e^2<9$. Thus $1-A>1/60$. Writing $d'=10^{-4}$, $\epsilon=10^{-15}$ as in UM1a, we obtain
$$
 c^2-B> a^2/60-\epsilon>2d',\qquad
 B/A<b^2+3\epsilon/2<1/4,\qquad U-Ac^2>2(2/3)a(1-b)>\epsilon.
$$
In particular $0<B<\min(\lambda^2,U)$. The $c$ here is the local posterior scale of UM1a; the symbol in UM2's scalar formula would give $\sqrt B$.

## 3. Separate gains and joint obstruction

1. The energy-only optimum is $2\sqrt{AB}-B$, by Cauchy–Schwarz, with aligned report magnitude $\sqrt{B/A}\,V<1$. The gain at $Ac^2$ is $U$ and the derivative $\sqrt{A/B}-1$ stays above one. Consequently the test passes by more than $\epsilon$, and the scalar necessary expression $(U+B)/(2\sqrt{AB})$ lies strictly below one. This expression can be evaluated outside UM1's feasible region; UM2's two-sided rate estimate cannot be applied there.
2. At cap $c$ the gain difference between clipping $V$ and the feasible $cV$ is nonnegative everywhere. On the interval above it is $c(1-V)[(2-c)V-c]>(a/5)(1-3b/2)$. The bracket is increasing in $V$ at fixed $c$; using unrelated endpoint bounds on its two terms would lose the margin. Reducing the cap to $\lambda$ loses at most $2d'$ by the derivative of the clipped gain. The strict margin is greater than $49/67500>1/9000$.
3. For the joint problem, completing the square with price $1/c-1$ gives the exact identity
$$
 E(2V f-f^2)-U=(1/c-1)(E f^2-Ac^2)-E[(f-cV)^2]/c .
$$
Use a different tail interval from the manuscript: on $5/2\le X\le3$ the probability mass exceeds $1/324$ by the first density term, $e<3$, $\sqrt\pi<2$. Here $1-V\le 2/(1+e^{10})<d'$ since $e>27/10$ by its degree-five Taylor sum. Therefore $cV-\lambda>(1-b)d'$. Every jointly admissible response misses $U$ by more than
$$
 \frac{(1-b)^2(d')^2}{324 b}-(1/a-1)\epsilon
 = \frac{(d')^2}{243}-4\epsilon >41\cdot10^{-12}.
$$
This is stronger than the stated $10^{-13}$. It does not require the energy constraint to bind at a joint optimizer. The manuscript's $[3,4]$ choice is also valid; its first density summand and $e<3$ give the required mass, and $(5/2)^{12}>2/d'$ suffices.

## 4. Finite arithmetic replay

I ran the following in memory with assertion-enabled CPython, bytecode and site loading disabled. The last three assertions also compare directly to the manuscript constants. Only scalar rational parts are checked by the code; the reduction and Gaussian inequalities are arguments above.

~~~python
from fractions import Fraction as F
from math import factorial
assert __debug__
beta = F(3,5)
z = 4*beta/3
U = beta**2 + (z**2-beta**2)/1024
assert z == F(4,5) and U == F(9223,25600)
d, eps = F(1,10**4), F(1,10**15)
a,b = F(1,5), F(1,3)
assert 2*a-a*a < U < F(2,3)*(2*b-b*b)
def pm(n,x):
    return sum(x**k/factorial(k) for k in range(n+1))
assert pm(5,F(1)) > F(27,10) and F(27,10)**10 > 2/d
assert pm(2,F(4,3)) > 3
s = (F(1,2)-F(1,3))*(1-F(4,9))/2
assert s == F(5,108) and s*(1-F(4,5)**2) == F(1,60)
assert a*a/60-eps > 2*d and 2*F(2,3)*a*(1-b) > eps
assert b*b+F(3,2)*eps < F(1,4)
margin = (1-F(3,2)*b)*a*s/5-2*d
assert margin == F(49,67500) > F(1,9000)
tail = (F(3)-F(5,2))/(2*3**4)
assert tail == F(1,324)
gap = tail*((1-b)*d)**2/b-(1/a-1)*eps
assert gap == d*d/243-4*eps and gap > F(41,10**12)
assert (1-F(3,2)*F(12,25))*a/(5*36)-2*d == F(1,9000)
assert F(5,2)**12 > 2/d and F(5,2)**4 > 3**3
assert 2*(d/2)**2/(2*3**9)-4*eps > F(1,10**13)
print('PASS:', U, s, margin, tail, gap)
~~~

Observed: PASS: 9223/25600 5/108 49/67500 1/324 2499757/60750000000000000.

No correction to the inequalities is needed. A small editorial clarification would be to spell out $B<\min(\lambda^2,U)\Rightarrow c_{\rm UM2}=\sqrt B$ before referring to the scalar power test; that inference is already justified by the preceding text.
