# Q1: how many real noise references recover known-scale discovery?

**The calibration budget has two scales, not one.** In the aligned,
causal civilian baseband discovery model from
[the pinned unknown-event result](https://github.com/20171806011/EM-FloatFormer/blob/6edf24b390c2c2e4f3c9ff78af93deec95a5b491/research/dec09_q1_unknown_event_detection/README.md),
let r be the dimension of the admitted unknown complex signal shape,
b the number of true noise-only coefficients in the same block,
and L=log(1/a), where a is the local empty-block false alarm budget.
To recover the **order**, not the constant, of known-noise-scale
energy, it is necessary and sufficient that b be at least a
constant multiple of **r+L**. In particular, a number of guards
of order log(1/a) is not enough for a wide unknown-shape span.
When b is below L, a genuine multiplicative exponential
penalty persists, with exponent exactly L/b.

## 1. Exact statement for the same physical inputs

The signal block has r independent circular complex Gaussian noise
coefficients, plus b independent contemporaneous certified pure-noise
coefficients, all with a common arbitrary positive within-block
noise scale. Different blocks may have arbitrarily unrelated noise
scales, so neither a previous block nor a copy of the existing guard
is a new calibration sample. An event is any direction in the fixed
r-dimensional complex span. Its total **normalized squared energy**
is λ, not its amplitude, average SNR per mode, or receiver power
consumption. For example, a known marker of unknown phase still has
r=1; a finite waveform dictionary is not necessarily the entire
rank-r sphere. A complement contributes to b only if it really is
empty under **every** admitted event. Treat r,b as positive integers,
with b=0 handled separately by the pinned result (no uniformly
informative local decision).

Let λ_*(r,b,a,p) be the minimum energy to attain worst-state local
power p at false-alarm size a in this model, using any randomized
test, with p∈(0,1) fixed and a≤min(0.1,p²/2). If the noise scale
is given for free, the pinned result is
$E_{\rm known}\asymp_p\sqrt{rL}+L$. With the b references instead,
uniformly over all r,b,a in the above range,

$$
\lambda_*(r,b,a,p)\asymp_p
\begin{cases}
\sqrt{rL}+L+r\sqrt{L/b},&L\le b,\\[2mm]
(r+b)e^{L/b},&L\ge b .
\end{cases}
$$

The two expressions match up to constants at L=b, including
$r\ll b$ and $r\gg b$. Here $\asymp_p$ means actual
two-sided constant factors depending at most on fixed p.
In particular the second line is **not** an unspecified constant
multiplying L/b in the exponent. A more precise tail law in the
strongly under-calibrated limit is

$$
\lambda_*=(1+o(1))\,g_{b,p}\,b
  {r+b-1\choose b}^{1/b}e^{L/b}
  \qquad (L/b\longrightarrow\infty),
$$

where $g_{b,p}$ is the p-quantile of $\operatorname{Gamma}(b,1)/b$.
This holds even if r and b vary jointly along the limit. With b=1
it becomes $[-\log(1-p)]r/a$, consistent with the earlier exact ROC.

For example, on a
hypothetical civilian recording with N aligned nonoverlapping
candidate blocks, α is the probability of **any first alarm in
the entire empty record**. A correct event alarm must be the first
and be issued by the end of the actual event block, not at a
later block. The pinned causal envelope for the best correct
localization probability is
$(1-\alpha)F(\alpha/N)\le q_*\le F(\alpha/N)$.
Use $a=\alpha/N$ and any fixed target $0<q<1-\alpha_{\max}$,
$\alpha\le\alpha_{\max}<1$; compare local powers q and
$q/(1-\alpha_{\max})$ to get the same energy order. Take a in the
declared rare range (or this narrower range for both powers).
Replacing $a$ by a fixed constant multiple only changes $L$ by
$O(1)$ and $e^{L/b}$ by a bounded constant for b≥1. A growing
multiplicative change of a need not be harmless. No result here
changes the already fixed acquisition duration, latency endpoint,
or finite-sample randomization rule.

## 2. Proof: a uniform null-quantile estimate

At physical scale one let $S$ be signal-span energy and $B$ guard
energy. From the pinned full minimax argument (spherical mixing
and a proper expanding log-scale prior), the minimax test thresholds
$S/(B/b)$ at $t=t_{r,b,a}>0$. This is an exact minimax test, not an
assumption excluding history, nonlinear or noninvariant alternatives;
the whole-record extension and conditioning on alarm survival are
in the pinned result. Under H0, $S\sim\operatorname{Gamma}(r,1)$,
$B\sim\operatorname{Gamma}(b,1)$, independently. Under H1 the
independent numerator is $\operatorname{Gamma}(r+J,1)$ mixed
over $J\sim\operatorname{Poisson}(\lambda)$, independently of B.
For this section write $R=r+b$, $d=t-r$; the symbol I below
is not the Poisson index J.

For $t\ge r$, the Gamma Chernoff rate is
$$
 I(d)=R\log(1+d/R)-r\log(1+d/r),\qquad
 I'(d)=\frac{b d}{(R+d)(r+d)} .
$$
Indeed tilt by $\theta=bd/(tR)$ in the centered contrast
$D=S-tB/b$. The normalization is $e^{-I}$, and the tilted
independent Gamma rates are $1-\theta$ and $1+\theta t/b$.
Their tilted means sum to R and satisfy $E_QD=0$. Consequently
$D_{\mathrm{KL}}(Q\|P_0)=I$. The Chernoff bound is $a\le e^{-I}$
and hence $I\le L$.

For the converse uniform in all r,b,d, a centered real linear
combination of these two independent tilted Gammas has fourth
moment at most nine times its variance squared: the central fourth
of one shape-k Gamma is $(3+6/k)$ times its variance squared,
and independent cross terms have coefficient six. Write V for
the variance of the centered contrast. Hölder interpolation yields
$E_Q|D|\ge V^{3/2}/(E_Q D^4)^{1/2}\ge\sqrt V/3$.
Its positive part has half that first absolute moment, and
Cauchy–Schwarz therefore gives $Q(D\ge0)\ge1/36$. This also
holds under the null at t=r. So $L\ge72\log2$ implies $t>r$
and, by binary KL on the event $D\ge0$,
$$
 L\ge I\ge L/36-\log2\ge L/72.
$$
This coarse comparison is used only when $L/b$ is bounded, never
to change the coefficient of L/b in an exponent.

**Moderate L/b.** Integration gives both
$I(d)\le b d^2/(2rR)$ and $I(d)\le bd/R$.
For $0\le d\le R$ it also gives
$I(d)\ge b d^2/[4R(r+d)]$. Put
$D_0=\sqrt{rRL/b}+RL/b$.
When $L\le b/32$, $4D_0\le R$ and
$(4D_0)^2\ge 4(RL/b)(r+4D_0)$, so the Chernoff
bound at $r+4D_0$ proves $(t-r)_+\le4D_0$.
For $b/32<L\le b$ use the global bound
$I(d)\ge b[\log(1+d/R)-1]$, obtained by writing
$I=b\log(1+d/R)-r\log((1+d/r)/(1+d/R))$ and
$r\log(R/r)\le b$. Then $(t-r)_+\le R(e^2-1)$
and $D_0\ge R/32$. The preceding upper bounds on I give
$d\gtrsim D_0$ when L is large. Finally
$D_0\asymp \sqrt{rL}+L+r\sqrt{L/b}$ for $L\le b$.

**Small number of references.** Put $n=r+b-1$ and
$v=b/(t+b)$. The exact null tail is
$\Pr(\operatorname{Binomial}(n,v)\ge b)$, by the integer
Beta shape identity (also checkable by differentiating the
binomial tail as a function of v). Its first term and
the expected number of b-element success subsets give
$$
 {n\choose b}v^b(1-v)^{r-1}\le a\le {n\choose b}v^b .
$$
Thus $t+b\le K$, and when $t\ge r$,
$$
 K e^{-(r-1)/t}\le t+b\le K,\qquad
 K=b{n\choose b}^{1/b}e^{L/b}.
$$
Here $(1-v)^{(r-1)/b}=(1+b/t)^{-(r-1)/b}
\ge e^{-(r-1)/t}$. The product formula for the binomial
coefficient gives $(n/b)^b\le{n\choose b}\le (en/b)^b$
(the upper bound follows, e.g., from $b!\ge(b/e)^b$ by
integration of log). In particular $K$ is between
$R e^{L/b}/2$ and $eR e^{L/b}$. If $L/b\ge3$ and L is
large, $d\ge K/e-R\ge R e^{L/b}/(4e)$. If
$1\le L/b\le3$, the smaller but adequate
$d\ge R I/b\ge R/72$ matches $R e^{L/b}$ up to a
constant. This bridge is important at $L\approx b$;
no large-offset approximation is invoked there.

## 3. Convert threshold to minimum event energy

Under H1, $D$ has mean $\lambda-d$ and variance
$r+2\lambda+t^2/b$. Choose
$A_0=\max\{(t-r)_+,\sqrt{r+r^2/b},1\}$. At
$\lambda=C A_0$ the variance is bounded by
$(4+2C) A_0^2$, and $\lambda-d\ge(C-1) A_0$.
Chebyshev gives any fixed p for large enough C
depending only on p. Both target expressions in §1
dominate the size of $A_0$ by the null upper bounds.

For the matching lower bound when L is large, first suppose
$d<K_p r$ for $K_p$ a fixed constant. If $\lambda\le d/2$,
the variance is at most $(1+K_p)^2(r+r^2/b)$ and
$d^2\ge 2(r+r^2/b)I$. Chebyshev bounds the power by
$2(1+K_p)^2/I<p$ for L sufficiently large depending
only on p. For $d\ge K_p r$ put $c=p/(4e)$ and
$K_p=8/(cp)$. The Gamma lower tail at $cb$ is at most
$(e c)^b\le p/4$ by the Laplace Markov bound.
On $B/b>c$, rejecting requires $S>ct$.
For $\lambda\le cp\,d/4$, the latter probability is
at most $(r+\lambda)/(ct)\le 3p/8$, by Markov.
So in both cases $\lambda_*\gtrsim_p d$.

There is no asymptotic-only escape at modest L. In the bounded
range of L not covered by these estimates, the pinned
known-scale converse already gives
$\lambda_*\gtrsim_p \sqrt{rL}+L$: its exponent lower
bound $L+2\log p$ is a positive constant fraction of L
when $a\le p^2/2$. Additionally the independent Poisson
increment representation $S_\lambda=S_0+W_\lambda$,
$W_\lambda\ge0$, $E W_\lambda=\lambda$, gives
$$
 F_\lambda(t)-a
 \le \|f_B\|_\infty (b/t)\lambda
 \le \sqrt{2e}\,(\sqrt b/t)\lambda.
$$
Indeed for b≥2 the Gamma density is maximal at m=b−1;
on the entire interval $[m,m+\sqrt m]$ it is at least
$e^{-1/2}$ times its maximum since
$\log(1+y/m)\ge y/m-y^2/(2m^2)$. The bound also
holds at b=1. Moreover $t\ge r/8$ for $a\le.1$:
Paley–Zygmund gives $\Pr(S_0\ge r/4)\ge9/32$,
Markov gives $\Pr(B\le2b)\ge1/2$, and the events
are independent, so the null tail at $r/8$ exceeds .1.
Since $p-a\ge p/2$, this proves the additional
$\lambda_*\gtrsim_p r/\sqrt b$. For bounded L it
supplies the third term in the moderate range;
if $1\le b\le L$ and L is bounded, the far-range target is a
p-dependent constant times r at most. This completes the
uniform result at finite as well as large L.

For the sharper far constant, as $L/b\to\infty$ the
binomial sandwich forces $t/r\to\infty$ and $t/K\to1$.
At $\lambda=z t$ for fixed z>0, the numerator divided
by t converges to z in probability: its excess mean is
$r/t\to0$ and its variance divided by $t^2$ is
$(r+2zt)/t^2\to0$. If b stays fixed along a subsequence,
the limiting power is therefore the continuous
Gamma(b,1)/b CDF evaluated at z. If b→∞ along a
subsequence, $B/b\to1$ in probability and the power
tends to 0 or 1 for z<1 or z>1, respectively.
The fixed-p quantile conclusions and monotonicity of power
in λ give $\lambda_*/t-g_{b,p}\to0$ along either case,
and hence generally by subsequences. The Gamma quantiles
are bounded away from zero independently of b by the
same Gamma lower-tail bound at a sufficiently small c.
This proves relative, not merely logarithmic, equivalence.

**Recovering the known-scale order.** Sufficiency follows from
the moderate line for b≥L and b at least a constant times r.
If a fixed constant lower bound on b/(r+L) permits b<L,
then $L/b$, $r/L$ are bounded and the far line succeeds
as well. Conversely, if b≥L and r≥L, the term
$r\sqrt{L/b}$ demands $b\gtrsim r$ to stay at a fixed multiple
of known-scale energy, while if r<L it is already enough
that b≥L. If b≤L, let x=L/b≥1. The ratio of the far
line to known-scale energy is at least a constant times
$e^x/x$ uniformly in r. Hence a bounded energy ratio demands
bounded x, i.e. $b\gtrsim L$. For r≥L it also bounds
$\sqrt{r/L}$ from the same far line, so $b\gtrsim r$ as
well. Constants in the converse can depend on the requested
fixed energy factor and fixed p. More observations can still
improve a constant even after the correct order is recovered.

## 4. An exact positive recurrence for planning the guard budget

You need not estimate the scale as exact or Monte Carlo the
rare null tail. Compute v directly from the Beta or binomial
null quantile. Set $A=\lambda v(1-v)$.
If $C$ given S is Poisson with mean $bS/t$, then the miss
probability equals $\Pr(C\le b-1)$: the survival function of
integer-shape Gamma(b) is exactly this finite Poisson tail.
The probability generating function is
$$
 H(z)= (1-v)^r e^{-\lambda v}
       (1-vz)^{-r}\exp\!\left(\frac{A z}{1-vz}\right).
$$
This follows from the known numerator Laplace transform
conditional on the Poisson mixture, including at huge λ.
Let $h_k$ be coefficients of $H/H(0)$ and let $g_k,j_k$
be the coefficients of that series divided respectively by
$1-vz$ and $(1-vz)^2$. Then
$$
 h_0=1,\quad g_{-1}=j_{-1}=0,\qquad
 g_k=h_k+v g_{k-1},\quad j_k=g_k+v j_{k-1},\quad
 h_{k+1}=(rv g_k+A j_k)/(k+1).
$$
Differentiating H proves the last step. The exact miss
probability is $H(0)\sum_{k=0}^{b-1}h_k$. This is O(b)
positive scalar operations per energy evaluation; the script
uses log-sums for illustrative floating point roots and an
independent formal expansion for exact rational coefficients,
not a finite truncation of the unbounded Poisson mixture.

Illustrative local p=.80: with r=4096 and L=20, b=20
needs energy 22,638 versus 447 for known scale (50.6×);
b=4096 needs 656 (1.47×). Conversely r=2 and L=60
needs 1,173 at b=15 (16.2× known scale), versus 130 at
b=60 (1.79×). These are model numerical evaluations,
not RF captures or learned-host performance. Use the reference
budget as a design gate: independently certify same-block
lineage, same noise scale, independence and no signal leakage
before claiming b; log each true reference, signal span
rank, and empty-record denominator. No extrapolation to
colored noise, signal-biased references, arbitrary unknown
time support, or shared/known noise scales across blocks.

## 5. Reproduction and proof coverage

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ReferenceBudget.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
# Optional numerical illustrations (SciPy 1.17.0)
python3 -B verify.py --numeric
~~~

Lean 4.19.0 checked six discrete declarations with axiom output
recorded. In particular the exactly scaled integer Bernoulli
tail is sandwiched between the first term and the b-subset
moment with the **same** power v^b, for arbitrary dimensions
and weights, by Pascal recursion. The kernel module also
checks a discrete Lipschitz telescoping lemma; it does not
formalize a continuous Gamma density bound. Independent
Python checks use binary-word enumeration, integrated rational
Beta densities, formal coefficient expansion for the positive
ROC recurrence, and rational tilted-rate identities. The
continuous probability, minimax transfer, exponential/log
limits and constants are written mathematical proofs, not
claims of kernel verification. No data were acquired.

