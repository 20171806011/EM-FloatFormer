# Q1: detecting a known marker, an unknown waveform, and unknown background scale are different problems

**One quiet reference can be radically insufficient for a rare false-alarm
budget.** In the same finite orthogonal civil complex-baseband block,
known noise and unknown shape require normalized signal energy of order
$\sqrt{r\log(N/\alpha)}+\log(N/\alpha)$ to localize with fixed good
probability. If the span is the whole available signal block and its
noise scale is unknown independently per block, one true noise-only
reference per block can instead require order $rN/\alpha$. With none,
even finite positive normalized energy does not give uniform power
above chance. These are minimax results for stated physical and statistical
inputs, not Stage 14 receiver measurements.

## 1. Same observation budget; separately declared timing and shape

Observe $N$ scheduled nonoverlapping contiguous blocks inside an
otherwise empty recording. Each duration-$T_b$ block provides $m$
orthonormal complex baseband mode coefficients (e.g. a unitary set of
civil OFDM tone/burst modes on that sampling interval), plus $b_0$
simultaneous independently authenticated noise-only guard coefficients
if declared. Both compared detectors are offered this same
$m+b_0$ coefficients, observation duration and axis. A known span of
rank $1\le r\le m$ contains the event; the other $m-r$ coefficients
are then **certified empty under the entire admitted alternative**, not
merely small in one recording. They can be honestly added to the
noise guard budget $b=b_0+m-r$. If the allowed shape is the full
signal block, $r=m$, this extra calibration resource is absent.

At most one event occurs and fills one unknown **aligned** block.
Its complex vector $\mu$ on the active span has
$\|\mu\|_2^2=\lambda\sigma_i^2$ at the event block $i$.
$\lambda$ is total **normalized squared energy**, not an amplitude
or per-sample SNR. The two cases compared have the same $\lambda$
and, conditional on the same physical noise level, the same
amplitude energy budget. Under the null $\mu=0$. In block $i$
all thermal errors are independent circular complex Gaussians
with density $(\pi\sigma_i^2)^{-1}\exp(-|y|^2/\sigma_i^2)$
per channel, independent across blocks given their declared
scales. Scale is constant within the block and shared by its
true guard; there is no colored noise, CFO drift between samples,
unknown guard leakage or freely unaligned onset in the theorem.

- **Known marker, known phase:** $\mu$ is a known-axis positive mean.
- **Known marker, unknown phase:** same known template line, $r=1$,
  but any complex phase on that line.
- **Unknown shape:** any complex direction in the admitted
  $r$-dimensional span, including unknown phase and arbitrary
  superpositions of its modes. A finite dictionary of known distinct
  patterns is a special smaller alternative and does **not** inherit
  the full-sphere lower bound automatically.

The null budget $\alpha$ is probability of **any first alarm
on the entire empty $N$-block record**. A correct blind result is
a first alarm **during the actual event block and by its end**.
An alarm in an earlier or later block is not a correct answer;
offline detection using later data or presence-only scoring is a
different endpoint. Our attaining policy decides at each block end,
so its delay after that end is zero and from a known aligned onset
at the start is $T_b$. The lower bound gives the full block to
all algorithms by that deadline and allows arbitrary processing
or state carried from prior blocks. For repeated nonoverlapping
empty records this budget bounds expected false alarms per hour
by $3600\alpha/(N T_b)$, with $T_b$ in seconds; not by a rate
conditioned on a labeled positive clip. The centered comparator is
always given one candidate block, correct on event trials by design
and independently chosen on null trials, at local false budget
$\alpha$ for that record.

Unknown scales below means arbitrary positive **per-block**
$\sigma_i$, with the same normalized $\lambda$ specified for
every alternative. This deliberately prevents a long sequence
of unrelated noise blocks from becoming an uncharged calibration
for a new block. If the physical noise scale is common or has a
proven relation across blocks, or if absolute event energy is
fixed while arbitrary unbounded noise is admitted, those are
different statements. In particular the impossibility below
is not the trivial effect of taking $\lambda$ to zero.

## 2. Exact local ROC when noise is known

For a known marker and phase, the coherent real matched scalar
has level-$a$ power $\Phi(\sqrt{2\lambda}-\Phi^{-1}(1-a))$.
No unknown-phase result is implicit there.

For an unknown direction in the span (including rank 1), the
**minimax** level-$a$ test thresholds
$S=\|Y\|_2^2/\sigma_i^2$. Under the null $S$ has
unit-scale Gamma$(r)$ law; under any event direction
it has Gamma$(r+J)$ law mixed over $J\sim\mathrm{Poisson}(\lambda)$.
For example its moment generating function is
$(1-t)^{-r}\exp(\lambda t/(1-t))$, obtained by completing the
complex Gaussian squares; this is exactly the Poisson mixture.
Uniformly mix the unknown direction over the complex unit sphere
for the converse. With $(r)_k=r(r+1)\cdots(r+k-1)$ and
$(r)_0=1$, the resulting likelihood ratio is

$$
            e^{-\lambda}\sum_{k\ge0}
                  \frac{\lambda^k S^k}{k!(r)_k}.
$$

Rotational symmetry reduces the density to radius (or divide the
mixed Gamma density by the null Gamma density). The terms are
nonnegative, so it increases in $S$; by Neyman–Pearson, a
tail cutoff is optimal for this average alternative. The same
threshold has direction-independent power, giving exact minimax
rather than merely average power or a statement restricted to
conventional energy detectors. Denote its ROC by $F(a)$.

**Matching shape-dependent energy bound.** For the spherical
mixture likelihood $L_{\mathrm{mix}}$,
$\mathbb E_0 L_{\mathrm{mix}}^2 =
 E_{U,V}\exp(2\lambda\operatorname{Re}U^*V)$ for independent
uniform unit complex directions $U,V$. Expand in the first
coordinate after rotating $V$ to a reference unit vector.
Circular symmetry cancels off-diagonal powers and
$E|U_1|^{2k}=k!/(r)_k$ (normalized independent complex Gaussian
squared coordinates have Dirichlet$(1,\ldots,1)$ law, or use
the rank-1 value directly). Hence
$\mathbb E_0 L_{\mathrm{mix}}^2\le \exp(\lambda^2/r)$, and
also $\le \exp(2\lambda)$ by the real-part bound. Cauchy–Schwarz
implies any level-$a$ detector of power at least $p$ needs

$$
 \min\{\lambda^2/r,\,2\lambda\}\ \ge\ \log(1/a)+2\log p.
$$

Conversely a Gamma$(r)$ cutoff at
$r+\sqrt{2r\log(1/a)}+\log(1/a)$ has level at most $a$
by the Gamma Chernoff bound
$\Pr(S-r\ge y)\le \exp[-y+r\log(1+y/r)]$ and
$\sqrt{2z}+z\ge\log(1+\sqrt{2z}+z)+z$
for $z\ge0$ (equivalently $e^{\sqrt{2z}}\ge1+\sqrt{2z}+z$).
The event mean and variance are $r+\lambda$ and $r+2\lambda$.
Chebyshev therefore reaches any fixed desired good power below
one once $\lambda$ is a large constant times
$\sqrt{r\log(1/a)}+\log(1/a)$, uniformly for $a\le0.1$.
The lower bound matches that order at fixed high power. Rank 1
(unknown global phase of a known shape) scales as $\log(1/a)$;
the unknown-shape span can create a genuine square-root
dimension cost at the same total energy and observation time.

## 3. Unknown noise scale: exact pivot, and why wide-scale averaging is valid

For $b\ge1$ let $S$ and $B$ now denote **unscaled** energies
in the signal span and the genuine noise-only reference modes.
The denominator obeys $B/\sigma_i^2\sim\mathrm{Gamma}(b)$ and
is independent of the signal statistic. Use the ratio
$U=S/(S+B)$. Its null law is Beta$(r,b)$. Its alternative is
Beta$(r+J,b)$ with the same Poisson mixture $J$.
The likelihood ratio in the ratio experiment is increasing,
since the ratio of its $k$-component density to the null
density is $[(r+b)_k/(r)_k]\,U^k$. Therefore the exact local
level-$a$ ROC is the upper-tail test for $U$ with unknown scale,
not a test that estimates $\sigma_i$ once and types it as exact.

**Minimax among all tests, not just invariant ones.**
Use a *proper* uniform prior $\Theta=\log\sigma_i^2\sim[-M,M]$
and the spherical signal-direction mixture. For either hypothesis,
the angular variables are ancillary after mixing; by rotational
symmetry their conditional laws given the energies are independent
uniform directions, the same for both hypotheses. In coordinates
$(U,W)$, where $W=\log(S+B)$, this proper experiment satisfies
$W=W_0+\Theta$ for a scale-1 $W_0$ coupled to $U$. Conditional
on $(U,W_0)$ the shifted uniform and an independent
Uniform$[-M,M]$ differ in total variation at most
$\min(1,|W_0|/(2M))$. Its expectation tends to zero by
dominated convergence. Thus the joint true mixture approaches
the experiment consisting of the corresponding $U$ law and
independent nuisance variables with a common law. This does
not use an improper prior as a probability. A detector uniformly
feasible in scale passes the mixed size constraint, and its
uniform power cannot exceed the limiting optimal ratio ROC.
The ratio tail test attains that ROC uniformly.

If $b=0$ (no certified pure noise coefficient, including no
noise-only complement) use the same argument with
$U$ constant and $W=\log S$. The two limiting experiments are
identical: the exact local minimax power is $F(a)=a$, attainable
by an independent randomized decision. A known carrier phase,
an absolute external scale bound, or adjacent blocks
provably sharing the same noise scale can change this result.

**One reference gives an exact, very different energy curve.**
For $b=1$ the null CDF is $u^r$ and event component CDF is
$u^{r+k}$ at Poisson index $k$. At local size $a$ the cutoff
is $u_a=(1-a)^{1/r}$. Summing the mixed powers proves

$$
 F(a)=1-(1-a)\exp[-\lambda(1-(1-a)^{1/r})].
$$

Targeting a fixed local power $p>a$ needs exactly
$\log((1-a)/(1-p))/(1-(1-a)^{1/r})$ energy. This is
$\Theta(r/a)$ for $a\le0.1$ and fixed high $p$: the rare
false-alarm calibration tail, not loss of coherent phase
alone, drives the change of order. The ratio experiment
does get progressively more informative with many true
references; for example $B/b$ converges to the physical
scale and recovers the known-scale ROC as $b\to\infty$.
Copies of one reference do not increase $b$.

## 4. Exact causal allocation at a whole-record false-alarm budget

Given any of the local ROCs above, take $\eta_i$ to be the
unconditional **null probability mass of a first alarm in block
$i$**, and $s_i=1-\sum_{j<i}\eta_j$ the chance of surviving to it
under the null. The past under an event at $i$ is exactly the
null past, independent of that block conditional on its
admitted parameters or on the chosen independent mixtures.
An arbitrary history-dependent decision at the deadline,
averaged over histories without earlier alarms, is therefore
a randomized local test with size $\eta_i/s_i$. Its power
against the least favorable block distribution is at most
$F(\eta_i/s_i)$, so worst correct identification at block $i$
is bounded by $s_iF(\eta_i/s_i)$. Conversely a deterministic
sequence of local size thresholds achieves these same
quantities for the stated minimax ROC, in **all** event
directions and (where unknown) scale vectors.

For unknown scales apply the proper log-prior argument
independently across all $N$ blocks, under both the empty
record and each possible event location. For fixed finite
$N$ their product-law TV discrepancies tend uniformly to
zero over these $N+1$ alternatives. In the limiting ideal
ratio experiment the preceding randomized-history argument
is exact. False-budget perturbations cost no discontinuity
at $0<\alpha<1$: independent probability-$\alpha/(\alpha+h)$
gating at record start turns an $\alpha+h$ policy into an
$\alpha$ one with the same factor on correct alarms. Thus
this is an upper bound even for online policies learning
from arbitrary unlabeled old history, not a restriction
to a prechosen threshold class. It assumes a legal
covariance/scale model and does not condition the test on
true positive timing information.

Consequently a target worst correct-first-alarm probability
$q$ is achievable precisely by the following **minimum**
budget recurrence, if every step is feasible and final spent
mass is at most $\alpha$:

$$
    s_1=1,\qquad
    \eta_i=s_i F^{-1}(q/s_i),\qquad
    s_{i+1}=s_i-\eta_i.
$$

A step is impossible if $s_i<q$. For concave $F$ with $F(0)=0$,
its inverse divided by its argument is nondecreasing;
therefore the required mass for a fixed $q$ is nonincreasing
in survival $s_i$. Spending extra mass early only makes
later constraints harder, proving the greedy minimality by
induction. The simple finite-horizon bounds
$(1-\alpha)F(\alpha/N)\le q_*(\alpha)\le F(\alpha/N)$
follow by allocating absolute mass $\alpha/N$ to every block,
and by selecting a smallest-mass block and using concavity
on any policy. For the zero-information case $F(a)=a$ the
exact optimum is $\alpha/N$. The centered minimax comparator
has power $F(\alpha)$, not $F(\alpha/N)$.

This proves the stated known-scale energy boundary at
$a=\alpha/N$ and the one-reference $\Theta(rN/\alpha)$
boundary for a fixed target such as $q=.8$, $\alpha\le.1$.
It does not turn the square-root shape term into a scan
complexity claim or grant a right to use future data for
on-time localization. The exact formula is at a given
$\lambda$; the score cutoffs' local ordering does not need
$\lambda$, although optimal timing allocation can.

## 5. A same-budget illustration and a falsifier

All arms may use 16 received modes plus one certified guard
sample per block, over the same 100-block duration, with
$\alpha=.01$ and a required $\ge.8$ first alarm in the
correct block. The exact local laws bracket the needed normalized
energy using $F(.0001)=.8$ (necessary), and
$F(.0001)=.8/.99$ (sufficient):

| Signal knowledge / noise knowledge | Effective pure noise modes | Energy bracket (illustrative numeric inversion) |
|---|---:|---:|
| Known marker, unknown phase, known noise scale | scale already known | 12.6260–12.7749 |
| Unknown direction in all 16 modes, known noise scale | scale already known | 26.3728–26.6169 |
| Known marker, unknown phase, unknown noise scale | 16 (15 certified complement + guard) | 17.1127–17.3178 |
| Unknown direction in all 16, unknown noise scale | 1 (guard only) | 257,481.9949–264,080.5590 |

These are model probabilities, not RF dB measurements or a
recommendation for protecting any radio traffic. In a controlled
civil benchmark use one locked waveform/energy budget and the same
read time, then vary **the label information, allowed shape set, and
genuinely noise-only reference support** independently. An analysis
that quietly uses signal-bearing modes as null reference, pools
independently drifting gains, or counts duplicate guards as
independent can report a misleading discovery gain. If the signal
really comes from a small known dictionary, or the noise floor really is
stable and certified, the expensive unknown-subspace/scale result
should not describe it. Log false alerts across complete empty
parent intervals and verify source timing independently before
any blinded accuracy comparison.

The [known-preamble uncut I/Q study](https://github.com/20171806011/EM-FloatFormer/commit/3b43e7d46a92cad49659cb1dd7f275ad02b5db10)
handles CFO, packet synchronization and search costs. The earlier
[quantized blind timing contrast](https://github.com/20171806011/EM-FloatFormer/commit/d0f6398c316f96e8d31118b39b8c880c2a44bd01)
keeps a single given projection and two-level envelope. The
new distinctions are unknown shape across the whole span, exact
noise-reference identifiability and power (including one reference's
severe cost), and the nonlinear optimal causal allocation. Neither
toy model supersedes the instrumented continuous-search task.

## Reproduce and scope

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true UnknownEvent.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The standard-library independent checker tests 5,184 exact rational
one-reference moment/factorial cases and 8,968 rational LP vertex
candidates for the causal schedule on finite ROCs. The Gaussian
energy illustration uses floating numerical inversion of the
stated scalar laws, not empirical trials. Lean 4.19.0 checks ten
algebraic/finite declarations: dimension's rising factorial
control, nonnegative monotone mixture terms, one-reference
finite power factorization, scarce null mass and slot survival,
greedy dominance and the no-reference chance bound.
Continuous radial laws, proper log-scale TV approximation,
Gaussian inequalities and the full statistical minimax proofs are
written, not end-to-end Lean. No real scans, model calls, spending or push.
