# M9: passive finite-memory filters can hide an unsafe feedback patch

**Result.** With a real causal FIR of degree at most $d$, all-band exact power and coherent DC still need not certify a patch between complex predictions. For a fixed local calibration band lying in the first half of the positive Nyquist band, **exactly $\lceil d/2\rceil$ predetermined interior complex pilots** are needed in the worst case, even with those power and DC receipts. If the exact power is available **before** selecting a pilot, then a single suitably chosen local complex pilot suffices in the noiseless model. Bounded phase/amplitude errors require a positive separation between the opposing gate labels; passivity alone cannot give a uniform margin.

## 1. What is being certified

Let $H(z)=\sum_{k=0}^d h_k z^k$ have real taps, $z=e^{i\omega}$ and $0\le\omega\le\pi$. With the time-delay convention $z=e^{-i\omega}$ it is conjugated, without changing power, reality/collision arguments or this real-part gate. Degree is **at most** $d$; delay or missing outer taps are allowed. The old and new complex predictions on a calibrated unit pilot are the real numbers $\tau-h$ and $\tau+h$, with $h>0$. They are frozen before evaluating the unknown receiver, not transmitter commands. The per-frequency squared complex error change is
$$
\Delta_H(\omega)=|H(e^{i\omega})-(\tau+h)|^2-|H(e^{i\omega})-(\tau-h)|^2
=-4h(\operatorname{Re}H(e^{i\omega})-\tau).
$$
The global gate accepts iff $\Delta_H(\omega)\le0$ at **every** scored frequency in $[0,\pi]$. The allowed extra coherent calibration frequencies are distinct interior points from a fixed local interval in $(0,\pi/2]$ with nonempty interior. Nyquist is scored but not in this menu. DC is already known coherently, and both arms have the exact power spectrum $P(\omega)=|H(e^{i\omega})|^2$. We do not pretend exact power is free: for a real degree-$d$ FIR it is a polynomial of degree at most $d$ in $x=\cos\omega$ (multiply taps to get the real autocorrelation and write each $\cos(k\omega)$ via Chebyshev). It can in principle be supplied by $d+1$ exact power readings at distinct $x$, separately counted; that interpolation may be ill-conditioned with ordinary noisy calibration. Common phase, physical units, and the assumed order bound are independent receipts, not inferred from a good single-frequency error.

Require a passive finite-memory receiver; the counterexamples actually have $\sum_k|h_k|\le1/2$, which implies $\|Hx\|_2\le\|h\|_1\|x\|_2$ and real causal finite support. Ideal passive realization is possible: split the incident amplitude into delay paths with complex-normalized branch gains $\sqrt{|h_k|}$, combine terminated delayed paths with signed gains $\operatorname{sgn}(h_k)\sqrt{|h_k|}$. Both the split vector and combine vector have norm at most 1, and their products are $h_k$. A conventional discrete-time FIR also realizes the input/output map; neither proves a measured joule figure, antenna efficiency, compute power or thermal/dissipation cost. Here passivity is an energy-nonexpansion constraint, **not** the same as the maximum per-frequency patch loss.

## 2. Sharp fixed-template obstruction, even with all-band power

For $d\ge1$, put $m_*:=\lfloor(d-1)/2\rfloor$. Lock $s=\kappa=1/4$, any $h>0$, and the single architecture gate
$$\tau= -\kappa+\kappa/(2\cdot4^{m_*}).$$
Now fix *any* $m\le m_*$ distinct coherent calibration tones $\theta_j$ in the declared local interval, with their positions chosen independently of the unknown power/response. Write $c_j=\cos\theta_j\ge0$, $L=2m+1$, and
$$
 A(z)=(1-z)\prod_{j=1}^{m}(z^2-2c_j z+1),\qquad
 S(z)=s(1+z^L)/2,\qquad H_\pm(z)=S(z)\pm\kappa A(z)/A(-1).
$$
These are degree $\le L\le d$. Reversing the $L+1$ taps leaves $S$ invariant and changes the sign of $A$ (each quadratic is reciprocal and $1-z$ is anti-reciprocal). On the unit circle $H_-(z)=z^L\overline{H_+(z)}$, hence **every power reading equals**, including at Nyquist and at frequencies outside the local calibration band. This uses conventional one-dimensional Fourier reversal ambiguity (see [Beinert and Plonka's ambiguity characterization](https://num.math.uni-goettingen.de/plonka/pdfs/Beinert_Plonka.pdf)), but forces the two alternatives to **interpolate exact complex pilots and disagree on a fixed safety gate**. Magnitude equality does not follow merely from agreeing at finitely many samples.

The factors of $A(-z)$ have nonnegative coefficients since $c_j\ge0$, so $\|A\|_1=A(-1)=2\prod_j2(1+c_j)\le2\cdot4^m$ and $A(0)=1$. Consequently $\|H_\pm\|_1\le s+\kappa=1/2$. Both filters agree with $S$ at DC and at each chosen $\theta_j$. There $\operatorname{Re}S=s(1+\cos(L\omega))/2\ge0>\tau$, so the patch **strictly improves** at every observed coherent frequency in both worlds.

For every frequency $\operatorname{Re}A\ge A(0)-\sum_{k\ge1}|A_k|=2-A(-1)$. Thus
$$\operatorname{Re}H_+(e^{i\omega})\ge -\kappa+2\kappa/A(-1)\ge -\kappa+\kappa/4^{m_*}>\tau,$$
so the patch is globally safe with strict margin in that world. At Nyquist $S(-1)=0$ and $H_-(-1)=-\kappa<\tau$, giving **strict harm** there in the other world. Extra magnitude evaluations cannot tell which world occurred, even if they densely cover the harmful band. The exact shared inputs also defeat every deterministic downstream computation.

Conversely if $m\ge\lceil d/2\rceil$, agreement at DC and $m$ distinct non-real unit-circle points gives $1+2m>d$ roots of the real polynomial difference, counting the conjugates. The filters must be identical; exact interpolation followed by minimization of $\operatorname{Re}H$ closes the gate. For $d=0$, coherent DC already suffices. This proves the count for the declared local band and fixed noiseless design. Counting real roots gives the upper bound for arbitrary distinct non-real pilot locations, but the **fixed-gate global-safety lower bound above** uses $c_j\ge0$ for its passivity and uniform-margin proof. It is not extrapolated to arbitrary complex receiver taps, a drifting response, or high-frequency-only calibration menus.

### Four-tap example

$d=3$, one predetermined local probe $\theta=\pi/3$, and the known coherent DC give
$$ H_+(z)=(2-z+z^2+z^3)/12,\qquad H_-(z)=(1+z-z^2+2z^3)/12. $$
At DC both are $1/4$. At the 60-degree probe both are zero. The actual gates use $\tau=-7/32$, $h=1/16$: both improve by $7/128$ there. At Nyquist the response is $+1/4$ versus $-1/4$, hence the error changes are $-15/128$ versus $+1/128$. Even at fixed nominal power, the sign of the late change is unknown. In this fixture $\|H_\pm\|_1=5/12$. The already-present power trace is the same (lag autocorrelation $(7,-2,1,2)/144$).

## 3. Select a coherent pilot from exact power, not just a pre-chosen neighbor

After receiving exact $P$ and DC, the set $\mathcal C$ of consistent real FIR candidates with bounded support is **finite**. If $P=0$ the receiver is the zero polynomial. Otherwise write $H(z)=z^jG(z)$, $G(0)\ne0$, $\deg G=q$ and $0\le j\le d-q$. The largest nonzero Laurent harmonic of $P$ is $q$, since its coefficient is the product of the first and last nonzero taps. On the exact Laurent polynomial, $z^qP=G(z)z^qG(1/z)$. Every possible root multiset of $G$ is a size-$q$ sub-multiset of a fixed degree-$2q$ polynomial, with conjugate symmetry for real coefficients. At each fixed choice, matching nonzero $P$ fixes the magnitude of the real scalar. Only two signs can remain; when DC is nonzero its coherent value fixes the sign, while DC=0 leaves a finite two signs before the new pilot. Pure delay is finite because $d$ is known, including the constant-magnitude case $q=0$. If unknown complex coefficients were allowed, the real-sign argument would not remove a continuous overall phase at a zero DC. Unknown/unbounded delays or uncertain/quantized $P$ also invalidate this finite-candidate proof.

Each pair in $\mathcal C$ differs at all but finitely many coherent frequencies (their polynomial difference is nonzero). Pick a local interior frequency avoiding the finite union of collisions. One exact complex pilot then identifies the filter, or just the gate. When $d\ge1$, zero extra probes cannot suffice for this gate, by the $m=0$ counterexample. In the four-tap example, the two possibilities after exact DC and power are the common quadratic $(z^2-z+1)$ times $(z+2)$ or $(2z+1)$, scaled by $1/12$: degree three with nonzero end taps leaves no extra delay, and the unit circle pair must stay together. At 90 degrees they give $(1-2i)/12$ and $(2-i)/12$ in the stated convention. Their separation is $\sqrt{2}/12$.

This is a difference between **one universal pre-registered deterministic placement** and a placement selected from the exact received $P$. A continuously randomized single site, ignoring $P$, also avoids a fixed $P$'s finite collision set with probability one in the ideal model. That per-spectrum almost-sure statement is not a uniform guarantee for every realized design, and supplies no positive tolerance to noise. For a finite pilot menu, check collision separation explicitly rather than applying the open-interval argument.

With a power-consistent candidate set already fixed and each allowed coherent complex report lying in the closed disk of radius $\eta$ about its predicted value, a single chosen frequency guarantees the correct gate label iff
$$ \min_{H_s,H_u\in\mathcal C\,:\,\mathrm{safe}(H_s),\,\neg\mathrm{safe}(H_u)}
   |H_s(e^{i\theta})-H_u(e^{i\theta})|>2\eta. $$
If no two labels occur no new read is needed. If the distance is at most $2\eta$, the complex midpoint is a common report, so equality fails. This is about **opposing gate labels**. Full filter recovery requires distance between all distinct candidates. In the concrete example the 90-degree site allows $\eta<\sqrt2/24$, assuming phase and gain bounded jointly in complex coordinates. Neighboring phases measured only up to independent arbitrary rotations cannot serve as these complex pilots.

**No uniform positive coherent-noise guarantee, even with exact power.** For $d\ge3$ keep the same locked negative threshold $\tau$, choose $b=-8\tau/9>0$, and take
$$H_\pm(z)=b(z+z^2)\pm a(1-z^3),\qquad 0<a,\quad 2b+2a<1.$$
The two filters again have reciprocal taps and equal all-band power and coherent DC. With $x=\cos\omega$, the unperturbed real part exceeds its minimum $\tau$ by $b(4x+1)^2/8$. The added real term $a(1-\cos(3\omega))$ is nonnegative everywhere, and equals $5a/16>0$ at the minimum $x=-1/4$. Thus $H_+$ is strictly safe globally and $H_-$ is strictly unsafe, while their pointwise complex difference is at most $4a$. For any common positive per-read error radius $\eta$, choose $a\le\eta/2$ and small enough for passivity. Each frequency has the same valid midpoint report in the two worlds, so arbitrarily many adaptive probes with such adversarial bounded error cannot guarantee separation uniformly over this class. The counterexample does not prevent conditional recovery from a verified margin or statistical averaging under a different independent-noise model.

## 4. What the field experiment must add

- Keep the gate at prospective fixed predictions and score both the **local measured** and **global withheld** checks. A calibrated complex probe must retain phase relative to the declared pilot, not only gain magnitude. The specific synthetic trap can be detected with a phase-sensitive independent reference within the local guard band, even though Nyquist is never probed coherently.
- A passive support certificate and adjacent sampled improvements do not justify applying an update everywhere. Either certify a sufficiently broad set of coherent responses at the specified order or choose a new probe by the opposing-candidate margin. With uncertain power or weak phase control, retain the ambiguity and abstain from a universal release claim. Minimum-phase is a stronger possible assumption: if candidates are zero-free on the closed unit disk in the delay variable, their ratio and inverse are analytic and equal-modulus on the boundary, hence both ≤1 in modulus, so the ratio is a constant sign fixed by nonzero coherent DC. Passive filters need not satisfy that assumption.
- This result is distinct from [M9's five-tone exact energy gate](https://github.com/20171806011/EM-FloatFormer/commit/38526246ce224764be48cb3d7f2afe757fd1dc9d), its [fixed subset solver](https://github.com/20171806011/EM-FloatFormer/commit/bac4dc44aff45b4eb6faed6b712f3efece2d7614), [the original M9 envelope replay](https://github.com/20171806011/EM-FloatFormer/commit/b496c3d8690f0a5983498ed699979d78ea6e1bb6), [U5's minimax transfer cone](https://github.com/20171806011/EM-FloatFormer/commit/67d3ff766277cc1e664b1a362955fb010e974b7b), and the [receiver spectral contrast experiment](https://github.com/20171806011/EM-FloatFormer/commit/942de5ff2f67361dbfddafb1494e24c45d9bb8ea). It needs no combinatorial bounded-step spectral path or empirical interpolation rule: a very low-order strictly attenuating convolution already supplies identical complete magnitude evidence, including outside the calibration band.

## Reproduction and proof scope

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version
lean --trust=0 -DwarningAsError=true PassiveBlindProbe.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Python uses exact rational arithmetic on tap vectors, complex quotients and unit-circle coordinates. It checks complete autocorrelation equality, complex local matches and alternative probing, strict loss flips, phase-retrieval factor/delay replay, and the common-report noisy obstruction. Lean 4.19 actually checked 15 declarations: scalar gate algebra/sign, **general all-lag autocorrelation invariance** under finite real-tap reversal in the scaled integer model, quadratic pilot reduction, the exact four-tap case (common DC and complex 60-degree pilot; discriminating 90-degree pilot; Nyquist and global sign inequalities), and polynomial arithmetic in the no-uniform-margin example. Continuous complex filter factorization, disk geometry, energy and model-to-physical receipt claims are written, not formally proved end to end. No `sorryAx`, external RF run, new acquisition, model call, or receiver power/energy measurement.
