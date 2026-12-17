# Q4: choose a pilot pair by its noise-normalized phase separation

One new tone can be useless even when two new tones give an exact verdict. In the example below, the tone with a larger nominal phase effect is not necessarily the better choice once the same unknown clock and the phase-error bounds are taken seriously.

## Model and the one-read test

Two prespecified complex channel hypotheses $H_0(k),H_1(k)$ are nonzero on the allowed tone grid. The receiver has a previously read reference at index 0. Within one calibration epoch the measured noiseless channel at integer offset $k$ is $g e^{ik\theta} H_j(k)$, with **one common** unknown nonzero complex gain $g$ and a common unknown phase slope $\theta$ (an effective clock/delay nuisance). Known pilot symbols have been divided out. This is a low-dimensional calibrated model, not arbitrary per-tone receiver distortion or a time-varying gain.

For exact observations and unknown unrestricted clock phase, one extra tone $k\ne0$ distinguishes the two hypotheses exactly when their normalized magnitudes $|H_j(k)|/|H_j(0)|$ differ. The unknown gain magnitude cancels, and the remaining observed relative phase can take any value under either hypothesis. If magnitude-ratio intervals with calibrated uncertainty are disjoint, the same magnitude rule is robust. With an independently valid clock prior of angular half-width $B$, a single phase measurement can also suffice: the two predicted relative phases each have radius $|k|B+\eta_k+\eta_0$ (endpoints interpreted on a circle). They separate exactly when their center distance exceeds twice that radius in this bounded-phase model. A narrow clock prior is independent evidence, not something inferred from the candidate itself before choosing it.

## Sharp rule for a pair of extra tones

Let the chosen offsets be distinct nonzero integers $a,b$. Set $d=\gcd(|a|,|b|)$, $A=a/d$, $B'=b/d$. For phases $p_0,p_a,p_b$ the primitive quotient is

$$Q(p)=(A-B')p_0+B'p_a-Ap_b\pmod{2\pi}.$$

Both nuisance terms cancel. This quotient is complete for the three phases: after subtracting the reference, any vector $(x,y)$ with $B'x-Ay=0$ on the circle has the form $(A\lambda,B'\lambda)$. To see this, choose integers $u,v$ with $uA+vB'=1$ and set $\lambda=ux+vy$; the two identities follow by substitution. Some $\theta$ has $d\theta=\lambda$ on the circle. The reference fixes the needed common phase. Dividing by the gcd matters: a nonprimitive combination may erase a real difference.

Let independent *adversarial bounds* on the three phase errors be $\eta_0,\eta_a,\eta_b$; no stochastic independence is assumed. The error in the quotient ranges over the full circular image of a linear interval, with radius at most $\pi$ and unsaturated radius

$$R=|A-B'|\eta_0+|B'|\eta_a+|A|\eta_b.$$

This image is exact under the product error-box assumption, and the quotient's complete fibers prove that it describes each possible observed phase triple, conditional on the anchor as well. If the two rival quotient centers have shortest circular distance $\delta$, their sets of possible reported phases are disjoint **iff $\delta>2R$**. If equality holds they touch; if the inequality fails, some observations leave both rivals compatible. This is the exact phase-only answer with an unrestricted clock and common error bounds. A tighter clock prior or independently reliable magnitudes can further separate cases, but should be credited as extra evidence.

## Concrete frequency-selective counterexample

Choose the direct hypothesis $H_0(k)=1$. Against it put a direct plus delayed path with relative coefficient $i\rho$, whose delay gives half a cycle per tone step $\Delta f$, i.e. delay $1/(2\Delta f)$ relative to the main path:

$$H_1(k)=\frac{1+i\rho(-1)^k}{1+i\rho}.$$

This is a complex two-tap civilian baseband response, normalized to the same reference at 0. Every integer-grid magnitude equals one, yet even and odd phases differ. Setting $\rho=\tan(\pi/8)$ gives phase 0 on even tones and $-\pi/4$ on odd tones. A single extra pilot can always be made identical by choosing a nuisance slope. The following pairs have different outcomes despite equal magnitudes everywhere:

| Extra pair $(a,b)$ | Circular quotient distance | Largest common extra-pilot phase error bound with **exact anchor** (strict) |
|---|---:|---:|
| $(-1,+1)$ | $\pi/2$ | $\eta<\pi/8$ |
| $(1,2)$ | $\pi/2$ | $\eta<\pi/12$ |
| $(1,12)$ | $\pi$ | $\eta<\pi/26$ |
| $(2,4)$ | 0 | Never separates these rival traces |

The wider pair (1,12) has the *larger nominal separation* but is much less robust than the short symmetric pair. If the anchor is as noisy as the extra pilots, the first two pairs tie at $\eta<\pi/16$; a better anchor favors the symmetric pair, a worse anchor favors the nearest one-sided pair. For an arbitrary secondary-path ratio, $\rho$ near zero or very large sends the odd-tone phase toward 0 or $\pi$, collapsing the distinguishing curvature. The decision is about these two hypothesized responses, not recovering a unique multipath geometry from an arbitrary spectrum.

## One-versus-two-read contract

Before measuring a candidate, declare the reference, physical frequency grid, fixed rival signatures, common calibration/gain epoch, non-null phase eligibility, and certified per-tone uncertainty including residual clock-model deviations. Count each extra pilot as one read: the pair here costs two **additional** reads after the already available anchor. If no one-read magnitude or prior-constrained phase test separates the rivals, choose a pair with maximal positive $\delta-2R$ among those allowed. Otherwise preserve both hypotheses or obtain a trusted clock/reference constraint; an answer from a phase near a null is not evidence. One shared clock and gain must cover both chosen samples, and independent per-view gains must not be silently substituted for it.

`contract.py` checks this phase-only pair policy on rational phases in turns, outputs the prospective margin and, when an actual triple is supplied, its exact compatible rivals under the model. It cannot verify hardware/calibration facts declared by the caller and is not a full complex-magnitude noise model.

    python -B contract.py --self-test | cmp - exact-check.txt
    lean --version
    lean Pilot.lean | cmp - lean-axioms.txt

The executable verifies 3,072 exact discrete orbit/fiber comparisons and the examples. Five Lean 4.19 declarations passed for gain/clock cancellation, a primitive integer reconstruction identity, single-read alias witnesses, distinct pair quotients, and nonoverlap of scalar intervals. The continuous torus and bounded phase-box proof is written above, not fully formalized. No `sorryAx`, acquisition, or model run.
