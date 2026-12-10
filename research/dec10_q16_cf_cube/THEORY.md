# A calibrated reference can be unobservable even when the cube quotient is complete

## Measurement assumptions, not a channel prediction model

Let $h_{a,t,k}\in\mathbb C^\times$ be a fully registered complex table across receiver chain $a$, emission time/index $t$ and subcarrier $k$. In this exact noiseless chart, the reported data may be
$$ y_{a,t,k}= h_{a,t,k}\ g_{a,k}\ x_{t,k}\ b_{a,t}. \tag{1}$$
Here $g_{a,k}$ can be a completely arbitrary **fixed** per-chain frequency response (not just an affine phase ramp); $x_{t,k}$ an arbitrary per-emission common Fourier factor applied across receivers; and $b_{a,t}$ a frequency-flat complex state per receiver and emission, such as an arbitrary constant phase reset in that frame. All are nonzero complex multipliers, with correctly aligned times, frequencies, identities, and a common source for all columns. This model excludes clipping, missing/null tones, time-varying per-receiver frequency slopes, physical OFDM change from appreciable symbol overlap, receiver-specific interference, skew with a changing physical channel, and arbitrary noise. It does not impose any functional relation between physical channels at distinct arrays. In the actual replay guard out low-energy values and use only unit phase; the measured difference between published static compensated and raw cubes is a consistency check, not proof that (1) holds exactly in the instrument.

Write $a_0,t_0,k_0$ for the reference chain, time and tone. Define
$$
C(h)_{a,t,k}=\frac{h_{a,t,k}h_{a,t_0,k_0}h_{a_0,t,k_0}h_{a_0,t_0,k}}
{h_{a,t,k_0}h_{a,t_0,k}h_{a_0,t,k}h_{a_0,t_0,k_0}}.
$$
It is a spatial-frequency ratio change over the two times. Every factor in (1) occurs in the numerator and denominator with equal multiplicity, so $C(y)=C(h)$.

### Exact maximality on the complete anchored grid

For two nonzero complex arrays $h$ and $h'$, if **all** anchored complex cubes agree, let $R=h'/h$ componentwise. Every anchored $C(R)$ is one. Solving explicitly for the remaining corner gives
$$
R_{a,t,k} =
R_{a,t_0,k}
\left(\frac{R_{a_0,t,k}}{R_{a_0,t_0,k}}\right)
\left(\frac{R_{a,t,k_0}R_{a_0,t_0,k_0}}
{R_{a,t_0,k_0}R_{a_0,t,k_0}}\right).
$$
The three parentheses including the first factor have precisely the index supports in (1). Conversely any such factorization gives equal cubes. Thus the family is a complete invariant for pairwise nonzero multiplicative gauges *on a complete anchored grid*. This is not a missing-tensor completion theorem, not a claim that **one** measured cube determines a whole array, and not a claim that retaining only the **phases** reconstructs all complex cube magnitudes. The same generic theorem acts on unit complex phases as its own group. There is no phase unwrapping or choice of complex logarithm. The Learner needs no D coefficients; the benchmark referee uses the two sealed D antenna/time/tone pairs to define one phase cube, not to perform a full complex reconstruction.

## What remains impossible; which physical reference would suffice

Let two antennas, two times and two tones be indexed 0/1. World flat has every physical $h=1$ and no receiver drift. World drifting has $h=-1$ at $(a,t,k)=(1,1,1)$ and $h=1$ at all other entries, compensated by an equal sign drift at that corner in the measurement chain. Equivalently set just chain 1 at the later time to have a phase ramp whose increment between the two selected frequencies is $\pi$, anchored at the lower tone (all other gain/motion effects are fixed). This gives exactly the same full reported tensor, even if all visible arrays and **all measured hidden D entries** are disclosed. Both worlds also give the same old calibration and later one-tone (lower anchor) coherent reference. Yet their physical cubes are opposite points on the unit circle. A phase-ramp shift of $\pi$ corresponds to 40 ns across the 12.5 MHz separation in this pilot; this is a synthetic counterexample, **not** a claim of 40 ns drift in the source material. The shift is small relative to the nominal 20.48 microsecond useful OFDM symbol and can also be specified as an abstract matched fractional delay at these tones. For any prediction with real projection $v$ on the axis joining the phase alternatives, its losses on the two worlds are $1-v$ and $1+v$; at least one is $\ge1$, and uniformly randomizing the world gives mean loss one even for a stochastic prediction. Exact reported cube invariance therefore is not unconditional access to the true physical cube.

If the drift law is componentwise phase $\phi_{a,t}+2\pi f_k \tau_{a,t}$, then the residual cube phase is
$$ 2\pi(f_k-f_{k_0})\big[(\tau_{a,t}-\tau_{a,t_0})-(\tau_{a_0,t}-\tau_{a_0,t_0})\big]. $$
Arbitrary frame-specific CPO cancels, but the change of differential STO does not. An **independent coherent two-tone comparison on the same two chains at both times**, e.g. a registered reference with stable or separately known propagation through the relevant hardware, measures the missing signed differential-frequency change. Taking the cube ratio of signal to reference removes that drift when the two share it. One reference tone per frame fixes only that tone; adding more frames at that single frequency doesn't certify the slope. An independently justified bound on changing differential delay gives an angular error bound $2\pi|\Delta f|$ times that bound, modulo phase; the published static calibration JSON and a shared record ID are not such a bound. This is separate from the further question of whether observed A/B/C predict a trace on hidden D even with perfect calibration.

[Cube.lean](Cube.lean) checks the group algebra (abelian group additive notation and the corresponding multiplicative statement), exact alias/timing formula and its loss lower bound. It does not prove DICHASUS timing, calibration stability, or the empirical regression conclusion.
