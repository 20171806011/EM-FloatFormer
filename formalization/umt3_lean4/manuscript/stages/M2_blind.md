### S6. No reference and no carrier grid: a causal invariant front end

A second S1 family removes the amplitude reference and does **not** need a shifted copy of the carrier bank. It changes the observable, rather than trying to recover an absolute carrier from a blind waveform. For a lag $a>0$ put
$$
X_a(t)=(x(t),x(t-a),x(t-2a)),\qquad z=X_a/\|X_a\|_2,\qquad
c=8z_0 z_2\bar z_1^2,\qquad p_j=|z_j|^2 . \tag{21a}
$$
Set $z=0$ at a zero triplet. With the same reference history bounds as S2 use $c$ as input to the S1 stack with reference one and **zero** carrier; emit $(p,c)$, invariant state features and, if desired, the covariant output $z_0 S q$. A second stack can use a power as its input. Choose any fixed number of lags. A delay buffer of $2m$ previous complex numbers suffices for $a=mh$; this is constant in duration at a fixed lag grid, **not** constant as sampling density increases with a fixed physical lag.

**Theorem S6.** In exact arithmetic, with shifted matching histories, these features are gain, phase and CFO invariant up to translation for arbitrary real CFO (also on one clock, for integer translations). The covariant output has phase weight one and gain weight zero. For unit-sample lag on a nonvanishing finite record of length at least three, the sequence of complete-triplet $(p,c)$ is a **complete** invariant of positive gain, phase and carrier ramp at fixed registration. This assertion is about the emitted local invariants, not the final memory.

**Proof.** The normalization cancels gain, and the three remaining phases in $c$ sum with coefficients $(1,-2,1)$ to zero on every affine phase ramp, including on either side of a wrapping cut. Zeros are preserved. Since $|z_0 z_2|\le(1-|z_1|^2)/2$, the modulus of $c$ is at most one. S2 now applies with identical invariant inputs. For completeness, equal powers give all ratios of neighboring magnitudes, so the two records have a common positive gain ratio. Let $d_n$ be the ratio of the unit phasors at tick $n$. Equality of $c$ gives $d_n d_{n-2}=d_{n-1}^2$, hence $d_n/d_{n-1}$ is constant. This is exactly a carrier ramp times an initial phase. Conversely invariance was proved above. Nonvanishing matters: $(1,0,1,0,1)$ and $(1,0,1,0,-1)$ have identical triplet data without a common ramp. $\square$

**Perturbations, clocks and aliasing.** On triplets with reference norm at least $r_*>0$, normalization has error at most $2\|\delta X\|/r_*$ by adding and subtracting the perturbed vector divided by the reference norm and using the reverse triangle inequality. This also holds if the perturbed vector vanishes. Given normalized discrepancy $d$, the errors in a power and in $c$ are at most $2d,32d$ respectively by telescoping products of disk elements. In a common-clock comparison with input sup error $\sigma_x$, S2 therefore applies with
$$
e\le\min(2,64\sqrt3\,\sigma_x/r_*).
$$
For finite work errors insert the same charge for the input quantization and the actual additional front-end arithmetic error before applying S4. Without a lower bound there is no nonconstant globally continuous invariant of positive scaling on a space including zero: apply continuity at zero to $g x$ as $g\downarrow0$. The unit bound is still valid per power, $c$, state row and individual readout, not for the concatenated feature vector. Here $\sigma_x$ and $r_*$ must be in the same gain units: after removing a gain $g$, raw additive error $\sigma$ costs $\sigma/g$. There is no gain-uniform SNR guarantee. Completeness is not robust to underflow: the triplets $(1,10^{-200},1)$ and $(-1,10^{-200},1)$ can have identical binary64 outputs $(p,c)$ even though no exact ramp relates them.

For a continuous reference lag $a$, deployed lag $a'=mh$ and nearest endpoint at distance at most $h$, each pair of corresponding times differs by at most $h+2|a'-a|$. First remove any common affine phase from the reference waveform, and any additional gain, shift of origin and CFO from the other waveform: (21a) is unchanged even though the two lag spacings differ. With the spectral measure of S3 define
$$
B_*(y)=\int\min(2,y|\xi-\omega_*|)\,d|\mu|(\xi)
$$
for any chosen comparison carrier $\omega_*$. The demodulated samples at corresponding times differ by at most $B_*(h+2|a'-a|)$ by (17). In (18) for the **invariant** stack use zero carrier mismatch and replace $B$ by
$$
\min\{2,64\sqrt3\, B_*(h+2|a'-a|)/r_*\}.
$$
This bounds the entire held driving signal on each interval; the lower-layer speed term is unchanged. For a nearest positive lag with $a\ge h/2$ one has $|a'-a|\le h/2$. The same low/high split as (17) bounds $B_*(y)$ by $y$ times the in-band first absolute moment plus twice the tail beyond $\pi/h$. Sum the two clock bounds as before. The continuous lower bound is on compared **reference** triplets, not on each individual sample. For $z_0 S q$ at corresponding ticks add the normalized triplet error and the state error after matching the current phase; unknown off-clock phase is not thereby recoverable. A cropped record must supply the lag history or discard the incomplete windows and include the reset discrepancy of S2. These estimates remain duration-independent; no inverse stability of the reconstruction from many successive second differences is asserted.
