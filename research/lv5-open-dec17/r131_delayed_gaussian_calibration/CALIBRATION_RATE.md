# R131｜迟到的连续校准能省下多少记忆？
We give an exact asymptotic archive–calibration frontier for a declared
continuous, naturally noisy signed-reference task, and a finite-bit timing
counterexample. The Gaussian coding ingredient is classical; the resource
formulation counts the calibration requests, unknown bank selection, and finite
buffer implementation separately. Nothing was sampled from a real instrument.

## Declared observation and task order
For each of d independent banks and each independent root, draw
X~N(0,a), Z~N(0,b), N~N(0,σ²) independently, with a,b>0. X is a signed scalar
quadrature/amplitude in a specified, trusted reference frame; no phase or
coordinate convention is inferred automatically. A complex packet could use
two independent such coordinates, but this is not a theorem for arbitrary
complex waveform matching or unknown nonlinear phase rotation. Read Y=X+Z+N
once. Before the delayed reference index j, seal one common B-bit archive for
m roots of all d banks. No raw reread, other late payload view, or payload state
outside the archive. The tasked j is fixed within that batch, independent of
its samples; take the worst bank over expected risk, not an adversarial bank
selected from the realized full dataset. The task asks for X_j on all m roots,
scored by mean squared signed error. At late time, for each queried root pay s
anchor calls, inside only the requested bank, returning Z+W_l where W_l are
independent N(0,γ²), γ²>0; the anchor model is known and matched.
There are m·d original scalar reads, ms paid late anchors, signed answers
for m roots. No free truth of X, oracle offset, configurable cross-bank side
channel, or data-dependent reallocation across roots is assumed. The tested
intervention is buying local offset evidence indexed by a delayed question,
not choosing a calibration action from an arbitrary experiment menu.

## Exact common archive frontier
Let R=B/m, b_s=(b^−1+s/γ²)^−1, V_s=a+σ²+b_s, and D_s=a−a²/V_s.
At any fixed hard s, the asymptotic infimal worst-bank risk at rate R is
    D*(R,s) = a − (a²/V_s)(1−2^(−2R/d)).
Equivalently the bits per root needed for target D∈(D_s,a) equal
    (d/2) log₂[(a−D_s)/(D−D_s)].
At D≥a zero suffices; at D≤D_s no finite rate suffices, equality only as a
limit. Inverse experiment pricing: for 0≤D<a and fixed rate R>0, define
    h = a²(1−2^(−2R/d))/(a−D) − a − σ².
If h≤0, no finite s works; else the smallest admissible integer is
    max(0, ceil(γ²(h^−1−b^−1))).
This is an asymptotic frontier at fixed s, not a finite-m hard distortion
guarantee. Counting independent repeated roots is mandatory.

**Proof.** The anchor summary μ=E[Z|tickets]=(b_s/γ²)∑_l (Z+W_l)
is sufficient (μ=0 for s=0). Given μ, the Y innovation Y−μ has conditional
variance V_s. The conditional mean of X is (a/V_s)(Y−μ), with independent
Gaussian residual variance D_s. Thus any decoder has MSE D_s plus
(a/V_s)²·e_j, where e_j is mean squared error of its implied reconstruction
of the requested Y-vector, taking Yhat=μ+(V_s/a)Xhat. This is valid even for nonlinear
joint archive and private decoder coins. Since the archive M and Y_j^m,
μ_j^m form M−Y_j^m−μ_j^m (all other banks independent, even conditioning on
public coins C),
    Σ_j I(Y_j^m;M | μ_j^m,C) ≤ Σ_j I(Y_j^m;M | C)
                             ≤ H(M|C) ≤ B.
The middle inequality follows by the independent-channel entropy chain and
does not assume split coding. Uncharged randomness is not a payload signal;
conditioning on independently sampled public randomness gives the same lower
bound and no public randomness is needed in the installed attaining code.
Gaussian maximal conditional entropy and Jensen give
I(Y_j^m;M | μ_j^m,C) ≥ (m/2)log₂(V_s/e_j) when e_j≤V_s. So at any common
risk D<a the cost of all d bank-specific inequalities adds. For achievability,
choose independent installed Wyner–Ziv codes for jointly Gaussian (Y_j,μ_j),
with Gaussian quadratic decoder-only side information and rate approaching
.5 log₂(V_s/e_j). Decode only the requested bank, then apply the conditional
mean affine map. This is classical Gaussian no-rate-loss for indirect MSE by
orthogonal decomposition, not a claim of a new Gaussian source coding theorem.
Primary sources: [Wyner–Ziv, 1976](https://doi.org/10.1109/TIT.1976.1055508),
[Wyner, continuous extension, 1978](https://doi.org/10.1016/S0019-9958(78)90034-7),
[Dobrushin–Tsybakov, indirect source coding, 1962](https://doi.org/10.1109/TIT.1962.1057738).

A request known **before sealing** allows one such code instead of d at the
same target risk. For differing variances known by bank, sum the corresponding
positive-part rate per bank, treating risk D at/below its floor as infeasible
at finite rate. For a fixed public popularity distribution π_j and expected
average risk instead, allocate rates r_j≥0, Σr_j≤R to minimize
Σπ_j[a_j−(a_j²/V_j)(1−2^(−2r_j))]; the same converse and separate codes apply.
The optimal active positive rates equalize π_j(a_j²/V_j)·2^(−2r_j). A change
of popularity after archive installation can expose an ignored bank, even
though its calibrated conditional noise did not change. Robust allocation is
the minimax common bound above, not an average score promise.

## Scope under finite digital work and timing
For any positive rate/risk slack, pick a finite Wyner–Ziv block length l giving
that slack, fix the deterministic code, and process l roots at a time. No
reread of raw Y: buffer d·l quantized sensor values, encode bank by bank,
append d sublabels with public boundaries, then discard the buffer. Repeating
the same l-block code over m roots gives a bounded-work-buffer implementation
at the chosen slack; l may be large and rate/risk exactness is asymptotic in
achievable slack, not claimed with a uniform small l. Pad fewer than l final
records or send a separate short boundary block. Late decoder of bank j must
read its l-block labels and buy l·s anchors. There is no observation-dependent
free bank tag; the externally supplied task index/public file layout must
account for any physical header.

A finite-bit implementation exists with no ideal infinite-precision registers.
For fixed l and any slack, first clip reconstructed outputs; the L2 error of
clipping tends to zero. Then approximate finite-message encoder cells in
Gaussian probability by a sufficiently fine bounded rectangular grid with
overflow labels, and approximate bounded decoder outputs in L2 by dyadic
step functions of the pilot grid. These follow from density of finite grid
simple functions (encoder misclassification contributes vanishing expected
risk by bounded clipping and finite second moment of X). The original design
can quantize each paid anchor separately at precision q_a bits, so there is
no hidden exact real dot product. A concrete, possibly huge table implementation
uses sensor ADC precision q_y and output precision q_o: early logical payload
buffer d·l q_y bits plus an address/sublabel workspace; late pilot buffer
l·s·q_a bits plus sublabel/address/output workspace (or separately realize a
finite accumulator for each root). Per-bank encoder table upper is
2^(l q_y) entries of at most ceil(l r_j) bits; decoder upper
2^(ceil(l r_j)+l s q_a) entries of l q_o bits, plus metadata. Address width and
write/read of these installed tables must be charged in a hardware model. The
table can emit directly rather than cache all output words at once. No measured
runtime, uniformly polished resource bound, or efficient code constructor is
claimed; this is finite constructive staging with explicitly priced memory and
installed size. The numerical audit validates equations and a simple one-bit
rule, not an implemented rate-achieving general code.

## A strict finite one-bit reversal and a same-marginal countercontrol
Archive one bit sign(Y), then buy the anchors. Given μ let t=μ/sqrt(V_s).
The explained variance from this late calibrated raw-sign protocol is exactly
    (a²/V_s) E[ φ(t)^2 / (Φ(t)Φ(−t)) ],
using the mean of a one-sided truncated normal. If the same anchors are
bought before the seal, the early encoder can instead store sign(Y−μ).
The distribution of Y−μ and its covariance with X are independent of μ;
thus its one-bit explained variance is exactly (a²/V_s)·2/π, with no need
to store μ or give it to the later decoder. Under b>0, s>0 this is strictly
better than raw-sign then calibrate. To verify strictness, the reciprocal of
φ(t)^2/[Φ(t)Φ(−t)] equals
    ∫₀∞∫₀∞ exp(−(u²+v²)/2) cosh(t(u−v)) du dv,
by substituting Gaussian tail integrals and symmetrizing. At nonzero t this
is strictly larger than its t=0 value π/2. This compares two actual one-bit
protocols, not a lower bound over all late binary quantizers. It coexists
with asymptotic Gaussian no-rate-loss: decoder side information can restore
the asymptotic rate but not redeem every fixed one-bit front end.

If within a matched root all W_l are the SAME Gaussian W, the marginal of
each anchor is unchanged but s≥1 tickets give only one independent noisy
sample. The law uses b_1, no matter how many times the latched result is
read. A single-root marginal calibration cannot certify the s scaling. At
a=b=γ²=1, σ²=1/4, an unlimited uncalibrated archive cannot reach D=.45;
the fresh 1-anchor case can, and three fresh anchors require less memory.
The latched three-anchor case must pay the one-anchor storage requirement
(or fail the jointly promised risk). A later test must match anchor/root
identity, log independent resets and meter repeated requests; no result here
claims that real continuous phase drift or I/Q fits additive independent
Gaussian offsets.
