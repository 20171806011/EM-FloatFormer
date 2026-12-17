# Signed contrasts and a conditional transfer certificate

This derivation and verify_transfer.py were added **after development**. They
do not change the frozen reader or its gates. They use only the six publicly
seeded development pages' aggregate margins. They are not blind-test results.

## Why the bank can replace a silence segmenter

The public [raw feature builder](https://github.com/20171806011/EM-FloatFormer/blob/ec138e98508d26c5a6af527bda5f928e606af83f/research/stage14_open_signal/iq_frontend.py#L236-L299)
uses 128 complex values per row. With row peak a and phase-preserving compander
u[k] = phase(x[k]) asinh(32|x[k]|/a)/asinh(32), set u=0 at zero. The waveform
coordinates are sqrt(.8) [Re u, Im u] / 16. A norm-completing coordinate, gain
and state coordinates make a unit vector. On the reference side, a BPSK period
p and its negative have identical non-waveform coordinates. Let Q be any one
shared map with QᵀQ=I, β>0 a shared gain, and d = R+ − R− the difference
of their projected rows. Then ||d||² = 1.6 β² and for projected scene row m,

    z = 2 ⟨m,d⟩ / ||d||² = (1/128) Σ_k p[k] Re u[k].

No inversion or knowledge of Q occurs in the reader. It does not recover raw
I/Q. In particular, an arbitrary phase rotation of the *recording*, a different
compander, a row-dependent scale, a non-shared calibration or a contextual
bias can violate the interpretation. Gauge A′=2iA applies to the *late query*.
For a support starting at s the phase at any block boundary is −s mod 128.
Thus all 7424 full starts can be compared from the same 128×64 real matrix.
Each 9-vector t is the candidate's overlap with each row divided by 128,
plus one exterior row on either side (zero padded at page boundaries).
Ideal occupancy is an approximation in noise, not a premise of exact recovery.
Even a tiny continuous background can be expanded to unit scale on all-noise
rows by per-row companding. Missing or ambiguous matches must be refused.

## Perturbation of sign contrasts by quantization

Assume exact unit feature rows, one common isometry/gain per implementation
(same for capture and reference), and perturbations in **all three** projected
rows at most aβ in Euclidean norm. Write g=√1.6. Then ||δd||≤2aβ,
||d′||≥(g−2a)β, and the identity

    ||d′/||d′||² − d/||d||²|| = ||d′−d||/(||d′|| ||d||)

gives |z′−z| ≤ (2a+4a/g)/(g−2a). For pure binary32 then BF16
round-to-nearest, ties-to-even, take a=(1+2⁻²⁴)(1+2⁻⁸)−1, provided every
nonzero coordinate and rounded value is finite and in normal range at both
stages (exact zeros allowed). This explicitly excludes overflow, subnormal
and flush-to-zero effects. No hidden error allowance for the frontend, QR,
matrix multiplication, calibration, or score evaluation is assumed here.
For TWO such maps with *identical* underlying rows the common exact contrast
cancels, so they differ by <0.03209. With feature drift, underflow, non-ideal
QR or different implementations, one must independently bound total errors;
the forward contrast budget below applies only when that total is met. In
particular the surrogate computes its own float64 features and approximate
DCT in NumPy. This is not a proof of actual production numerical fidelity.

## A direct bound on the decision, not just its dot products

For a fixed nonzero t and a 9-vector y let

    L(y) = 2 − 4 |⟨y,t⟩| / (||y||²+||t||²).

For 0≤u<2, completing the square gives the sublevel set L≤u as the union of
two balls centred at ±a(u)t, radius r(u)||t||, where a=2/(2−u), r=√(a²−1).
Write b(u)=a−r=(2−u)/(2+√(u(4−u))). On [0,1] its inverse is
f(b)=2−4b/(1+b²). For u<v each smaller ball is inside its corresponding
larger ball with minimal clearance

    [r(v)−r(u)−(a(v)−a(u))] ||t|| = [b(u)−b(v)] ||t||.

Hence for displacement ≤h||t|| a point with L≤u has L′≤f(b(u)−h);
a point with L≥v has L′≥f(b(v)+h), provided arguments stay in [0,1].
The second assertion uses that L≥v is exterior to both open balls.
For 769 samples, five rows are full and the two partial lengths sum to 129,
so ||t||²≥5+(129/128)²/2>5.5, even at either page edge.
An absolute contrast change ≤0.036 **simultaneously for every phase and row**
therefore allows h=0.0461, since √9·0.036 ≤ h√5.5.

The frozen development receipt records each page's maximum accepted loss
and minimum gap to any other overlapping and disjoint start, over A, A′, B.
Assume each loss evaluation, including clamping/roundoff, differs from the
real formula by ≤10⁻⁶ at each implementation (and at most 10⁻⁶ additional
gap reporting error). Conservatively, all 18 old winners have L≤0.0043,
their overlapping competitors L≥0.1644 and disjoint ones L≥1.0214. The
rational verifier checks these inequalities, bounds b outward, and obtains
new reported winner loss <0.0135, overlapping gap >0.104 and disjoint gap
>0.862 (the last two conservative rounded claims also tolerate 10⁻⁶
subtraction error). These strictly pass 0.20/0.10/0.25. Every candidate is
compared to the same original winner, so that winner remains unique.

This is a sufficient condition for the **positive primary decision** on those
six development pages only (18 semantic query instances, 12 distinct page×target
cases). The new margins need not be bit-identical. No guarantee is given for
an absent reference, conditional measured_stop, new pages, real G2, a physical
capture, the true backend, or another signal family. Arithmetic witnesses use
exact fractions; the feature model and inequality arguments are written.
