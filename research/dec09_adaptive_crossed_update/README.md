# Q8/Q9: the same one read can support a safer update without resolving the calibration alias

**Result.** In the exact [crossed receiver fixture 1f48dc07](https://github.com/20171806011/EM-FloatFormer/commit/1f48dc07c9d8db8650415873c02e09203bdc10e7),
the largest guaranteed population MSE improvement across **both** possible
assemblies and **both** coherent signed contrasts is **139/256** if the
blend may depend on the already paid report. The best constant blend gets
**1/7**. No extra calibration read or inferred assembly sign is needed to
attain this decision guarantee. It is still impossible to identify which
contrast full replacement would worsen without extra calibration.

## Locked comparison

Keep the passive sum/difference fixture and all calibration assumptions from
the pinned baseline. X and Y are fixed signed physical quadratures within
each episode. X, Y, F, U₀ and U₁ are independent symmetric unit signs;
F is the old-to-new persistent reference error and U₀, U₁ the separate
receiver fluctuations. The fixed assembly sign s is +1 or −1:

~~~
A = X + U₀,   B = Y + F,   T = X + s (Y−F)/2 + U₁/2.
~~~

Only A and B are frozen before the genuinely new T. Both arms pay for
exactly one new T and keep B unchanged. **Before** T is revealed one commits
to a rule, not to its realized coefficient. The rule sees only r=(A,B,T),
not s, the physical truth, an oracle sample or another measurement.
It gives a common updated estimate A′ = A + λ(r)(T−A), 0≤λ(r)≤1.
The same A′ is used for either later contrast X+Y or X−Y. No different
rule chosen by the contrast, step outside the segment from A to T,
or unconstrained Bayes estimator is in the comparison.

For τ in {−1,+1}, define G(s,τ) as the **old minus new population squared
error** of A+τB versus A′+τB for target X+τY. Maximize the minimum of the
four G(s,τ). The baseline MSE is 2 for each; the population guarantee does
not require non-worsening on every raw cell or every episode.

## Rule

Write D=T−A and z=λ|D| for the magnitude of the signed shift. Use
A′=A+sgn(D)z. The cap is always 0≤z≤|D|; for D<0 this means
D≤A′−A≤0, never a positive move away from T. Define sgn(0)=0 and
z=λ=0 for D=0 (unreachable here because T is half-integral and A integral).

| Realized report | z |
|---|---:|
| abs(B)=2 | min(1, abs(D)) |
| B=0, abs(A)=2, T=3A/4 | abs(D)=1/2 |
| B=0, abs(D)≥3/2 | 1/8 |
| Other B=0 reports | 0 |

When the sum port is nonzero, Y=F so leakage vanishes and the sign of T
already identifies X. Here the rule moves toward T by at most one, equally
under both signs of B so their cross-errors cancel. When B=0, the sum port
has canceled; discarding
every such report gets only 7/16 (the best within that restriction). The
rule keeps A on unresolved short moves and on outward extreme short moves,
uses the small inward move, and uses a **bounded 1/8 adjustment** on large
innovations rather than trusting their whole magnitude. Their opposite
cross-error contributions cancel in expectation. This is why adapting is
useful even though it does not identify which assembly is present.

## Sharp certificate

Use the s=+1 world as the reference population. Swapping Y and F takes
it into s=−1 without changing r or e₀=A−X. Thus all four risks may be
evaluated over one fixed law, with q=sgn(D) and z chosen by the same r:

~~~
g   = E[−2 q z e₀ − z²]
h_c = E[q z (F+Y)]
h_d = E[q z (F−Y)]
G(s,τ) = g − τ(h_c + s h_d).
~~~

A minimum cannot exceed a weighted average. Use the same **fixed**
adversarial distribution for every rule: uniform s, and conditionally
choose τ=−s with probability 15/16, τ=s with probability 1/16.
It does not look at the report or the rule's choices. The weighted average
is g+(7/8)h_d, with no h_c term. Conditional on a raw r, this is the
quadratic α(r) z−z², where

~~~
k(r) = E[−2 q e₀ | r],   c(r) = E[q(F−Y) | r],
α(r) = k(r) + (7/8)c(r).
~~~

The exact classes are below. Counts weight **latent draws** among the
32 equiprobable points, not the 30 distinct raw report cells. In particular
two distinct latent X states remain compatible with each short central
B=0,A=0 report; its conditional k and c both vanish.

| Raw class | Count | k | c | Cap abs(D) | Upper / max z |
|---|---:|---:|---:|---:|---:|
| abs(B)=2, small step | 8 | 2 | 0 | 1/2 | 3/4 at 1/2 |
| abs(B)=2, large step | 8 | 2 | 0 | 3/2 | 1 at 1 |
| B=0, extreme A, small inward step | 2 | 2 | 2 | 1/2 | 13/8 at 1/2 |
| B=0, extreme A, small outward step | 2 | −2 | −2 | 1/2 | 0 at 0 |
| B=0, central A, small step | 4 | 0 | 0 | 1/2 | 0 at 0 |
| B=0, large step | 8 | 2 | −2 | 3/2 or 5/2 (4 each) | 1/64 at 1/8 |

For abs(B)=2, the report T=X±1/2 fixes X, a move always has direction
opposite to e₀, and F=Y. For B=0, F=−Y; the four extreme short cases
have the two sign patterns in the table, the four central short states
cancel pairwise, and all eight large cases have q e₀=−1 and q F=−1.
The table and the raw-cell multiplicities are also exhaustively replayed.

The table uses the constrained maximum of each quadratic at α/2
clipped to [0,abs(D)]. Their mean is
(8×3/4+8×1+2×13/8+8×1/64)/32 = **139/256**.
For the stated rule the common term h_c vanishes: it is zero when
B=0, and reflection of the sign of B at fixed A,T pairs the other
cases with identical step. For h_d, only B=0 contributes.
The inward small rows contribute 2×(2×1/2), the large rows
8×(−2×1/8), canceling exactly. Hence all four gains equal the upper
bound. Every optimum uses the same magnitudes on positive-mass reports:
the fixed-average bound has a strictly concave quadratic per cell.
An independent randomized rule cannot do better; conditional mean z
is feasible, leaves its linear terms intact and can only decrease its
squared term. In fact nontrivial randomization loses in that fixed
average unless it is confined to null inputs.

For comparison the constant blend has minimum gain
λ(4−7λ)/4 = 1/7 − (7/4)(λ−2/7)², with optimum λ=2/7.
The new policy does **not** guarantee pointwise safety: in s=+1
the reachable cell A=2, B=0, T=3/2 has an initially exact plus
contrast and the chosen update actually worsens it by 1/4. Nor does
policy choice identify s: the full observed triple law is exactly the
same in both worlds. The old need for the independent crossed moment
still applies to a forecast of **unmodified full replacement**. No
new read is needed only for the narrower, population-optimal decision
problem specified here. This is an exact synthetic calculation,
not evidence of generalization or a native receiver run.

## Verification

~~~sh
set -euo pipefail
python3 verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true AdaptiveCrossed.lean | diff - lean-axioms.txt
! grep -E 'sorryAx|error:|warning:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks the scaled polynomial identities, three quadratic
bounds, fixed adversary weights, signed step interval, every feasible
report's class/conditional coefficients, exact policy numerators and
the constant-blend square. Its discrete computations use the kernel's
decider. The real-valued comparison, convexity/Jensen and interpretation
are given above. The independent Fraction replay enumerates original
latent targets under each assembly and computes losses from those
targets under all four alternatives, then derives the fixed-mixture
quadratics on every observed triple. No device, model, real or sealed
recording was used.
