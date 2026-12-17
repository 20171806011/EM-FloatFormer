# R145｜买一点提前知识值不值：猜中更多，不等于能安全少存
## Same pooled model; only a partial preseal message is new
Use crossed complementary delivery from R144: A and B are independent fair
m-bit streams, G is an independent uniform k-subset, γ=k/m. The late mode
wants all of A or all of B and receives the other stream's exact bits at G
and erasure flags elsewhere. It pays one ordinary attempt per position,
cannot pool two modes' tickets, and wants pooled mean error ≤D in each
mode. New before sealing: a possibly randomized message Z about G only,
never actual payload. The encoder sees Z, not G; G is revealed late.
Decoder may use Z as **separately accounted** metadata. A stored archive
M has fixed width mR in addition to Z. If Z has at most 2^b values, its
mutual information about G is ≤b; mutual information is not permission to
generate or send the hint at that size or cost. Installation, flag provenance,
early/late clocks, public coins, retained Z and cross-receiver communication
are separately specified. Independent public coins can be put into the
conditioning held at both endpoints; they are not a payload side channel.
The code solves the same pooled distortion as before, not constraints on
two separate bins. It uses no source replay or field signal.

Write r(x)=1−h₂(x). Let Π=P(i∈G|Z) for i uniformly random in [m].
It is a random posterior probability over the supplied hints and coordinates
with EΠ=γ. Define
    Ω(D)={(x,y)∈[0,1/2]^2: γx+(1−γ)y≤D},
    Eγ(x,y)=γr(x)+2(1−γ)r(y),
    J_Π(x)= inf_{0≤d(Π)≤1/2, E[Π·d(Π)]≤γx} E[r(d(Π))].
Here x,y are the **actual** averaged good/bad distortions of protocol,
not external requirements. The positivity convention at Π=0 allows d=.5,
as no successful view at that position must be synthesized.

## Posterior-sensitive converse and information price
Any legal archive satisfies
    R >= min_{(x,y)∈Ω(D)} max(Eγ(x,y), J_Π(x)).
The first lower is R144's ordinary entropy accounting, conditional also on Z:
condition on the lawful opposite visible bits, bound requested gross
uncertainty by its per-stratum bit errors, and use the other mode's error
given **true** requested good bits in the entropy calculation. No ticket pool.

For the new lower, give mode A the entire opposite B as a mathematical
genie; for each fixed Z=z and coordinate i, emulate the permitted decoder
with a mask sampled from G | (Z=z, i∈G). This is a function of M,B,z
and independent simulation coins because G is independent of (M,payload)
**conditional on Z**. The simulated optimal bit estimate from M,B,z has
error no greater than the actual mode's conditional good-coordinate error
d_i^A(z). Chain entropy implies rate ≥ E_{z,i} r(d_i^A(z)), since A is
independent of B,Z. Swap modes, average and use convexity on the two errors;
the weighted mean EΠ d_i is γx. Conditional averaging over coordinates
with the same Π lowers the objective by Jensen; this gives J_Π.
Driving the proper loss directly from the posterior weight is why comparing
hard mask predictions alone does not certify this resource. Emulating a
mask is a converse device, not access to the original raw waveform.

Water-fill form (a one-variable optimization over information weights):
    J_Π(x)=sup_{λ≥0}{E[1−log₂(1+2^(−λΠ))]−λγx}.
For x∈(0,1/2), minimize each Lagrangian scalar r(d)+λΠd at
d=1/(1+2^(λΠ)); the selected mean weighted distortion adjusts continuously
to its bound. Convexity or this direct construction yields equality; at
x=0 take λ→∞ to get P(Π>0), and at x=1/2 λ=0. This is an exact
characterization of the genie **lower bound**, not the general noisy
archive optimum. At no hint Π=γ and J=r(x); full mask Π=1 on good and 0
elsewhere and J=γr(x), returning prior endpoints in the architecture.

Let C_m = m h₂(γ)−log₂ binom(m,k) (the dependence correction for a
fixed-size mask; C_m≤log₂(m+1)). Set ν=(I(G;Z)+C_m)/m. Since
Σ_i I(G_i;Z)≤I(G;Z)+C_m, binary KL curvature gives
Var(Π)≤(ln(2)/2)·ν. Directly: second derivative in p of the binary KL
(bits) to Bern(γ) is 1/[ln(2)p(1−p)]≥4/ln(2); average its quadratic lower
bound. For j_λ(p)=1−log₂(1+2^(−λp)), curvature obeys
j_λ''≥−λ²ln(2)/4. Smoothness about γ now yields
    J_Π(x) ≥ r(x) − [ln((1−x)/x)]²/(16γ²) · ν,    0<x≤1/2,
by choosing λ=log₂((1−x)/x)/γ in the dual. It is a conservative linear
information bound, not a general ability to substitute bits at that price.
The exact distributional dual can be appreciably stronger.

**Numerical price for a useful target.** In the R144 half-mask at pooled
D=7/40, full advance knowledge achieves .4542240787… rate; Eγ has unique
minimum at x=.10, y=.25. Approaching that rate necessarily approaches
this allocation (compactness and strict convexity), and r(.1)=.531004…
so the curvature bound implies
    liminf I(G;Z)/m ≥ .063615223…
bits per root. A fixed hint-card budget below that limit is therefore
inadequate, even before considering acquisition expense or transient storage.
At finite m retain the displayed C_m bound instead of silently treating
fixed-cardinality flags as iid. This is a necessary price for attaining
the fully informed archive rate, not a sufficiency or an optimized
experiment selection. Certification of P(G|Z) is an additional calibration
job; using an unvalidated nominal posterior defeats this comparison.

## Two hints with identical Hamming overlap and different actionability
Take γ=1/2 and m divisible by 20. Expose either:
1. **Balanced noisy guess** of membership: starting from the actual mask,
   swap εk true positives with equally many negatives, chosen uniformly,
   ε=.3. Equivalently given the guess, true G is uniform over the compatible
   balanced swap masks. Posterior coordinates are {.3,.7}, each weight .5.
2. **Balanced partial reveal**: certify .2m true good and .2m true bad
   coordinates, chosen symmetrically, with .6m others explicitly unknown.
   Posterior values {0,.5,1} have masses {.2,.6,.2}.

Best hard guesses both achieve expected .7 Hamming overlap, including if
one must guess a half-size mask. They do *not* offer the same actable
uncertainty. In the exact pooled benchmark above, for the noisy guess use
λ=5 in the dual at x=.10: J>.4705, hence this hint cannot attain the
full-mask optimum. For partial reveal choose conditional distortions
d(0)=.5, d(.5)=.15, d(1)=.025, giving weighted .05 and feasible
J<.4004. The same lower-certificate test therefore does not rule out
attainment for partial reveal; **no pooled-achievability claim** for that
hint is made from this test. Do not compare these hints as though they
had the same generation costs. A metadata message can rank the valid
guess or encode supplied reveal addresses and values; the second may need
direct verified probes and may require knowing more of the true mask to
enforce exact balancing. Overlap discards that distinction.

There is also an exact operational finite contrast at a **different**
scoring endpoint: zero latent error on marked positions, erased positions
not requested. For a realized hint z, exact minimal common width in bits
equals the number of potentially good coordinates |{i:P(i∈G|z)>0}|.
Store parity on that union for sufficiency. Fix B, vary A on the union:
any two A differing there have a legal G containing a differing coordinate,
same opposite ticket and same hint; a collision would fail. Thus in this
endpoint noisy guessed overlap .7 still requires m, whereas balanced
partial reveal permits .8m. Fixed archive length needs the maximum over
hints; if length may adapt with known Z the formula holds per hint.
This exact width is not asserted under pooled error.

## What can be purchased: a concrete sufficient but expensive hint
Under the same pooled uniform half-mask, supply a stronger noisy balanced
guess with ε=.002. Guess-positive half: archive a parity rate-distortion
stream at target d=.10. Its actual-good roots (1−ε fraction) get that
parity estimate from paid opposite bits, and its actual-bad roots are guessed
at error .5. Guess-negative half: store each target sign stream separately
at distortion y=.25−.4ε=.2492, not relying on the rare available side.
Conditional masks, still independent of actual payload given the guess,
sample each group's sites uniformly. Pooled error is
    .5[(1−ε)·.10+ε·.5+y]=7/40.
Achievable archive rate .5r(.10)+r(.2492)=.455494513… with arbitrarily
small slack, strictly below the certified no-advance bound .456435557…
even though the advance guess is not exact. Fixed finite subblocks at
strict slack require buffering two streams, the hint and eventual flags,
plus finite Hamming codebooks/error accounting; we did not install them.
The actual predictor must be generated by a trustworthy external mechanism,
not retrospectively computed from hidden G at zero acquisition cost.
A full ranked balanced guess costs up to ceil(log₂ binom(m,m/2)) external
bits; conditional entropy of the true mask given it is
2 log₂ binom(m/2,εm/2), so procurement mutual information tends to
1−h₂(ε)≈.97919 bits/root. This is sufficient but far above the necessary
.06362 for matching full-mask performance (different archive targets);
neither number is an optimum monetary or sensing cost. Retain or transmit
the hint and addresses explicitly, and predeclare ordinary paid ticket
count. No sensor, waveform, hardware, energy or model was evaluated.

Replay: `python3 audit.py | cmp - audit.json`; exact rational entropy
enclosures and finite membership support/posterior enumeration. Source
theory is the R144 pooled crossed model using ordinary Hamming
rate-distortion and [complementary delivery](https://arxiv.org/abs/0802.1567),
not a universal active-measurement law. A different hint correlated with
payload, source-endogenous validity, or a simultaneous readout/work-space
cap falls outside this converse.
