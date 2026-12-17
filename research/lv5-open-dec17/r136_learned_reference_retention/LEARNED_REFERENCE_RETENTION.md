# R136｜配对校准不是可迁移关系：何时先验收、再更换封存方式
## World family and legal experiments
A target X is standard Gaussian, signed. For each fresh root draw independent
standard normals X,Z,W,V,V0. Put U=(Z+W)/sqrt(2) and
    Y=rX+θ sqrt(2)ρ Z+sqrt(1−r²−2ρ²)V.
Use r=1/2 and 0<ρ≤1/2. The square root is positive; U is a genuinely noisy
nuisance-only pilot, independent of X. A safe sensor is
Y0=r0 X+sqrt(1−r0²)V0, with r0 below. Variables have unit variances,
Corr(X,Y)=r, Corr(Y,U)=θρ. Compare:
- stable: one unknown θ∈{−1,+1} is fixed for every qualification and production
  root, with separate guarantees for the two possibilities;
- reset: a fresh independent uniform θ is drawn each root.

One matched qualification permits reading (Y,U) of one independently reset
root; this costs one matched-root authorization, one raw read and one pilot
read. A legal policy can choose whether a root is matched or only receives an
unpaired single view based on earlier roots, **before this root is opened**.
No free screening of current raw tails before deciding to anchor; a more
permissive postselection model might have a different calls lower. Qualification
does not get X or Y0. Each standalone Y and U has an identical standard
normal law in every world, hence an adaptive stream of unmatched fresh roots
contains no identifying evidence. When stable θ is uniformly randomized once,
the entire one-root joint distribution equals reset, not just its covariance,
even if an independently trusted X were scored on that single root. Multiple
paired roots discriminate *persistence*, not single-sample conditional accuracy.

## Learning cost, exact policy and scope
Write P_θ for the bivariate matched law, Q=(P_++P_−)/2 for reset. For each
paid paired observation the KL cost between P_+ and Q is at most
½D(P_+||P_−)=ρ²/(1−ρ²), from convexity and the 2×2 Gaussian covariance KL
formula. Unmatched observations contribute zero in history-conditioned KL;
policy choices depend only on that shared past and public or independent coins.
The chain rule gives total forward KL at most ρ²/(1−ρ²) times the expected
number of paired roots under P_+, also for a bounded stopping policy with
padded null observations. Correct comparator decisions in stable and reset
with per-world error ≤δ≤1/4 force relative entropy at least
kl(1−δ,δ)=Ω(log(1/δ)) on the binary installation event. Thus every such
test needs Ω(ρ⁻² log(1/δ)) matched roots under a stable polarity, regardless
of additional unmatched roots. A finite truncation plus integrability can
extend the observed-transcript inequality but is not needed for the hard
budget guarantee. No claim for adaptive choice of matching based on the
same as-yet-unpaid root.

Sufficient test: on each of N matched independent roots compute S=sgn(Y)sgn(U).
Its expectation is θμ in stable, 0 under reset, with μ=(2/π)arcsinρ. This
identity follows by interpreting a bivariate normal as two projections of an
isotropic plane and measuring the angle of their sign-disagreement wedges.
Install the routed comparator and use polarity sign(mean S) only if
|mean S|≥μ/2; otherwise install safe. Hoeffding for S∈{−1,+1} bounds
stable wrong-or-missed recognition by exp(−N μ²/8) and reset false install
by at most 2exp(−N μ²/8). Thus N=O(ρ⁻² log(1/δ)) with a hard paired count
is sufficient, including correct polarity. The fixed calibrated threshold can
be compiled as an integer count; scratch stores one counter of size 0…N
and the program clock, not the full analog history. Persist the installed
choice and polarity as configuration (three states, at most two bits), ahead
of per-root payload archive. No free trained profile of unbounded size.

## Why the decision actually changes the best retained bit
A lawful production front end must commit before new payload roots to **one
of two comparator formats** (general arbitrary binary encoders are not being
compared). Safe seals E0=sgn(Y0); routed seals E=sgn(Y). Each has one payload
bit. Both can buy the same one noisy U per root; the safe decoder need not use
it, since U is independent of (X,Y0), or can waste the call for strict
matched-budget accounting. Downstream decoder is arbitrary, and can use
an independently paid U when declared. Let k=2/π, G_base=k r². Gain means
explained variance, i.e. one minus MSE.

In stable with known θ, write t=ρ U/sqrt(1−ρ²) and φ,Φ standard Gaussian
density and CDF. With sign e, conditional mean equals
    e r φ(t)/(sqrt(1−ρ²) Φ(e θ t)).
This follows from conditional normal regression of X onto Y given U and
then truncation on e. Thus
    G_S = r²/(1−ρ²) E[ φ(t)² / (Φ(t)Φ(−t)) ].
A simple stable linear residual decoder using E and U gives the lower
    G_L = G_base/(1−kρ²)
because Cov(X,E)=r sqrt(k), Cov(E,U)=θρ sqrt(k), and Cov(X,U)=0;
its formula explicitly needs the fitted polarity θ. The nonlinear optimum
G_S is at least G_L in both stable worlds. The Gaussian tail inequality
φ(t)²/[Φ(t)Φ(−t)]≤k (equivalently the reciprocal tail integral is increased
by a cosh tilt, as in R131) gives G_S≤G_base/(1−ρ²).

Under reset, the two conditional sign probabilities average to 1/2 for every U;
their unnormalized first moments are identical. The conditional mean becomes
    e·2 r φ(t)/sqrt(1−ρ²),
so the exact arbitrary downstream gain is
    G_R = G_base/sqrt(1−ρ⁴).
This is *not* exactly the no-pilot baseline: unsigned pilot magnitude can
still express something about sign reliability. By the Gaussian integral
E exp(−t²)=sqrt((1−ρ²)/(1+ρ²)), the expression is exact, not a fitted score.
For x=ρ²≤1/4, (1−x²)^−1/2≤1+x² and (1−kx)^−1≥1+kx, hence
    G_L−G_R ≥ G_base(k−1/4)ρ² > 0.
Also G_S−G_R ≤ G_base(4/3)ρ². Choose
    k r0²=(G_L+G_R)/2.
This gives a valid safer sensor with r0²<1, known from protocol parameters,
not fitted after reading outcomes. Now the optimal comparator under reset is
safe; stable routed is strictly better and the two margins are at least
(G_L−G_R)/2=Θ(ρ²). In particular any learner required to choose a format
whose achievable risk is within less than this margin of the world optimum
with probability 1−δ solves the stated calibration test. Conversely the
paired test chooses the right format and polarity with that probability and
can use its exact conditional Gaussian predictor (or the certified linear
lower when only the margin is needed). No training outcome or cutoff was
chosen from blinded data.

## Cold-root falsifiers and nontransfer
A disjoint-pool shuffle pairing each Y with a U from a DIFFERENT independent
root has zero signed correlation even in the stable world; each read still
costs a real probe. Avoid repeated use of roots or accidental same-root pairing
when using this as a negative control. Under a uniformly chosen stable sign,
E[S1 S2]=μ² on two independent matched roots, versus zero with independent
resets, while each single binary score marginal matches. This distinction
disappears under the wrong shuffling protocol. Calibrate on declared matched
roots, freeze a choice, and use fresh provenance-labelled matched roots for
a polarity/persistence audit; independent source truth would still be
needed to validate actual comparator payoff rather than importing this Gaussian
link. A root law allowed to change *after* the last qualification tick from
stable to reset gives the identical entire calibration transcript under the
two continuations and flips the oracle comparator choice. No number of
pre-change samples certifies that adversarial change; operational residual
monitoring or an assumption of transfer is a separate resource. Nothing here
is a statement about real waveform phase, capture eligibility, or model
training; the replay is distribution arithmetic.
