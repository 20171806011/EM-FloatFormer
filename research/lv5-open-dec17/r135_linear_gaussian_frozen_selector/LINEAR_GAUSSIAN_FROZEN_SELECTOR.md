# R135｜线性高斯原始读数不变，封存方式决定是否值得自适应
## Exact separation for a fixed nonlinear binary archive
Draw X,N,Z1,Z2 independently standard normal. The encoder receives the
genuinely linear continuous raw observation Y=(T=X+N,Z1,Z2); there is no
substituted early envelope and no hidden mixture regime. Late task is the
same signed scalar X for everyone. One paid pilot i returns Z_i+W_i, with
W_i~N(0,σ_p²) independent, σ_p>0. Both pilots measure pure nuisance relative
to X (independent of it), have the same marginal law, and have no access to
actual source truth. The response selector sees only the already retained
one-bit archive. Assume arbitrary rationalizable offline tables, task fixed,
and evaluate Bayes MSE; no outgoing physical probe or Gaussian assumption
about actual I/Q is made.

Freeze the bit as follows. Write C=1[T>0], use t=Φ^−1(3/4), and
G1=1[Z1>t], G2=1[Z2>−t], so their high probabilities are 1/4 and 3/4.
If C=1 then M=G1; otherwise M=G2.
Let c=E[X·1[C=1]]=1/(2 sqrt(π)), and E[X|U_i]=0. For an exact proxy pilot Zi
we only need its indicator Gi. Write r=Gi. For pilot 1, given r, the
probability of M=1 is (r+3/4)/2, and its unnormalized target first moment
is c(r−3/4). Both are exact by independence and reflection of C.
For pilot 2, replace with (1/4+r)/2 and c(1/4−r); matching r to 1−r of
pilot 1 swaps branch probabilities but preserves its first moment. Thus the
gain (explained squared mean) from contribution of each archive branch,
integrated over its pilot, equals:
    pilot 1: M=1 -> (8/7)c²;  M=0 -> (4/5)c²;
    pilot 2: M=1 -> (4/5)c²;  M=0 -> (8/7)c².
This evaluates E[(E[X·1[M=m]|U_i])² / P(M=m|U_i)], using the negative
of the M=1 numerator for M=0. Full analog perfect pilot yields no more
than its gate, because gate is the only way Zi enters the frozen archive.
Any fixed design, including private or public random mixtures independent
of the early payload/label, attains at most (68/35)c² total gain (here both
fixed designs attain it with perfect pilots). Adaptive chooses pilot 1 on
M=1, pilot 2 on M=0, gain (16/7)c². Difference is (12/35)c².
This is a fixed-archive comparison; it is NOT an unrestricted optimal
adaptive coding gain.

### Strict even at a nonzero pilot noise, analytically
At σ_p=10^−4, use the same adaptive action and threshold the one noisy
pilot at its own ±t. Evaluate the optimal perfect-gate estimate using that
estimated gate; no analog raw reread or exact gate access. The two chosen
branch estimates have absolute value at most 2c (explicitly pilot 1 estimates
(2/7)c,−2c; pilot 2 reflected). Replacing one bounded estimate by another
changes squared loss in absolute value by at most 4c²+8c|X|. For each pilot,
a wrong gate lies in {|Zi−threshold|≤ε} ∪ {|Wi|≥ε}; use ε=10^−3. The union
over both possible pilots, independent of X even though actual selection
varies with X, has probability ≤4ε/sqrt(2π)+4 exp(−50)<.0017.
With c<.3 and E|X|<1 the loss increment is <2.76·.0017<.0047.
This is strictly smaller than the ideal gap (12/35)c²=3/(35π)>.027.
A fixed noisy pilot cannot beat a fixed perfect pilot by independent Gaussian
garbling, so the explicit adaptive noisy policy beats EVERY fixed mixture for
the same frozen bit. This proof logs two potential noises, not two acquired
tickets: their union is just a probability bound; actual policy reads one.
Finite threshold precision can be accounted for by adding its error to the
boundary-strip width; the exact proof has strict slack. The implementation uses
the one archived bit plus a pilot gate bit and fixed output table; measurement
address and output precision are explicitly external-to-archive costs.

The auditor also compares analog conditional means at σ_p=.10, by quadrature
as a second scoped check, not an all-noise proof. Repeating a selected pilot
with fresh independent noise can decrease its average-noise variance, whereas
latched W only echoes the same observation. The exact comparison uses only
one read, so no repeat or fresh-reset inventory has been silently assumed.

## General Gaussian binary genie bound (arbitrary encoders)
Let X be any centered scalar, (X,Y,U_i) jointly Gaussian for each i, with
each pilot U_i independent of X (possibly vector, nuisance-only). Archive one
bit from Y; i can be any function of the archived bit, and optional
independent coins. Let λ_i=Var(E[X|Y,U_i]), where conditional variance of
that Gaussian estimate given U_i equals λ_i because E[X|U_i]=0.
For a realized U_i=u, set p=P(M=m|U_i=u). Gaussian rearrangement gives
    |E[X·1[M=m]|U_i=u]| ≤ sqrt(λ_i) φ(Φ^−1(p)).
Indeed conditional on u the projected estimate is N(0,λ_i); among events
or fractional selections of mass p, an upper level set maximizes its first
moment and the negative tail minimizes it. Prove this by shifting the
quantile threshold and comparing signed integrands on both sides.
For 0<p<1,
    φ(Φ^−1(p))²/[p(1−p)] ≤ 2/π:
with z=Φ^−1(p), reciprocal is the integral of cosh(z(u−v)) weighted by
exp(−(u²+v²)/2) over u,v≥0, ≥π/2 (Gaussian tail substitution).
Divide the squared first moment bound by p: branch m contribution is at
most (2/π) λ_i E[1−P(M=m|U_i)]. Sum over the two branches with their chosen
indices i_m and use Σ_m(1−P(M=m))=1. Hence
    any binary adaptive policy gain ≤ (2/π) max_i λ_i.
Zero-mass branches simply contribute zero. Random encoders/selectors with
independent coins cannot evade this: fix random seeds (or reveal them to
the decoder to lower loss) before measuring, and apply the same bound.
This is the best idealized fixed **pilot-aided encoder** genie threshold,
not necessarily attained when the encoder has no pilot. Here it IS attained
without any expenditure: E[X|Y,U_i]=T/2 for both i, λ_i=1/2, and the
redesigned single bit sign(T) gives gain 1/π, MSE 1−1/π. Thus even after
allowing arbitrary nonlinear archives there is no adaptive improvement in
this very same Gaussian instance. Its strict frozen-bit advantage does not
answer the strictly stronger unrestricted-encoder question for correlated
Y and pilots where none of the fixed binary codecs attains its genie.
This is the distinction between improving a deployed representation and
recompiling the representation under the same bit budget.

## Two additional no-advantage regimes with finite memory
1. **Scalar-index archive.** Suppose the archive is an arbitrary (possibly
many-level or randomized) function of a single linear statistic S=wᵀY,
and every scalar standardized pilot V_i is independent of X. Let i* maximize
absolute Corr(S,V_i). Flip pilot signs if needed. Given V_* the decoder can
simulate V_i by multiplying with the correlation ratio and adding independent
standard Gaussian of complementary variance. The resulting joint law
(X,S,V_i) is exact (Gaussian, zero Cov(X,V_i) and correct Cov(S,V_i)).
Thus after any label the fixed strongest pilot can simulate the action choice
and its entire read, without a second ticket. Holds for one pilot budget;
does not assume general non-collinear Y can be accessed from S.
2. **Antipodal binary archive.** For any deterministic binary encoder
M(−Y)=1−M(Y) except null events in a centered jointly Gaussian model, the
reflection (X,Y,U_i)↦(−X,−Y,−U_i) makes its two branch gains equal for each
pilot, even with non-collinear pilot loadings. Choosing an action on the
observed bit is therefore no better than the best fixed pilot. This includes
an odd nonlinear sign encoding, not merely a linear threshold. The frozen
gate construction deliberately breaks this complement symmetry.

Unlike R134's Gaussian mixture and envelope-only sensors, the primary input
here is natively linear and jointly Gaussian throughout. Unlike the R133
full-raw result, it conditions on a nonlinear finite archive; after a gate,
different independent Gaussian nuisance directions become useful on different
branches. The general hypothesis that such branch specialization can beat
every recompiled fixed **with the same bit budget** under all-linearly
Gaussian inputs remains open here. No instrument, hardware, native signal,
model training or field-physical output is involved.
