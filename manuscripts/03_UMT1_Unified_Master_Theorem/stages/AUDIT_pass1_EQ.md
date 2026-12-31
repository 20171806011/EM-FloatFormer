# UMT-1 / Pass 1: independent referee audit of EQ1–EQ9

**Scope.** I read the 522-line version of `stages/M3_quotient.md`, the 504-line
`repro/check_quotient.py`, the master conventions and the AR1–AR3 statements.
I checked the use of those archive results, not their long internal proofs.
References below are section labels and line numbers in this reviewed version.
The additional verifier is `repro/check_audit_eq.py`. I did not modify the
chapter or its original verifier.

**Verdict.** I found no counterexample to the displayed EQ1–EQ9 formulas
under the intended independent-noise experiments, invariant front end where
claimed, and the stated AR hypotheses. In particular the triangular raw-side
cost, the stopping-time truncation and both joint-limit converses survive.
There is one real quantifier issue with the *extra iterated-limit sentence*
in EQ9. The independent-noise convention should be written explicitly because
the results fail under the weaker reading. The edits below are proposed, not
assumed to have been made.

## Findings and recommended fixes

### EQ-A1 — Medium: the joint rate hypothesis does not guarantee the fixed-alphabet inner limit

EQ9 (383–392, 488). The simultaneous theorem concerns sequences with **both**
$M,m\to\infty$ and $\ln N/m\to R$. The sentence taking $m\to\infty$ first
at each fixed $M$ needs an additional convention, for instance
**take $N=N_m$ independent of $M$ with $\ln N_m/m\to R$ for the iterated
limits**. This suffices by the fixed-alphabet oracle, EQ8 and EQ8u; the other
order is zero even without a cap on the cache.

Why this is not just punctuation: take $R=1/10$ and
$N_{M,m}=\lceil\exp(m[R+(-1)^m/(8M)])\rceil$. This array obeys the joint
rate hypothesis. For every fixed $M\ge2$ the two subsequences give different
inner limits. Indeed the fixed-$M$ rate response is strictly increasing for
$0<R<\ln M$. To see this, conditional on $q\ne0$ the maximizing action for
$\operatorname{Re}(\bar a\bar q D)$ is unique almost surely. For $M>2$
each pairwise tie is a nonzero linear projection of $D$ equal to zero.
Along the corresponding direction in the observation plane this projection
has strictly positive derivative: the covariance in EQ8 is positive definite
since all roots have positive weight and are not collinear. Integrate along
parallel lines using the observation density. This also gives $q\ne0$ a.s.;
for $M=2$ use the real tanh formula. Consequently
$\lambda L'_q-L_q$ tends to $\ln M$: it is $\ln M$ minus the expected
entropy of the tilted action weights, whose entropy tends to zero and is
bounded. Its strict increase and $L_q''>0$ imply strict increase of the
optimal gain up to that rate. Apply the fixed-$M$ CFO alignment argument
and EQ8 separately to even and odd $m$. This caveat **does not affect EQ9b**.

### EQ-A2 — Medium if omitted: independence from latent variables

EQ2 (39–51) and EQ7 (244–249), hence EQ8–EQ9. Add one blanket convention:
all additive noises are mutually independent proper complex standard
Gaussians, jointly independent of all latent signs, phases, frequencies,
private symbols, queries and initial algorithmic tapes. Pilots in EQ6 have
fresh such noises. The words “independent noises” may well intend this,
but independence among noise coordinates alone does not suffice.

* In EQ2, let $W_0,W_1$ be iid, and
  $S=\operatorname{sgn}\operatorname{Re}(W_0\overline W_1)$. The sign is
  fair, and independent copies give independent signs. As $\gamma\downarrow0$
  the measured statistic tends to $S$ a.s., so the error tends to zero,
  not to $1/2$.
* In EQ7 use a circle carrier, one pilot at zero, one $C_2$ payload at
  time 1 and uniform CFO on $[-\pi,\pi]$. If $S=\operatorname{sgn}\Re W'$
  with the payload noise independent of every other noise, the coset is
  $1+2\mathbb Z$ but $E[S\Re Z]=E|\Re W'|>0$. The supposed blind moment
  is visible. With exogenous noise both examples are excluded.

### EQ-A3 — Low: delimit the invariant statistic and editing assertions

* EQ4 (125–134): for the non-MAP extension say **an invariant per-cell
  binary symmetric statistic**, using its actual crossover in the construction.
  Symmetry of the transition probabilities alone does not say that a
  realization commutes pathwise with a given group action. The lower bound
  requires neither invariance nor such a statistic.
* EQ1 (26–35): the affine edit comparison is for each pair of fixed rules
  evaluated under the specified independent-flip law, or edits for which
  that law is retained conditional on the editor's information. It is not
  a guarantee on a reference slice selected by observing the very flip being
  scored. On $F=-1$, changing $Z$ to $-Z$ changes clean error by $+1$ and
  latent error by $-1$. This is not the original experiment.
* EQ7 (244, 288–293): state finite families of windows for the finite
  Fourier product proof, and condition the shifted-normal description of
  the raw segment statistic on the actual phase and CFO. Unconditional
  random shifts need not give independent shifted normal coordinates.

### EQ-A4 — Low: verifier fidelity, not a failed inequality

The original check at lines 143–147 uses a row/depth-dependent renaming of a
symbol, not a single persistent physical cell. It correctly tests a local
renaming; it does not test a shared latent tape stored at encoding. At lines
393–405 the variable $Q$ is reused for the paired-oracle denominator before
the batch-size check. Retain distinct names for the witness and alias
denominators. The independent checks below explicitly separate these choices.
Overlapping enclosures in the original verifier are consistency checks,
not proofs of exact equality.

## Referee reconstruction of the main cuts

**EQ1–EQ2.** Simulating the marks by publicly exposing a source-independent
tape can improve the binary reader. The statement correctly uses *upward
closed error bounds*, not equality of minima for each simulated archive.
For instance let $X,Y,T$ be independent fair bits, with cells
$(T,T\oplus X),(T,T\oplus Y)$ and label $T\oplus X$. The optimal physical
zero-read and full-read errors are $(1/2,1/4)$; exposing $T$ gives
$(1/4,1/4)$. For a canonical binary label the extra marks add no conditional
information. The second derivative ratio of the two Bernoulli KL functions
is $\kappa^2 q(1-q)/[\beta(1-\beta)+\kappa^2q(1-q)]$, so the interior
lower and global upper constants follow by integration. In the Gaussian
pair, the independent difference and sum under a plus sign have squared
mean lengths $0,2\gamma$; the central exponential tail gives
$e^{-\gamma}/2$. For the four-point product both the constant and linear
phase coefficients sum to zero. Neither argument licenses a reduction
of arbitrary raw access with latent loss to one hard bit.

**EQ3.** The log-mgf comparison uses chords separately on each side of zero,
not an unjustified replacement of the sensor by an erasure channel in
Blackwell order. The derivative sign is that of
$(1-\alpha)\sinh(ct)-\alpha\sinh((1-c)t)$. For $c<1/2$ the ratio decreases,
so an interior turning point can only be a maximum. The limits at zero
and infinity enforce both candidates for $c$. The conjugate of $\ln\cosh$
then gives the claimed KL inequality for any reweighting of the observation.
The rare-flag construction is legal on the erasure sensor's finite support:
choose $s\le1/\max(dQ/dP)$; the complementary divergence is $O(s^2)$.
Tensorization uses independence of past signs from $(S_i,L)$ **given
past observations** before projecting, then applies the scalar bound
conditional on those observations. It does not assume posterior independence
given the label.

**EQ4.** In the triangular order the second application of EQ3 is under
$Y_1=y_1$ and an independent public tape, where bank 2 retains its original
law. Conditioning instead on the latent first bank is generally wrong for
the full-read decoder. A strict example is two independent half-erasure
sensors, and $L=1_{\{Y_1=*\}}\oplus1_{\{Y_2=+\}}$. Then
$I(S_1,S_2;L)=0$, but the raw-side triangular information equals
$h(1/4)-(\ln2)/2>0$. Averaging the two correct orders and using the
binary error indicator gives the two entropy tangents with coefficient
$\Lambda$, not $2\Lambda$. Padding to $m$ clean positions gives for either
endpoint $z$ the upper bound
$(n(D-z)+(m-n)(1/2-z))/m$, at most the one used in EQ4a. This is an upper
bound on the constructed clean error, hence a lower bound on necessary
raw resources. The padded subsequence is enough for a **liminf** with
fixed $k$. In the two achievability branches, the XOR coin compensates
even when $\tau=0$, and $n=\lfloor n'/(1-u)\rfloor$ indeed implies
$n-n'\le\lfloor un\rfloor$. The rate statement at zero slack requires
the symmetric small-noise hypothesis for its upper half. No AR critical
window has been silently closed.

**EQ5–EQ6.** Divisibility makes the torus action on a finite label set
trivial; a nonequivariant covering grid does not contradict that result.
For the adaptive likelihood calculation, retain the pre-sampled
frame-independent data and policy tapes, not unobserved future pilot values.
For the common truncated rule the averaged shifted-to-base transcript KL
is $C\,E[N^{\rm tr}]/d\le Cp/d$ by Haar translation. The projected event
is *shifted success without a truncation flag*. Its base probability is
at most $\eta/d$ by disjointness and inclusion in original failure. Under
the shifted law its probability is precisely the original probability of
success and $N\le p$, averaged over frames. Unseen coordinates remain joint
product Haar on each completed cylinder. These facts prove both terms of
the minimum in EQ6, including the case when the shifted probability is
smaller than $\eta/d$. On abort, a fair bit adds at most $1/2$ error, and
the path cap forces the original path to have used at most $p$ pilots.
The truncation, not subtraction of an expected cost, justifies the additive
cut. For $p_1$ the KL monotonicity is strict; for $p_2\ge0$ a cap of $p_2$
would give success at most $\xi/2$. The remaining noncritical gap is at
least $\xi-3\xi/8>0$. The factor comparison for the circle uses
$\sin(3r/2)\le(3/2)\sin r$ on the stated range.

**EQ7–EQ8.** The Fourier orders in the conjugate numerator are independent
angle monomials; different orders with the same CFO argument cannot cancel.
Eliminating the first pilot leaves precisely $h x_j+\mathcal L$, without
taking a closure. The finite-axis oracle leaves iid product marks
independent of the pilot in its own frame. Conditioning on $q$ is legal
in the upper bound and does not require that the decoder know it: the
random codebook law in the lower bound is the same for all $q$. Expected
scores are bounded, including at $R=0$ and at saturation. In EQ8u the
circle proxy is observable without the line. Conditional expectation
contracts its mean discrepancy; rounding the private symbol and the action
costs respectively $2\gamma\pi/M$ and $\pi/M$. No $m$-fold joint
total-variation approximation is needed.

**EQ9.** I checked the following potential failure points separately.

1. The gamma reweighting gives $e^{-\gamma}\gamma^k/k!$. The two series
   factors contribute $e^{2\gamma}$ and the centered gamma exponential
   contributes $e^{\gamma/2}$, yielding $e^{3\gamma/2}$, not $e^\gamma$.
   The bounded sixth moments in the proof give uniform integrability.
   For the root-density derivative, the small-radius Fourier denominator
   is bounded away from zero. The large-radius comparison uses the mixture
   log derivative instead, with tail $e^{-c_\gamma M^2}=o(v_M)$.
2. Under a shift $2\pi Q/M$ the time-1 symbols rotate by the **negative**
   phase; only the $\sqrt2$ group changes its marginalized observations.
   Iteration over the prior gives $O(Q/M+\sqrt{m v_M}\,M/Q^2)$ for the
   modulus of the *integrated* complex score. The Pell choice works even
   when the candidate scale is below one by setting $Q=1$ there.
3. The positive-gain witness uses disjoint batches and unused targets.
   The $r_t$ powers cancel the carrier; $M(p+\sqrt2q)$ stays in a compact
   subset of $(0,1]$. No real-valued witness is written to the cache.
   Positive fixed rate is essential for a nonvanishing covered fraction.
4. In the inverse frequency fit, a nonzero nearest integer $k$ forces
   $\|\sqrt2 k\|_{\mathbb Z}\ge1/(4M)$ by the irrational quadratic
   identity. Thus the global inverse chord bound costs $O(M)$ rather
   than a local derivative alone. Using the same targets to estimate
   frequency is allowed by the pointwise score comparison.
5. In the paired oracle, $H e^{ib'h} S_j$ are independent uniform roots
   independent of the root and branch, in the lower-member frame. The
   auxiliary likelihood ratio depends only on the $\sqrt2$ group.
   The common posterior multiplier is $1-z+ze^{-ih}$, not a mark-specific
   phase. The product affinity bound and $h\in[\pi/3,\pi]$ leave an average
   amplitude deficit of at least $e^{-C A}/24$ after including the paired
   mass, with a possibly changed constant $C$. For circle marks a common
   rotation drops out of the conditional codebook expectation. This proves
   a strict deficit at bounded $A$, not an explicit critical profile.

## Independent finite certificates

Both commands passed with assertions enabled:

```text
python -B -X utf8 repro/check_quotient.py
python -B -X utf8 repro/check_audit_eq.py
```

The second script independently enumerates the persistent-tape example,
2,040 nonconstant binary joint maps across four ternary sensor laws, adaptive
stopped likelihoods at five caps for a three-coordinate binary pilot analogue,
and the direct versus factored posterior in a $C_4$ paired-branch experiment
with all two-row codebooks. It checks distinct Pell choices for every
$2\le M\le8192$. These are finite, not asymptotic, tests.

**Independent finite power enclosure.** This uses no radius bins. For
$Z=1+W$, $X=|Z|^2$, write $b_j(x)$ as in EQ9. For any real polynomial $h$
put $L=2E[Z^k h(X)]-E[X^k h(X)^2]$. Angular integration and completing a
square give

$$
0\le v_k-L=e^{-1}\int_0^\infty e^{-x}x^k
   \frac{(b_k-h b_0)^2}{b_0}\,dx
\le \tfrac12\int_0^\infty e^{-x}x^k(b_k-h b_0)^2\,dx .
$$

The inequality uses $b_0\ge1$ and $e>2$. Compute $L$ exactly from
$E[Z^u\bar Z^v]=\sum_j\binom uj\binom vj j!$. For the upper integral,
multiplying the series and applying the binomial convolution gives

$$
\int_0^\infty e^{-x}x^s b_a b_b\,dx
=\sum_{j\ge0}\frac{(s+j)!\binom{2j+a+b}{j}}{(j+a)!(j+b)!}.
$$

Indeed the coefficient convolution is the sum of
$\binom ji\binom{j+a+b}{i+a}/[j!(j+a+b)!]$ over $0\le i\le j$.
For $j\ge96$ and $s,a+b<96$, the successive term ratio is at most
$18/(j+1)<1/2$. Integral bounds use integer outward rounding and a doubled
first tail term. The script selects a rational degree-23 trial polynomial
by solving a grid-rounded Gram system. Optimality of that fit is irrelevant:
the inequalities are evaluated anew on the actual coefficients, with
outward signs in the residual. The independent enclosures at $\gamma=1$ are

$$
\begin{aligned}
0.006175201 &<v_4<0.006175206,\\
1.0211214\,10^{-6}&<v_8<1.0211218\,10^{-6},\\
2.7024553\,10^{-16}&<v_{16}<2.7024556\,10^{-16}.
\end{aligned}
$$

These lie strictly inside the stated chapter intervals. They do not prove
the asymptotic equivalent, a continuum law for other time geometries, a
critical limiting profile, or a universal archive or editing theorem.
