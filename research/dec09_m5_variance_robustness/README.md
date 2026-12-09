# M5: an arbitrarily small variance difference can destroy the two-state rule

**Result.** For every positive standard-deviation perturbation size
\(\epsilon\), one suitably chosen three-state scalar Gaussian cell with
strictly ordered means and monotone labels \(0,0,1\) has strictly larger
minimax risk than **every** two-state subset. It uses one fixed observation,
known variances, and allows all measurable randomized terminal decoders.
The means stay in a bounded band as \(\epsilon\downarrow0\); a same-label
mean gap contracts. In contrast, any fixed finite mean geometry with a
strict common-variance safety gap has an explicit nonzero perturbation
region in which an opposing pair remains exact.

The [equal-variance run theorem, bbc31f0](https://github.com/20171806011/EM-FloatFormer/commit/bbc31f0)
would give two states for \(0,0,1\), and the minimizing binary decision
would have one threshold. Both conclusions fail here. The possibility of
nonmonotone normal likelihood ratios with unequal variances is classical
(e.g. [DeCarlo 1998](https://www.columbia.edu/~ld208/psymeth98.pdf),
[Metz and Pan 1999](https://pubmed.ncbi.nlm.nih.gov/10069933/)); the claim
here is the exact three-state minimax obstruction and how it approaches,
but does not preserve, the equal-variance limit.

## Model and oracle-equalized cut

For one label-1 distribution \(Q\) and two label-0 distributions \(P_1,P_2\),
a measurable rule is any probability \(d(y)\in[0,1]\) of declaring 1.
The objective is the maximum statewise misclassification probability, not
an average under a particular deployment prior. Use standardized units:
\[
 P_2=N(0,1),\qquad Q=N(2a,1),\qquad P_1=N(m,s^2),
 \qquad a>0,\quad s=1+\epsilon>1.
\]
Only \(m,u,\ell\) below are chosen; \(a\) can be kept fixed while
\(\epsilon\to0\). For a finite upper cut \(u\) sufficiently large there
is a unique \(\ell=\ell(u)\in(0,a)\) satisfying
\[
 P_2([\ell,u])+Q([\ell,u])=1 .
\tag{1}
\]
The sum decreases strictly and continuously in \(\ell\); at \(\ell=0\)
it is eventually \(>1\), and at \(\ell=a\) it is strictly less than the
sum of the two matched upper tails, which is 1. As \(u\to\infty\),
\(\ell(u)\uparrow a\): increasing \(u\) requires increasing the lower cut,
and continuing (1) to the limit gives the unique equalizing lower cut
\(a\) for the unbounded upper tail.

Now choose the unique \(m\in(-\epsilon\ell,0)\) such that
\[
 P_1([\ell,u])=P_2([\ell,u]) .
\tag{2}
\]
At \(m=-\epsilon\ell\), the two upper tails above \(\ell\) are identical
after standardization, but \(P_1\) has a strictly larger tail above \(u\):
\((u+\epsilon\ell)/(1+\epsilon)<u\). Its interval mass is therefore
strictly smaller. At \(m=0\), as \(u\to\infty\) the interval-mass
difference tends to \(\Phi(-a/s)-\Phi(-a)>0\), so it is positive for all
sufficiently large \(u\). The left-to-right increase of the shifted
\(P_1\) interval mass is strict when \(m\le0<\ell<u\), since its derivative
is \([\phi((\ell-m)/s)-\phi((u-m)/s)]/s>0\). This proves existence and
uniqueness in the open interval. The means \(m<0<2a\) are strictly
ordered with labels \(0,0,1\), and \(|m|<\epsilon a\).

Set \(\rho=P_2([\ell,u])\). Equations (1)–(2) make all three errors of the
interval rule \(d(y)=\mathbf 1\{y\in[\ell,u]\}\) equal to \(\rho\).
As \(u\to\infty\), \(\rho\to\Phi(-a)<1/2\). Choose \(u\) large enough
for \(\rho<1/2\) and the ratio condition below. This is a construction,
not a discretized optimization.

## Exact lower bound, even under randomized decoding

Let \(p_1,p_2,q\) be the three densities. As functions of the report put
\[
 A(y)=p_1(y)/q(y),\qquad B(y)=p_2(y)/q(y).
\]
The function \(B(y)=e^{-2ay+2a^2}\) decreases strictly.
The logarithm of \(A(y)\) is a quadratic with positive leading coefficient
\(g=(1-s^{-2})/2\). In particular,
\[
 \log A(u)-\log A(\ell)
 =(u-\ell)\big[g(u+\ell)+m/s^2-2a\big]>0
\tag{3}
\]
for sufficiently large \(u\), uniformly over \(m\in[-\epsilon a,0]\).
Thus \(A(u)>A(\ell)>0\) and \(B(\ell)>B(u)>0\).
The equations
\[
 \alpha A(\ell)+\beta B(\ell)=1,\qquad
 \alpha A(u)+\beta B(u)=1
\]
have strictly positive solution
\[
 \alpha=\frac{B(\ell)-B(u)}{A(u)B(\ell)-A(\ell)B(u)},\qquad
 \beta=\frac{A(u)-A(\ell)}{A(u)B(\ell)-A(\ell)B(u)} .
\]
The denominator is positive, by the same two strict monotonic endpoint
inequalities. Despite the unequal variances, \(A\) itself is strictly
convex: \(A''(y)=A(y)[2g+((\log A)'(y))^2]>0\).
The sum \(\alpha A+\beta B\) is therefore strictly convex, equals 1 at
both endpoints, is less than 1 strictly inside, and greater than 1
strictly outside. The outside claim follows by writing the nearer cut
as a strict convex combination of the outside point and the farther cut.

Under the normalized positive weights \((\alpha,\beta,1)\), reporting
the higher weighted label density is pointwise Bayes-optimal. A randomized
decision cannot reduce this affine weighted error. The strict comparison
away from the two measure-zero boundaries makes the Bayes rule exactly
the constructed interval. Since all three state errors equal \(\rho\),
this positive prior lower-bounds every reader's worst error by \(\rho\),
which proves equality. It also proves uniqueness almost everywhere of the
full minimax rule and its **two** thresholds, although the ordered labels
have just **one** change.

## Why every pair is strictly easier

- The two negative states alone have zero risk.
- The \(P_2,Q\) pair has exact minimax error \(r_0=\Phi(-a)\), attained by
  the midpoint one-sided threshold, which is also its unique equal-prior
  Bayes rule away from one point. The full bounded interval differs on
  a positive-probability tail, so its average error on that pair,
  \(\rho\), is strictly larger than \(r_0\).
- For the \(P_1,Q\) pair, (3) implies
  \(p_1(\ell)/p_1(u)<q(\ell)/q(u)\). Move both interval endpoints left,
  to \(\ell-h\) and \(u-vh\), choosing \(v\) strictly between these ratios.
  At \(h=0\) the derivative of \(P_1\)-acceptance is
  \(p_1(\ell)-v p_1(u)<0\), while that of \(Q\)-acceptance is
  \(q(\ell)-v q(u)>0\). For small \(h>0\) this improves both respective
  error rates strictly below \(\rho\). No further assumption about the
  exact two-state minimax rule is needed.

For any \(\epsilon>0\) the maximum of the pair optima is thus strictly
less than the exact full minimax risk. A cap between them defeats all
pair checking. The claim is not that the risk **gap** stays large as
\(\epsilon\downarrow0\), or that the same separated means are a
counterexample for all perturbation sizes.

## Certified concrete cap separation

Set \(a=1/5,\ s=6/5,\ u=13/4\). Solve (1)–(2), giving
\(\ell\in[0.1964671478,0.1964671480]\) and
\(m\in[-0.031490838,-0.031490836]\), with (3) positive throughout these
brackets. The rational replay encloses exact full minimax risk in
\([0.421545,0.421546]\). The \(P_2,Q\) pair risk lies in
\([0.420740,0.420741]\). On \(P_1,Q\) the explicit alternative interval
\([19547/100000,3203/1000]\) has the two errors in
\([0.421478,0.421479]\) and \([0.421501,0.421502]\).
Consequently **every pair passes \(0.42152\), while the three-state
cell fails it**. These are rationally bounded Gaussian probabilities,
not sampled accuracies. The existence proof covers arbitrarily smaller
relative variance changes, with the same fixed \(a\).

## Fixed-geometry stability: one checkable sufficient condition

For contrast, hold finitely many distinct means fixed in a two-run cell.
In the baseline common-variance experiment let \(P_\mathrm{L}^0,P_\mathrm{R}^0\)
be the nearest opposing means, \(d_0\) their midpoint rule, \(\rho_0\)
their exact pair risk, and
\(\gamma_j=\rho_0-R_j^0(d_0)>0\) for every other state. Let \(\eta\) upper
bound the total-variation perturbation per state. Choose a compact set
\(E\) away from a small neighborhood of the midpoint and put
\[
  T_j=P_j^0(E^\complement),\qquad
  C_j=\sup_{y\in E}\frac{p_j^0(y)}
             {|p_\mathrm{R}^0(y)-p_\mathrm{L}^0(y)|}.
\]
The denominator has no zero on \(E\), so \(C_j<\infty\). If
\[
 T_j+(4C_j+2)\eta\le\gamma_j
 \quad\text{for every extra state,}
\tag{4}
\]
the original nearest pair still attains the full perturbed minimax risk.

To verify this, let \(d_*\) be a minimax reader for the perturbed pair
(its compact two-state prior maximizer gives an attained rule by the
argument of bbc31f0; the two Gaussian densities are distinct analytic
functions, hence any weighted-density ties form a null set).
The perturbed pair risk lies within \(\eta\) of \(\rho_0\).
Its baseline equal-prior regret is consequently \(\le2\eta\), so the
pointwise Bayes penalty identity gives
\(\int|p_\mathrm{R}^0-p_\mathrm{L}^0||d_*-d_0|\le4\eta\).
Each extra state's baseline risk can increase by at most \(T_j+4\eta C_j\)
on changing the rule; perturbing its law adds at most \(\eta\).
Condition (4) places its new risk below or at
\(\rho_0-\eta\), hence no higher than the perturbed pair risk.
A large compact set minus a sufficiently narrow midpoint interval makes
all the \(T_j\) smaller than the strictly positive \(\gamma_j\), so
(4) allows a nonzero perturbation size. For same-mean standard-deviation
changes one may safely take
\(\eta=\max_j|\log(\sigma_j/\sigma)|\), by integrating the \(L^1\) norm of
the Gaussian density's log-standard-deviation derivative
(\(\frac12 E|Z^2-1|\le1\) in the total-variation norm, \(Z\sim N(0,1)\)).
This stability condition uses the baseline decision margins, not a claim
that arbitrary nearby Gaussian cells have the same support. In the
construction \(m\to0\) so this margin degenerates.

## Checkability and limits

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true VarianceRobustness.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks ten scaled-integer steps: lower-tail matching and
strict upper-tail order, the quadratic ratio difference, positive
two-cut prior and matching equations, pair-improving direction, affine
randomized loss, and the two scope/numerical inequalities. The analytic
normal integrals, strict convexity, implicit-root existence and TV margin
proof appear above and are not end-to-end in Lean. The rational oracle
uses integrated Taylor remainders with opposite signs, a certified Machin
normalizer bracket, and independent exponential bounds; it checks both
implicit root brackets, strict cut orientation, and every pair against
the declared cap. The example has no extra actions, unequal query budget,
empirical residual, actual recording or model behavior.
