# M5: the exact Gaussian witness size is the number of label runs

**Four-run answer.** A finite \(0,1,0,1\) cell under a single scalar Gaussian
observation of common positive variance always has a four-state witness
with exactly the same minimax risk, one state from each run. If distinct
labels have distinct means, **no** subset of three states has that exact
risk. This remains true with randomized decoding. More generally, for
\(s\) changes in ordered labels the exact risk-preserving count is \(s+1\).
The result is conditional on one fixed Gaussian location experiment, not
a bound for arbitrary stochastic cells or changing sensor actions.

## Setting and statement

There are finitely many true means \(\mu_1<\cdots<\mu_N\) with known binary
labels \(\lambda_i\). A label **run** is a maximal contiguous block with
the same label. The observation is one \(Y\sim N(\mu_i,\sigma^2)\), with
the same \(\sigma>0\) for every state. A decoder \(d(y)\in[0,1]\) is the
conditional probability of reporting 1. Write \(R_i(d)\) for its
misclassification probability at state \(i\), and
\(\rho(S)=\inf_d\max_{i\in S}R_i(d)\) for a nonempty cell \(S\).

Same-label duplicates of a mean can be discarded without effect. If
different labels share a mean, that pair has risk \(1/2\) and witnesses
the full cell's risk (a fair coin attains it everywhere). For a constant
label, one state suffices with risk zero. Otherwise use the stated
strictly ordered distinct means and \(s\ge1\) changes. Then:

1. \(0<\rho(S)<1/2\). A minimax rule is deterministic almost everywhere,
   is unique up to null sets, and changes decision **exactly \(s\) times**.
2. There is a set \(T\) with \(|T|=s+1\), one state in each run of the full
   cell, with \(\rho(T)=\rho(S)\). Every smaller nonempty subset has
   strictly smaller risk.
3. Thus a cell failing a declared error cap strictly has a witness of
   size at most \(s+1\). For every such full cell some caps require all
   \(s+1\) states, namely caps between the largest risk of any smaller
   subset and the full risk. This is not a claim that every possible cap
   requires \(s+1\) states. Equivalently the exact full risk is the
   maximum over subsets choosing one state per run.

The earlier [three-state Gaussian theorem, cfa283c](https://github.com/20171806011/EM-FloatFormer/commit/cfa283c)
gives more information in the three-run case: it locates the witness
directly from the two closest flanks and a middle endpoint, and gives a
one-dimensional quantile formula. The current theorem locates one state
per run but does not identify it from endpoint distances for a general
number of runs. It extends the local sharp
[symmetric example, 2afdf918](https://github.com/20171806011/EM-FloatFormer/commit/2afdf918),
not the [arbitrary-law unbounded witness result, 7865b4bf](https://github.com/20171806011/EM-FloatFormer/commit/7865b4bf).

## 1. Sign changes of exponential sums

We use the generalized Descartes variation count (see
[Jameson, *Counting zeros of generalised polynomials*](https://doi.org/10.1017/S0025557200179628));
here is the argument for the real finite sums needed here.
For distinct real \(\gamma_1<\cdots<\gamma_M\) and nonzero real coefficients
\(b_i\), the number of real zeros, **including multiplicity**, of
\(\sum_i b_i e^{\gamma_i y}\) is no larger than the number of sign changes
in \((b_i)\). In particular there are at most \(M-1\).
Zero coefficients are deleted first. Multiply the function by the
positive \(e^{-\gamma_1 y}\) to write
\(H(y)=b_1+\sum_{i>1}b_i e^{(\gamma_i-\gamma_1)y}\). By induction the
derivative \(H'\) has at most the variation in \((b_2,\ldots,b_M)\) zeros.
The case \(M=1\) is constant and nonzero. Rolle's theorem, counting the
loss of one at each multiple root, gives \(Z(H)\le1+Z(H')\). If \(b_1,b_2\)
have different signs this is the desired count. If they have the same
sign and \(H\) has a first root, both \(H\) and \(H'\) have that initial
sign for sufficiently negative \(y\), whereas a secant from a sufficiently
negative point to the first root has the opposite sign. The mean value
theorem and continuity give one additional root of \(H'\) **before** the
first root of \(H\). Combining it with the roots at and between roots of
\(H\) gives \(Z(H)\le Z(H')\), as needed. Finiteness follows by the same
induction and Rolle (arbitrarily many zeros would force arbitrarily
many derivative zeros); multiplicity is well-defined by analyticity.
Such an exponential sum is not identically zero if any coefficient is
nonzero, since the first nonzero term dominates after factoring out its
exponential at \(-\infty\).

## 2. The least favorable prior forces all \(s\) crossings

Write \(p_i(y)\) for the Gaussian density of state \(i\). For a probability
vector \(\pi\), set
\(g_b(y)=\sum_{i:\lambda_i=b}\pi_i p_i(y)\) and
\(B(\pi)=\int\min(g_0,g_1)\). This is the Bayes risk, since at each report the
posterior loss is affine in \(d(y)\), minimized by reporting whichever
label has higher weighted density. It is continuous in the finite prior
simplex: the change in the integral is bounded by \(\sum_i|\delta\pi_i|\).
For every prior,
\[
 B(\pi)=\tfrac12(1-\|g_1-g_0\|_{L^1})<\tfrac12.
\]
Indeed \(g_1-g_0\), after division by the strictly positive centered
Gaussian \(p_0^{\rm cen}\), is the nonzero exponential sum
\[
 F_\pi(y)=\sum_i (2\lambda_i-1)\pi_i
             \exp\!\left(-\mu_i^2/(2\sigma^2)\right)
             \exp(\mu_i y/\sigma^2).
\tag{1}
\]
Its nonzero coefficient signs are inherited from the labels. Thus a
maximizer \(\pi_*\) exists by compactness and has \(B(\pi_*)<1/2\).
A prior supported on an opposing-label pair already has \(B>0\), since
both densities are everywhere positive.

To justify minimax without assuming a particular finite-state minimax
lemma, let \(d_*(y)=\mathbf 1\{F_{\pi_*}(y)>0\}\).
The exponential root count gives only finitely many ties, null under
every state. Differentiate \(B((1-\tau)\pi_*+\tau e_i)\) at \(\tau=0^+\):
where no tie occurs the same affine branch of \(\min\) gives the
derivative, and it is dominated in absolute value by an integrable
\(p_i+g_0+g_1\). Its integral is \(R_i(d_*)-B(\pi_*)\le0\) by maximality.
Hence \(d_*\) is minimax with risk \(B(\pi_*)\); the reverse bound for every
reader is its \(\pi_*\)-weighted average error. Every state with
\(\pi_{*i}>0\) is **active**, i.e. its risk equals \(\rho(S)\), because
the weighted risks average to that common upper bound. Moreover every
minimax reader must also be \(\pi_*\)-Bayes, where the strict pointwise
comparison off the ties determines even a randomized reader uniquely.

Let \(t_1<\cdots<t_k\) be the sign-changing boundaries of \(d_*\); ties
without sign changes are immaterial. Section 1 applied to (1) gives
\(k\le s\) even if the prior gives zero mass to several states. For the
opposite inequality, let
\[
 H(\mu)=\Pr_\mu(d_*(Y)=1)
       =d_*(-\infty)+\sum_{j=1}^k \Delta_j\Phi((\mu-t_j)/\sigma),
\]
where \(\Delta_j=\pm1\) is the jump, and \(\Phi\) is the standard normal
CDF. Individual risks below \(1/2\) imply \(H(\mu_i)<1/2\) for label 0
and \(H(\mu_i)>1/2\) for label 1; across the \(s\) label changes
\(H-1/2\) must have at least \(s\) distinct zeros. A constant decision
cannot do this. For \(k\ge1\), \(H'\) is a signed sum of \(k\) equal-width
Gaussians centered at the thresholds; factoring out the centered
positive Gaussian gives \(k\) distinct exponential terms. It has at
most \(k-1\) zeros by Section 1, so Rolle gives at most \(k\) zeros
for \(H-1/2\). Hence \(k=s\). The cap of \(s\) zeros **counting
multiplicity** for \(F_{\pi_*}\) now implies that all boundaries are
simple and there are no extra tangencies. The original rule cannot
degenerate to fewer thresholds.

## 3. Sparsify without creating extraneous roots or reversing labels

For each active state in the support of \(\pi_*\) form
\[
v_i=(2\lambda_i-1)(p_i(t_1),\ldots,p_i(t_s))\in\mathbb R^s.
\]
The convex combination with weights \(\pi_*\) is zero. A new convex
combination can retain zero using at most \(s+1\) of these same states.
For completeness, if the current support is larger, the augmented
vectors \((v_i,1)\) are linearly dependent. Choose a nonzero dependence
\(\eta\) with \(\sum_i\eta_i v_i=0\) and \(\sum_i\eta_i=0\); it has
both signs. Subtract \(\min_{\eta_i>0}\pi_i/\eta_i\) times \(\eta\) from
the weights, preserving nonnegativity, total mass, and all the boundary
equations, and eliminating at least one positive weight. Repeat.

The sparse prior's analogue of (1) has zeros at all \(s\) distinct
\(t_j\). It is nonzero because the retained means are distinct and
the sparse weights sum to one. It has at most \(s+1\) terms. The
multiplicity and variation count now force **exactly \(s+1\) terms**,
all \(s\) roots simple and no others; the retained signs must alternate.
With \(s+1\) runs in the full cell, this requires one retained state from
each run, preserving the first sign. The original prior also meets
every run, otherwise it could not have \(s\) sign changes in its
coefficients. Both sums therefore have the same initial tail sign and
exactly the same simple roots, so the same Bayes decision on every
interval between them. There is neither freedom to reverse orientation
nor an unaccounted extra root from the compression. All retained
states are active for the original rule, so the new prior still has
Bayes risk \(\rho(S)\), now certified only by the selected subset.

Conversely, suppose a subset with fewer than \(s+1\) states had equal
risk. Its own least favorable prior, extended by zeros, would have Bayes
risk \(\rho(S)\). The full minimax rule would then have to be Bayes for
that prior, since its weighted risk is at most \(\rho(S)\) and cannot
be lower than the prior's Bayes risk. But its almost-everywhere unique
Bayes rule cannot have \(s\) crossings when the sum has at most \(s\)
nonzero exponential terms, a contradiction. This proves exact minimal
support as well as sufficiency.

## 4. Explicit four-state strict separation

Take means \((-b,-a,a,b)=(-3/2,-1/2,1/2,3/2)\), labels \(0,1,0,1\), and
\(\sigma=1\). By symmetry consider reporting 1 on
\((-w,0)\cup(w,\infty)\). For any positive mean \(\mu\) its acceptance is
\[
 A(w,\mu)=\Phi(-\mu)+\Phi(w+\mu)-\Phi(w-\mu).
\]
The errors are \(A(w,a)\) for the inner pair and \(1-A(w,b)\) for the
outer pair. Their equality is the unique root of
\(A(w,a)+A(w,b)=1\) at \(w>0\): acceptance decreases strictly with
\(w>0\), and the sum starts above 1 and ends below 1. A prior with equal
weights within each reflected pair can be chosen to put LR roots at
\(-w,0,w\): after division by the centered Gaussian the signed
difference is proportional to
\(u_b e^{-b^2/2}\sinh(by)-u_a e^{-a^2/2}\sinh(ay)\);
positive \(u_a,u_b\) match at \(y=w\). It is odd, and the generalized
Descartes bound gives exactly those three simple roots and right-tail
positive sign. The rule is therefore Bayes with equal errors on all four
states, hence minimax. This explicit two-weight construction does not
depend on a numerical optimizer.

The rational replay certifies four-state risk in \([0.441261,0.441262]\).
Removing either outer state leaves a symmetric three-state sandwich
whose risk is in \([0.402353,0.402354]\); removing either inner state
leaves one change and risk in \([0.308537,0.308538]\). Thus **all triples
pass \(0.43\)** and the four-state cell fails it. Two other rational
symmetric panels also separate and check the two likelihood signs on
each side. These are analytic/synthetic probabilities, not new physical
readings.

## Audit boundary and source relevance

The general theorem is a finite-state one-dimensional test. It does
not claim control when the number of runs grows, does not address
infinite state sets without additional limit arguments, and does not
transfer to different variances, arbitrary densities, vector reports,
or a menu of state-dependent observations. It does not prescribe an
efficient solver for all large cells; at fixed \(s\) it gives a finite
one-per-run certificate search rather than arbitrary subsets, and proves
what to preserve if a least favorable prior is available.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true FourRuns.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 10 scaled-integer core statements: ordered four-run
orientation, Gaussian exponent expansion, the half-risk comparisons,
affine-direction algebra, positive support-deletion step and crossing
row preservation, a four-term three-root polynomial, and the pointwise
randomization lower bound. Real exponential variation, DCT, Rolle,
finite-dimensional existence of the dependence and the full Gaussian
risk proof are written above, not formalized. The Python replay uses
rigorous rational CDF/exponential Taylor enclosures as in the three-run
package, plus a separate exact five-to-four coefficient example that
preserves all three roots and the tail orientation. The coefficient
example tests the boundary algebra only; it is not asserted to be an
equal-risk five-state prior.
