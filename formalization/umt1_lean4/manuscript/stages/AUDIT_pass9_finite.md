# Pass 9 · Exact center moments and harmonic endpoint arithmetic

**Verdict: pass in the stated experiments.** I found no blocking flaw in [RA9 and RA9a](M2d_fibers.md) or [IV1](M5_intervals.md). The first pair concerns an inner joint law with specified centers, **not** a coding theorem assigning that law to each fiber of a finite archive. The second gives finite circle powers and frame loss, not an identification of any limiting threshold. I independently checked the estimated integrals by equispaced polynomial interpolation with a complex-disk bound, without Taylor-series division or calls to the original verifier. I used RA2 as the already reviewed local lower bound; this report does not reprove its entire marker argument.

Snapshot identifiers (SHA-256 leading 16 hex digits): M2d_fibers 874C73E9248BB088, M5_intervals EF5F3223CEA68C71, check_review_finite CEFCEE72A2F98C03, check_review_circle E6C6464E7795DAA8. The additional [check_referee_endpoints.py](../repro/check_referee_endpoints.py) is a self-contained standard-library check.

## 1. Provenance and scope of the exact-moment bracket

AR1K defines the four divergences against iid marginal bits and independent flips of deterministic centers. Its *adaptive conclusion* needs a sufficiently small gap-dependent neighborhood. RA9a uses only the **definition** of the inner model, RA2 on the specified rectangle, and RA9. It does not invoke that adaptive conclusion on a larger rectangle. The length range for RA2 below $\ln n=40$ needs no numerical marker bound: $\mathscr L\ge0\ge\ln n-40$. The positive $\ln n$ coefficient is for the *sum* of the four costs, not for $\mathscr L/2$. RA3's entropy expansion is an equality by the two chain rules plus the log probabilities of the reference products. At exact moments the last two affine corrections vanish. At the stated upper moment limits they are nonpositive. If interpreting the entropy extrema as maxima, mixtures over the free background cause no compactness problem: center maps on finite cubes form a finite set, and the vector of moments and conditional entropy is averaged in the finite-dimensional convex hull of compact one-background images (M2).

**Construction stress tests.**

1. On the entire rectangle, $4<(1-p)/p<5$ and $15<(1-q)/q<16$, so $1/2<\alpha/\beta<2/3$. Indeed $4^2=16$ and $5^3<15^2$. Thus $R>.1$ by integrating $h'$ over $[q,p]$, and the floor defining $N$ loses at most a factor two: $2^{-18}\sqrt n e^{nR}$ is already above two at the bottom length. The independent-center experiment is a product of Bernoulli bits with probability $\theta$ of one, not a word of fixed weight. The estimates give $.12<\theta<.13$, typicality probability $>1/2$, and the group-size bounds throughout. No divisibility of $n\theta,np,nq$ is required.
2. From $|j-np|\le\sqrt n/16$, $|l-nq|\le2+(2/3)|j-np|$ and typicality, the deviations of both flip counts from their means are bounded by
   $$
   \left[\tfrac12\{(5/3)/16+(1-2\cdot .06237)/2\}+1/256\right]\sqrt n<.28\sqrt n .
   $$
   In particular the manuscript's $.32$ bound is safe even at $n=65536$. The smaller mean is at least $.1nq>.32\sqrt n$, and both complements are larger. Integer feasibility follows from the prescribed parity. Each closed band contains at least $\lfloor\sqrt n/32\rfloor\ge\sqrt n/64$ integers. In the mode argument Chebyshev places at least $3/4$ on at most $2\sqrt m+1\le3\sqrt m$ count points at parameter $d/m$; the mode is $d$ by binomial ratios. Changing parameter costs exactly the stated factor. The exponent with $.32$ is strictly below 20; the smaller deviation above even keeps it below 16. This proves the four individual strip bounds without a Gaussian approximation.
3. In the rival test the posterior is for an **independent new iid center conditioned on the fixed word in an auxiliary experiment**, not the selected typical row or a rival conditioned to pass the test. Bayes gives the unconditional-to-posterior likelihood factor
   $$
   \frac{p^j(1-p)^{n-j}}{q^d(1-q)^{n-d}}
    =\exp[-nR+\beta(d-nq)-\alpha(j-np)] .
   $$
   The posterior distance among the $j$ ones alone is binomial of parameter $(1-\theta)q/p\in(.25,.4)$. Its largest atom is at most $2/\sqrt{2j(3/16)}<11/\sqrt n$ by AR9b's Fourier bound. Convolution with the other independent group cannot increase this. Summing the likelihood ratios backwards from $l^+$ costs at most $e^{2\beta}/(1-e^{-\beta})$. The factor $11\cdot16^2\cdot2<2^{13}$ suffices including ties. There is slack in using $N$ instead of $N-1$ rivals. Markov on the **weighted lost mass** and a union bound over four strips exclude at most probability $1/4$ conditionally on each typical row. Consequently the mean number of good rows exceeds $3N/8$; no independence between rows after pruning is necessary. A duplicate center cannot have retained positive mass, so all selected row indices can really be recovered.
4. Even if some $j$ levels have disappeared after unique decoding, each surviving strip has all its $j$ strictly on the intended side of $np$. Mixing the lower strips to mean $np$ therefore gives mean distance $\le nq$; the analogous upper mixture gives $>nq$. A zero final weight on the upper strips when there is equality is legal. The words are **conditionally independent** after this mixing and share one row. Concavity of entropy on each row, not a claim of independence after forgetting the row, gives the stated lower bound. In particular the two terms $\beta E(l-nq)$ cancel *after* averaging, and the lower retained mass is $e^{-20}/(2048\sqrt n)$. The row is counted once, so the loss is $\frac12\ln n+40+43\ln2<\frac12\ln n+70$. This uses only $\ln2<.694$, directly from the first six exponential terms.
5. For RA9a the uniform question and unrestricted full-opposite-word access permit simultaneous bitwise Bayes centers. Replacing the specified centers decreases cross-entropy at $q<1/2$ and neither changes the marginal KLs nor the conditional entropies. At an error $e$ the change in cross-entropy *from $t$ to $q$* has coefficients $e,1-e$ on $\ln(t/q),\ln((1-t)/(1-q))$. In the proposed decomposition these are $t+(e-t)$ and $1-t-(e-t)$, respectively. The correction is nonnegative because $t=q$ or $e\le t<q$ and $h'$ decreases. In the upper construction use the given nearest centers instead: they meet $e=t$ exactly before any Bayes replacement. These are different uses of centers; there is no assumption of exact Bayes error $t$ for the constructed law. The separate $d=0$ use of identical iid bias-$a$ words makes the two marginal costs vanish and each conditional cost $n D(0\Vert b)$, outside the RA9a rectangle as appropriate.

The new finite script checks every corner at lengths 65536, 65537 and 66049 (including changes in band membership), both parities, all eligible center weights, strip feasibility and exact two-moment mixing for each opposite-band pair of levels. The parity floors use a rational enclosure of the slope ratio: divide the odds by 4 and 16, respectively, and expand the reduced logs and $\ln2$ by the odd series through degree 39, with the tail from degree 41 bounded geometrically. The resulting 98,432 group-count checks and 1,536 mixture checks do not enumerate the huge random codebook and do not replace the preceding existence proof.

## 2. Audit of IV1 and its original arithmetic

The complex Gaussian has density $\pi^{-1}e^{-|w|^2}$, so changing radial variable to $x=|U|^2$ leaves no factor $2$ in $e^{-s-x}b_0(sx)$. With $x$ fixed the $k$-mode posterior numerator is $(sx)^{k/2}b_k(sx)$ by angular coefficient matching. The *power* is squared before averaging; exactly one factor of $b_0$ cancels. Integrating for the continuous circle gives the radial expectation used for EQ9's harmonic test. This is not the discrete-group posterior mean.

I checked the existing [Taylor proof script](../repro/check_review_circle.py) as follows. The panels are contiguous, and $4h\min(s,\sqrt{s/c})\le1/2$ follows from $b=1$ or $n\ge8b^2$. Logarithmic growth of $B$ on the positive real interval is enough: nonnegative coefficients transfer its bound to the absolute Taylor series at $c$. The reciprocal converges in the absolutely summable coefficient norm. The bound $B(c+4h)/B(c)<5/3$ follows from $e^{1/2}<5/3$, and the other factor is bounded by the zeroth angular integral at the displaced point. The division recurrence uses the upper product of an earlier coefficient and a positive denominator coefficient for subtraction from a lower numerator bound, and vice versa; the endpoint of the positive constant divisor changes with the numerator's sign. The Bessel descent has no negative term. Differentiating $F=x^k e^{-bt/q}$ gives $(n+bt)F'=b[k-(n+bt)/q]F$, yielding exactly the quoted integer recurrence. The multiple in the integration step is divisible by each $q^{k+i}i!$ times any $j+1\le D+1$. Finally $(12-\sqrt{32})^2>40$ and $(12-1)^2=121$; the tail of the squared harmonic is bounded by the Gaussian radial tail, not by extrapolation of a truncated series.

## 3. Independent IV1 enclosure by interpolation

I used the following different estimate to test for correlated interval or power errors. Write $z$ for a complex value of the integration variable, $w=\sqrt{s z}$, and $A_k(w)$ for the normalized angular integral of $\exp(2w\cos v)e^{-ikv}$. Expanding gives $A_k(w)=w^k b_k(w^2)$ for any chosen root. The analytic extension of the integrand is $e^{-s-z}A_k(w)^2/A_0(w)$, using the ordinary square, **not** an absolute square for complex arguments. The expression is single valued by its series.

Use consecutive panels $[j^2,(j+1)^2]/(16s)$ up to $J=\lceil 13\sqrt{16s}\rceil$, with midpoint $C$ and half-width $h$. For $|z-C|\le4h$ use
$$
 |z-C|^2=(|z|-C)^2+4C(\operatorname{Im}\sqrt z)^2,
 \qquad 4(\operatorname{Im}w)^2\le s(4h)^2/C\le1.
$$
The last inequality reduces to $(2j+1)^2\le2[j^2+(j+1)^2]$. Therefore
$$
 \operatorname{Re} A_0(w)\ge \tfrac12 A_0(\operatorname{Re}w),\qquad
 |A_k(w)|\le A_0(\operatorname{Re}w).
$$
Indeed the cosine of the imaginary phase is at least $1-1/2$, and the other bound follows by absolute values. In particular there are no denominator zeros. Completing a square in $|\operatorname{Re}\sqrt z|$ now gives an analytic bound
$$
 |f_{k,s}(z)|\le 2\exp[-s-\operatorname{Re}z+2|\operatorname{Re}w|]
 \le 2\exp((\operatorname{Im}\sqrt z)^2)\le2e^{1/4}<3 .
$$

In rescaled panel coordinate $u\in[-1,1]$ this bound holds on the closed disk of radius 4. At each real node (indeed at any real $u$ of the panel), the $(L+1)$-st derivative divided by $(L+1)!$ is bounded by $3/3^{L+1}$. To see this without any quadrature assumption, average $F(u+r e^{iv})e^{-i(L+1)v}/r^{L+1}$ over $v$ for the rescaled analytic function $F$. The derivative in $r$ vanishes by integration by parts in $v$; the limit at zero gives the Taylor coefficient by the convergent local series. Take $r=3$.

Interpolate at $L+1$ equally spaced nodes on the panel. At a nonnode the interpolation error divided by the monic nodal product is the normalized derivative just bounded at some point of the interval: subtract that multiple of the product from the residual and apply Rolle's theorem $L+1$ times. Between nodes $i,i+1$ the absolute product is bounded by $(2/L)^{L+1}(i+1)!(L-i)!\le(2/L)^{L+1}L!$. Thus the **integrated** error over the entire range is at most
$$
 \frac{J^2}{16s}\,3 L!\left(\frac{2}{3L}\right)^{L+1}.
$$
For the tail the same radial argument as IV1 now uses $(13-\sqrt{s})^2\ge144,53$ respectively at $s=1,32$. The two interpolation degrees are $74,38$. The script constructs the signed weights by exact polynomial division on $[0,L]$ and verifies each power moment, then multiplies interval endpoints in the order dictated by each weight's sign. It evaluates the positive series for $b_k$ directly at every node with a common integer denominator through degrees $115,268$ for the two energies; the omitted tail is at most the last retained term. The exponential uses alternating degrees 79 and 80 at argument divided by 256, followed by eight outward squarings. The grid is $2^{-440}$.

Independent checks confirm all three table floors and all three minimum integers in IV1, with the floor test also succeeding at $10^{42}$ rather than just $10^{38}$. The circle result at $s=32$ is strictly inside $(.01575220396331020029,.01575220396331020030)$. These are finite enclosures. No conclusion about interleaving prices, arbitrary sampling geometries or a missing asymptotic tail follows from them.

## 4. Replay

From the release root, all of the following returned success with active assertions:

    python -B -s -S -X utf8 repro/check_review_finite.py
    python -B -s -S -X utf8 repro/check_review_circle.py
    python -B -s -S -X utf8 repro/check_referee_endpoints.py
    python -B -s -S -X utf8 repro/check_numeric.py --one check_referee_endpoints.py

The first two are the existing independent checks. The third reproduced the strip counts and all harmonic and loss enclosures; the fourth observed 791,243 division/power operations in the new check without a floating or complex result.
