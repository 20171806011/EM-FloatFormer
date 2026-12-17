# Composition through deliberate posterior mergers

This result separates **exact belief** from the number of distinct
receipt histories. It is not an independent-phase product model and
does not follow by just appending the whole tape. Use the model in
[PROOF.md](PROOF.md); the finite menu now allows **two windows per read**.
All scores and widths concern the same total capacity objective,
with separately scored late marginals.

## 1. The sharp three-read collision law

Within a block let the three channels share crossover \(p\in(0,1/2)\)
and set \(\lambda=(1-p)/p>1\). Condition on *one* complete pre-block
prefix, whose posterior on the latent is \(P\). At saturation every
one of the eight reply paths \(h\) has probability \(1/8\). Its posterior
is proportional to \(\lambda^{K_h(x)}\), where \(K_h(x)\in\{0,1,2,3\}\)
is the count of agreements with the noiseless predictions on that path.

For fixed \(x\), the flip word and reply word are in one-to-one
correspondence: simulate the commands while applying the specified flips,
and invert by simulating those same commands on the received word.
Thus the numbers of paths with counts 0, 1, 2 and 3 are \(1,3,3,1\) pointwise,
even with nonlinear adaptive multi-coordinate actions. Two paths with
the same posterior cannot share a count 0 or 3 on a set of positive
prior mass. Equal posteriors mean equal counts \(P\)-a.e.
because all path masses are equal.

A merger cannot contain two paths with the same first bit. Last-bit-only
divergence directly contradicts equal counts. If the first difference is
at read two, agreement with that read is complementary between the paths.
Equal counts would force each read-three agreement to invert its own
read-two agreement set. But after receipt two the latter has posterior
probability \(1-p\), so this inverted third read has probability \(p\),
not \(1/2\). Thus a merged class has at most two paths.

For a merged pair the common count-2 set has prior mass
\[
u_\lambda=\frac{\lambda^2+4\lambda-1}{8\lambda}>\tfrac12,
\qquad (1-u_\lambda)\lambda+u_\lambda\lambda^2
        =((1+\lambda)/2)^3,
\]
where the last equality is the normalization of \(P(h)=1/8\).
Two different pairs would have positive-probability overlap of their
count-2 sets, so there would be four count-2 paths at some points,
impossible. Hence there is at most one pair. If \(\lambda>2+\sqrt5\),
then \(u_\lambda>1\), so even a single pair is impossible.

### Two-window construction

For \(1<\lambda\le2+\sqrt5\), put \(a=(\lambda-1)/(4\lambda)\)
and \(q=u_\lambda/2\), so \(0<a\le q\le1/2\). Use the probability
coordinate of one chosen scalar from the inherited atomless posterior;
that CDF coordinate is uniform on \([0,1)\). The sets are half-open:

| Reply prefix | Commanded set in this probability coordinate |
|---|---|
| empty | \([0,1/2)\) |
| 1 | \([q-a,q)\ \cup\ [1/2,1)\) |
| 0 | \([0,1/2)\ \cup\ [1-a,1)\) |
| 11 | \([0,q-a)\ \cup\ [1-q,1)\) |
| 01 | \([0,q)\ \cup\ [1-q,1-a)\) |

For the other penultimate prefixes, use any balanced posterior median.
The step-2 mass is \(1/2\), since \(\lambda a+1/2=(\lambda+1)/4\)
in unnormalized prior units. After the two special second replies
the commanded mass before normalization is
\(\lambda(2q-a)=(1+\lambda)^2/8\), again half of that branch's
normalizer. On paths \(111\) and \(011\) the count is **2** on
\([0,q)\cup[1-q,1)\) and **1** elsewhere on both paths. These are identical
posteriors. The CDF pullback uses at most two intervals in the original
coordinate, with generalized inverse endpoints and null plateaus ignored.
Finite rational old cells and rational channels give rational endpoints.
There are exactly seven distinct posteriors by the converse.
At \(p=1/4\): \(a=1/6,q=5/12\); the exact synthetic posterior after
either path is \(9/8\) on the endcaps, \(3/8\) in the middle. Seven
labels still need three whole bits in one block; the saving compounds.

For one or two revealed bits within an unfinished block no merger is
possible at capacity: different final bits give different counts; with
two reads a first-bit difference would force cancellation via the second
read as above. These prefixes multiply the minimum by two and four.

## 2. A sharp many-block law on one latent

Take a fixed known clock of \(m\) triplets plus \(s=0,1,2\) initial
reads from another triplet. For every triplet \(j\), choose
\(\lambda_j=q_j/2^{e_j}\in(2,4)\) with pairwise distinct odd primes
\(q_j\) and integer \(e_j\). The crossovers stay in the same strict
noise band. The minimum crossing label counts at saturation are

\[
\boxed{L_{3m+s}=2^b\,7^m\,2^s.}
\]

In a suitable ideal menu the same proof replaces 7 by 8 in any block
with \(\lambda>2+\sqrt5\); this needs its corresponding lower crossover.
The rational library and positive-margin regime below use \((2,4)\).

**Lower for all causal controllers.** Histories of different old labels
have disjoint support. For the same old label, equal terminal posteriors
and capacity-level uniform replies mean path likelihoods are equal
pointwise on its support (or a.e.). They have identical denominators
and numerator
\[
2^{\sum_j e_j(r_j-K_j(x))}\prod_j q_j^{K_j(x)}
\]
where \(r_j\) is the number of completed read slots in triplet \(j\).
The valuation at \(q_j\) recovers \(K_j(x)\) independently of all other
triplets. Equal posteriors therefore have equal earlier-block count
functions and equal pre-block posteriors. **Different parent beliefs
cannot collide across a block.** For each distinct parent choose one
actual prefix representative. It has at least seven distinct children
(2 or 4 for a partial block) and different parents' children are
disjoint. This induction holds even when contenders change coordinates
within a triplet or retain aliases of one posterior.

**One controller attains all the prefix bounds.** Start with any
integer allocation of \(b\) old prefix bits. In each triplet choose one
coordinate, run the two-window construction in its **current inherited**
CDF, and store the parent label plus the one or two interim bits. At the
third bit deliberately join the two identical children. The joined label
gives exactly the same state for further probing and does not need the
older path. No resetting or replenishing the latent: all likelihood
evidence from earlier triplets stays in the inherited posterior. Product
posteriors persist, preserving the allocated late marginal gains.
Time-sharing whole triplet target lists gives the same convexified
fresh gain simplex (e.g. use all reads on one coordinate per seed).
Thus the simultaneous gain region survives with the smaller optimal
widths at total saturation in this class. A seedless controller can
saturate the sum using fixed coordinate choices; the full seedless
gain region at reduced triplet widths is not claimed. The asymptotic
label saving relative to a per-read nonresonant full-rate clock is
\(\log_2(8/7)\) bits per completed block before rounding; it compares
different specified noise signatures, not an arbitrary unchanged
machine made smaller by ignoring receipts.

**One finite menu.** The special block procedure only uses parent CDF
targets from a known finite list \(0,\tfrac12,1,q-a,q,1-q,1-a\), plus
ordinary balanced prefixes from other paths. Rational \(\lambda\)
gives rational quantile commands. The shared grid in [PROOF.md](PROOF.md)
includes them by using the appropriate common denominator in each
quantile-grid refinement. Alternatively precompute the candidate
CDFS from all applicable dyadic prefix cells and grammar paths
with their competing coordinate choices. Both menus are fixed
before seeing any receipt, and neither changes at a merger.

## 3. Finite positive-slack certificate for the triplet band (written)

Use \(2<\lambda_j<4\), a fixed common grid of denominator \(D\) divisible
by the old grid and all allowed endpoints, \(N=2^{b+t}\) full
potential transcripts at prefix \(t\), and \(B=\prod_{i\le t}B_i\)
the likelihood numerator bound (counting repeated primes).
Set \(\mu=1/B,\ \nu=D^{-d}5^{-t},\ \alpha=\min(1/256,\mu/16)\) and
\[
\epsilon=\min(\alpha^2/(4N^2),\ 1/(72N),\ \nu^2\mu^2/(64N)).
\]
If \(|M_t|<2^b7^m2^s\) with \(t=3m+s\), terminal summed score deficit
relative to \(b+C\) is at least \(\epsilon\). This does not assert the
whole frontier at a larger tolerance. Constants are conservative.

For a putatively smaller deficit, Eq. (2) of [PROOF.md](PROOF.md) gives
(1) every full-prefix mass within relative \(\alpha\) of uniform (the
Hellinger bound); (2) every path using every slot, as otherwise a skip
contributes \(>1/(72N)\). Near-uniformity also holds at earlier levels
by summing leaves. Ratios of two factors in \([1-\alpha,1+\alpha]\)
give all conditional reply probabilities within \(2\alpha\) of half.

Use **integer count signatures**, ignoring posterior normalization: an
old name and its per-block count functions on the old support.
There are still at least \(2^b7^m2^s\) different signatures:

* Any tested mass differs from \(1/2\) by at most \(6\alpha\), since
  \(v=p+(1-2p)m\) is the actual reply probability and \(1-2p>1/3\).
  After receiving its reply, the previous agreement-set mass differs
  from \(1-p\) by at most \(12\alpha\), using
  \((1-p)|m-v|/v\) for the difference, \(|m-v|=2p|m-1/2|\),
  and \(v>1/2-2\alpha\). A cancelling read would have mass at most
  \(p+12\alpha<1/2-6\alpha\), contradicting its near-balanced requirement.
  Hence all potential exact count mergers are still pairs with differing
  first bits, and cannot occur within a partial block.
* A pair's common counts still exclude 0 and 3 by the causal flip
  bijection. The conditional three-bit extension masses differ from
  \(1/8\) by relative at most \(3\alpha\). The count-2 probability then
  differs from \(u_\lambda\) by at most
  \(3\alpha(1+\lambda)^3/[8(\lambda^2-\lambda)]\le375\alpha/16\).
  Since \(u_\lambda\ge11/16\) for \(2\le\lambda\le4\), both potential
  pairs still have count-2 mass \(>1/2\). Four count-2 paths
  on the positive overlap is impossible. Cross-parent signature
  collisions are still excluded by unique prime factors, so induction
  yields the stated count at partial and full blocks.

A short label merges two distinct signatures. Different old cells
already have disjoint supports. Within the same old cell the
unnormalized ratio differs from 1 by at least \(\mu\) **on some atom**
of volume \(D^{-d}\); all predicates along both paths are constant on
each common grid atom. That atom has posterior mass \(\ge\nu\) from the
old density \(\ge1\) in its support, all likelihoods \(>5^{-t}\) and
path normalizer \(\le1\). Normalizing changes the ratio by a factor
in \([1-2\alpha,1+3\alpha]\), preserving separation \(\ge\mu/2\)
there. Thus their \(\ell_1\) distance is at least \(\mu\nu/2\). Individual
leaf masses \(>1/(2N)\) and Hellinger/triangle/Cauchy give compression
deficit \(\ge\mu^2\nu^2/(64N)\), a contradiction. Each conditioned
tape has the same lower; averaging cannot help. The margin depends
on actual grid precision, unlike the separated-per-read case, and
is not uniform in horizon.

## 4. A remaining constant-crossover regime

When all triplets share the same \(p\), count contributions can cancel
*across* triplets, so the exact \(7^m\) law must not be transferred to that
clock. A lower surviving this for one continuous coordinate, no old label
and \(T\) constant-\(p\) reads at exact saturation is
\[
\log_2 L \ \ge\ TC+H(\mathrm{Bin}(T,1-p)).
\]
At each fixed latent, at most \(\binom{T}{K}\) paths in a merged class
can have the common count \(K\) by the pointwise flip/reply bijection.
Sufficiency gives \(H(F_T\mid L)=H(F_T\mid X,L)\); bound the latter by
\(\mathbb E\log_2\binom{T}{K}\), \(K\sim\mathrm{Bin}(T,1-p)\), under the
actual independent flips. Since \(H(F_T)=T\), this proves the bound.
The extra term is logarithmic in horizon at fixed crossover. Matching
general constant-\(p\) capacities and widths beyond three reads remains open
here. At a measured interface, a promising test is to join equivalent
posterior paths and challenge their *later* actions, not compare only
per-step scalar capacity.

