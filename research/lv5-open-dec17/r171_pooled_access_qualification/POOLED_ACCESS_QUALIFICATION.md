# Positive pooled error can collapse a hard availability gap (R171)

The R170 availability twins have identical single-coordinate marginals. At zero error they require different hard storage because every possible eligible set must serve every task. With fixed positive pooled loss that storage disparity falls from logarithmic to a constant. A separate validation theorem prices the joint observations needed to tell the laws apart before relying on the smaller archive.

## Setting

There are n=2m missing independent fair raw bits (m≥2), a B-bit escrow, and a uniformly random late parity a∈F₂^n. An eligible set E of m physical coordinates is named late. It is independent of raw and parity. The decoder can inspect the charged escrow and buy at most one raw-coordinate read from E on the very same W. Zero-error or pooled ε is over exactly the stated raw/task/E sources and allowed independent coins. Installed exposure descriptions and scratch aren't counted in B but hold no raw payload. The two joint eligibility laws are H₀, uniform over the two known complementary halves; H₁, uniform over all m-subsets. Both give each coordinate probability 1/2 and always expose m coordinates.

R170's exact hard result was B₀=n−floor log₂(m+1) vs B₁=n−1: for full support zero error under either distribution is the same as support worst case. This is not necessarily the right target when downstream loss can pool across profiles.

## Nonlinear upper/lower at positive risk

Fix an escrow fiber S after independent coins are fixed. Write \(\widehat p_S(a)=\mathbb E_{W\in S}(-1)^{a\cdot W}\). A fixed a and E allow predicting with no payload or one coordinate. The best mean correlation conditional on S is exactly the maximum of \(|\widehat p_S(a)|\) and \(|\widehat p_S(a+e_i)|\) for i∈E: conditional one-bit postprocessing can only be constant, identity or complement. By finite Parseval, \(\sum_a|\widehat p_S(a)|^2=2^n/|S|\). Bound squared max by a sum over m+1 options, then average uniformly over a and Cauchy:
\[
 \overline{\mathrm{corr}}(S,E)\le \sqrt{(m+1)/|S|}.
\]
Weight S by |S|/2^n, use Σ_S sqrt(|S|)≤sqrt(2^B·2^n), and average E and coins. All arbitrary nonlinear escrow schemes attaining \(\rho=1-2\varepsilon>0\) must obey
\[
 B\ge n-\log_2(m+1)+2\log_2\rho.
\]
Independence of E and a from escrow payload is indispensable here; an eligibility report that itself carries raw information invalidates the model.

For H₁ allocate each required nonzero k-bit kernel column label at least c times, c=max(1,ceil(log₂(1/(2ε)))) for ε>0. Choose k=floor log₂(1+floor(n/c)) when c≤n; k=0 (all raw escrow) is valid at any ε. Given a fixed label present on c coordinates, uniform E misses them with probability C(n−c,m)/C(n,m) ≤(1/2)^c, with zero when c>m. The code answers exactly if the requested label is 0 or appears in E; otherwise the parity has zero conditional bias, and a fair guess (or a fixed answer, for uniform raw) incurs probability 1/2. This yields error ≤ε at B=n−k. Thus for fixed positive ε<1/2 both laws have optimum width n−log₂(m)+O_ε(1), even allowing arbitrary nonlinear encoders. As ε decreases, the constructive overhead relative to complementary-halves hard width is O(log(1+log(1/ε))) bits, clipped at the full raw width. This is not an asserted matching dependence on vanishing ε for arbitrary nonlinear archives, nor a per-availability or per-task guarantee.

**Exact finite linear comparator.** For rank-k escrow kernel use c_l copies of each nonzero k-bit label l. The restriction of uniform a to K is uniform over its 2^k labels. On each affine fiber a requested missing nonzero label is independent of each available coordinate, so error exactly 1/2 is optimal in that case. Consequently for H₁ the optimal linear escrow with B=n−k achieves
\[
 \varepsilon_{\rm lin}(k)= \frac{\sum_{l\ne0}\binom{n-c_l}{m}}{2\,2^k\binom{n}{m}}.
\]
The minimum occurs with all n columns assigned to nonzero labels (for k≥1) and with multiplicities differing by at most one. The hypergeometric avoid count is decreasing and discretely convex in c_l since adjacent drops are binom(n−c_l−1,m−1); transferring a copy from a high multiplicity to a low one cannot hurt. Rank k is achievable: if all labels occur it is automatic, otherwise choose the subset of distinct available labels to contain a basis (k≤n). For k=0 risk is zero. At n=8 and k=2, multiplicities (3,3,2) give 5/112 pooled error for B=6 under H₁, versus zero at width 6 under H₀. At width 6 under H₁ zero error is impossible regardless of representation, by R170. This exact-risk formula is only for linear escrow, whereas the finite Parseval lower is general.

## Joint validation has a different resource threshold

Suppose prior to reliance the same unknown stable availability law holds on independent *qualification roots* and production. The split is known; the particular E in each root is not. A trusted flag says whether a chosen named coordinate belongs to that same E. Addresses and outcomes cost each time, repeated address included; the clock and known partition don't reveal any flags. We test H₀ against H₁, allowing classical randomization, with type-I false rejection probability ≤α.

- With **one flag per fresh root**, even adaptively choosing its address from prior roots, the bit is exactly fair conditional on past and chosen address under both laws. No test beats the trivial trade: H₁ miss ≥1−α. Collecting two flags from different roots does not fix this.
- With **at most two flags per fresh independent root**, the optimal H₁ miss after J roots is exactly
\[
 (1-\alpha)\left(\frac{m-1}{2m-1}\right)^J.
\]
The first flag is fair. On any H₀-consistent branch with first flag known, a second distinct coordinate in the same half is predicted equal, and H₁ gives that event probability γ=(m−1)/(2m−1); a coordinate in the opposite half is predicted opposite and H₁ gives m/(2m−1)≥γ. Repeating or stopping leaves value 1. These hold even when choosing the second address after seeing first. For any complete transcript that is possible under H₀, its H₁/H₀ likelihood ratio is therefore ≥γ^J after conditioning on independent control tapes. Averaging over accepted transcripts yields the lower for randomized tests too. Testing two distinct fixed positions of one half on every matched root, rejecting on any disagreement and randomly rejecting an α fraction of all consistent transcripts, attains equality. This is not a gain from adaptive addresses; it is from an actually paired same-root observation.
- If acquisition reports the **entire** E (n flags or a separately charged lossless subset handle), the H₁ probability of landing in an H₀ set is 2/binom(2m,m), and the same consistent-transcript argument gives exact miss (1−α)[2/binom(2m,m)]^J. This is a different observation budget, not a free membership-oracle extension.

The learned choice controls which guarantee may be certified. A controller demanding zero wrong retrieval must choose conservative H₁ retention if no exposure evidence separates the candidates; a pooled positive-risk controller can often use width close to or equal to H₀ on either without first resolving the law. One actual validation report needs genuinely paired and independently reset roots before deploying that relative risk. A law change after qualification, unrecognized partition, reused latent emulator, or a source ID tied to the wrong record is not covered by the miss probabilities. No external logs, I/Q, model inference or instruments were used.

## Replay
Run python3 audit.py | cmp - audit.json. It checks all fixed multiplicity profiles in the tiny cases, evaluates late escrow/one-read strategies over every small named direction and word, and independently counts same-root flag probabilities for both laws.
