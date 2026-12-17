# Balanced-width attribution and its exact quadratic blind space

## 1. Declared experiment and distinction between claims

Start from one parent with n nonoverlapping independently controllable old waveform apertures. An edit flag x_i=0/1 selects the original/alternate at aperture i. The transmitter/replay has a verified family of legal physical replacements; for every selected subset, alternate coordinates differ only as declared and no collateral context/gate/status/reference fields change. Work in one frozen typed question, decoder version and seed convention. Reset/clone the latent state for each full edited version, and re-encode by the same frozen encoder. All supplied scores are exact absolute Boolean answers from legal packets. Missing or malformed answers are not zero bits. No rescaling or timing offsets are inferred from equal total edit energy.

A local directional flip under a genuinely isolated edit already certifies local behavioural dependence on the manipulated physical contrast. It does not establish exclusive use, the causal path inside the model, or sensitivity in other contexts. When the named coherent coordinate and a proxy both change the test is weaker still, as the earlier Q11 analysis shows. **This package isolates a different residual problem even under perfect physical isolation:** unseen interactions can make an apparently correct local use conditional on other apertures, despite an exhaustive uniform-width audit. When an implementation agrees on every allowed full packet, no input-output audit identifies internal attention or access order.

The structural hypothesis tested here is a Boolean quadratic table over the edit flags, over the field of two elements:

    f(x) = c + Σ_i a_i x_i + Σ_{i<j} b_ij x_i x_j       (mod 2).

This is a **promise about the typed answer function**, not an inference from RF electronics being linear, a real-valued low-degree score, a Fourier expansion empirically dominated by lower orders, or looking at the same limited archive. Thresholding simple real scores can produce Boolean terms of higher order. All results are conditional on this exact class (at a fixed random seed if applicable). Only an independently justified architectural or source-contract restriction, or extra lawful control coverage, justifies applying it.

A separate calibrated baseline plus all n ordinary one-window edits identify c and every a_i. These old evaluations have a cost of n+1 typed outputs if not already qualified; they are not free predictions. After subtracting the identified affine response, a joint subset S gives one residual bit

    q_B(S) = Σ_{unordered i,j in S, i≠j} b_ij   (mod 2).

The original balanced family tests all size-k subsets as separately legal edits, 2≤k≤n−2. Their common width controls sample-distance scale and edit count; equal width alone does not prove unchanged physical context. We want to identify every b or, in particular, safely rule out all nonzero quadratic interaction tables after a zero residual transcript. Additional calibrated scores may come from other widths when lawful. If hardware forbids all such extra widths, only the quotient already learned is identified.

## 2. Exact invisible space and what replaces the factorial

Write Cut(g)_ij = g_i+g_j mod 2 for i≠j, and One_ij=1 for all off-diagonal edges. The unknown b tables consistent with any attainable full width-k response form a coset of the following kernel:

| k mod 4 | Invisible off-diagonal tables | Dimension d | Minimum extra absolute answers | A matching extra design |
|---:|---|---:|---:|---|
| 0 | 0 or One | 1 | 1 | Any single two-window pair |
| 1 | Cut(g)+t One, free bit t | n | n | All n−1 pairs incident to a fixed anchor, plus any one pair not incident to it |
| 2 | Only zero | 0 | 0 | None |
| 3 | Cut(g) | n−1 | n−1 | All n−1 pairs incident to a fixed anchor |

The width-k family itself has rank C(n,2)−d. If full enumeration is too expensive and the declared class is trusted, a maximal independent subset of these rows can be selected before running the host, by exact binary elimination on the known edit menu. This costs C(n,2)−d scores and has exactly the same kernel as scoring the entire family. Counting only unscored absolute host outputs, then buying the listed complements reaches the full C(n,2) independent quadratic scores on top of the baseline/single anchors. The table does **not** apply when only selected width-k cells are certified reachable, or to k>n−2. In those settings compute the actual authorized menu rank; a missing cell is not an observed zero. For example n=6,k=3 has 20 triplets but rank 10 of 15. Five star pairs are exactly enough after those triples, not one arbitrary four-cell summary.

### Proof of the kernel

Take any table B with zero residual on all size-k edits. For two different vertices u,v, compare the edited sets R∪{u} and R∪{v}, with |R|=k−1, excluding both u and v. Their common internal edges cancel. Thus the sum of d(x)=b_ux+b_vx is zero on every such R. For two other different vertices x,y, compare R=T∪{x} and R'=T∪{y} with |T|=k−2 excluding all four vertices. The positional hypothesis k≤n−2 ensures enough legal background vertices; this gives d(x)=d(y), a four-vertex rectangle identity.

Consequently the triangle parity b_ax+b_ay+b_xy (at any fixed anchor a) is independent of the off-anchor edge {x,y}. To see this, two anchor triangles sharing x differ by exactly that four-vertex identity; any two off-anchor edges can be linked through a pair sharing a vertex with each. Denote the common triangle parity by t, choose g_a=t, and g_i=b_ai for i≠a. Then b_ij=g_i+g_j+t at all off-diagonal pairs. This representation always exists under zero width-k response. Its only label ambiguity is adding 1 to every g_i, which does not change any edge; choose g_a=0 by that gauge shift. The constant t is unique because a triangle reads it back.

For such an affine cut,

    q_B(S) = (k−1) Σ_{i∈S} g_i + C(k,2) t   (mod 2),  |S|=k.

Each label enters once per other chosen vertex, and each pair contributes the constant. If k is odd, the label term vanishes. If k is even, compare two size-k subsets differing in one vertex to see that all labels g_i must be equal, and the cut is zero. Finally C(k,2) is odd exactly when k≡2 or 3 mod 4. All cases in the table are also sufficient by the same formula. In the k≡3 case, if independent information really limits the number of nonzero pair terms to less than n−1, a zero complete-width transcript is sufficient: a nonzero cut between groups of sizes j,n−j contains j(n−j)≥n−1 edges. Sparsity cannot simply be inferred from that zero transcript.

### Why the added costs are exact

Within the initial coset, each extra exact score is one binary linear functional of d unknown parameters. For any deterministic adaptive policy, take the path whose replies agree with a fixed proposed table. With fewer than d additional scores there is a nonzero direction that annihilates every new test on that path; adding it yields the same transcript and the same subsequent choices. This includes the path of the all-zero interaction table, so it prevents even a uniform **zero-error** certificate of absence, not just full coefficient recovery. The same lower bound applies to zero-error randomized policies with independent coins on this finite family, because one may restrict to seeds successful on every world. This is a worst-case count of reported exact bits/cells, not a bound on experimental signal strength, acquisition time, noisy power, or minimum expected cost under a prior.

The added controls attain d. On two-element edits the measured residual is just b_ij. The star at a makes each cut boundary g_i+g_a directly visible. In the affine-cut case it instead reveals g_i+g_a+t, so a star can all be zero with b_ij=t on all non-anchor pairs; exactly one off-star pair then gives t. If the only obstruction is the constant table, any one pair sees it. These statements apply to the difference between any two compatible tables, not just to a particular all-zero experiment.

## 3. Exact coherent waveform and a gated reader that passes the big audit

Each controlled aperture is four complex samples g·(−1)^(x_i)(1,1,−1,−1), with a unit phase g independently locked by an unchanged authentic reference. The calibrated coherent projection onto the stored pilot resolves x_i. Each aperture has energy 4 and zero DC, and replacing it changes its squared sample distance from the original by 16. All other apertures, duration, sampling lattice and reference stay fixed. Changing k such apertures has squared distance 16k. This is a synthetic matched family, not a guarantee of no analog gain change in a different receiver.

The declared physical question asks for the sign bit x_a in the cited aperture a. Compare the correct always-sensitive reader f=x_a with the context-gated reader

    f_gate = x_a + Σ_{j≠a} x_a x_j
           = x_a · (1+Σ_{j≠a} x_j)       (mod 2).

Both produce the very same typed output on the original record, all singleton controls (including those unrelated to the citation), and every triple, for every allowed referenced phase. A triple including the citation changes two other flags, so the interaction parity cancels. The stellar cut between a and all other vertices is in the invisible kernel. But changing a and one other aperture together gives f=1 while f_gate=0. In that background, the gate is entirely unresponsive to changing the cited physical bit, even though the original isolated flip established genuine local response. This provides an exact test of a context-dependence failure, not proof that the gate never looks at the cited window.

**How to build a qualified RF follow-up.** Pre-register which widths are lawful and which extra physical conditions are held, record full coordinates and actual statuses on every clone, and publish the independent score-side oracle for the intended projection in each cell. For a requested pairing with a different effective edit width, collect a balanced sham at that width. If the instrument absolutely requires the same *total* number/norm of waveform edits, a two-window score in a nominal triple protocol can instead use a physically isolated padding alteration of equal per-aperture norm, only if independently proven not to reach either the encoder/reader or its gain, gate, reference or status. A visible new “irrelevant” waveform, edit counter or appended packet field is not automatically inert. With no lawful way to add a clean pair, the stated blind subspace is a limit, not something repeated triplets or same-size distant shams can remove.

## 4. What not to infer

- No results generalize to stochastic tokens from independently different seeds from one draw per cell; preserve a declared common state/seed and characterize missing or invalid replies separately.
- If the degree promise cannot be warranted, even after these supplements an untested valid input can carry a higher-order defect. In the six-window triplet example, adding the four-bit monomial present only when four specified flags are all on is invisible on all earlier singleton, pair and triple edits. It is a constructive warning that the balanced audit cannot itself validate the response class used for its extrapolation.
- The experiment isolates typed response sensitivity on declared alternatives. It does not say that particular internal coordinates were attended first, that naturally correlated windows are independent, or that the known protocol admits arbitrary edits on actual historical hardware. Computational effort to form the physical contrast, reproduce the frozen encoding, and validate truth must be accounted for separately.
