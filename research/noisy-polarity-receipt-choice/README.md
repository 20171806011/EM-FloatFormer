# When does a feedback receipt help recover two old relative polarities?

**Exact finite comparison.** In a three-vertex calibration tree, the first strict advantage of choosing the next receipt after seeing the previous reports occurs at five reads. It disappears again at six. Put a third, equally priced edge between the two leaves and the five-read advantage disappears: a *fixed* triangle experiment now matches the best feedback experiment. These claims hold throughout the informative, nonperfect noise range, not merely at one simulated probability.

## Contract and quantities

Let 0 be the reference and 1 and 2 the two leaves. Their two old relative polarities A and B are independent uniform bits; their values stay fixed during the entire acquisition. Equivalently, start with three independent fair vertex polarities and quotient the unobserved common sign. A tree receipt requests A or B. The triangle adds the physical edge C = A XOR B. Each receipt, including repeats of the same edge, returns its requested old parity flipped by independent, fresh BSC noise of **known, common** crossover probability p, with 0 < p < 1/2. Write q=1−p. This is not fresh sampling of an independent latent state. There are no prior noiseless values. Every history pays for exactly N genuine reads and ends at the same depth; no early stopping, extra signal from a chosen action, or measurement-cost asymmetry. Full local transcript/workspace and MAP decoding allowed. Policies may randomize independently; averaging over a pre-drawn random tape cannot beat the best deterministic policy. The performance number is the Bayes probability of getting **both bits right**, not Hamming or single-coordinate accuracy. No deployed receiver or energy claim.

Put M3=q³+3q²p (the success of three reads of one bit). On the tree at N=5,

    best preselected success = q M3
    best feedback success    = q² M3 + 2pq³
    success gain             = p q³(1−2p) > 0.

At p=1/4 these are 324/512 versus 351/512 (success increases by 27/512; the error falls from 188/512 to 161/512). The independent-edge rank is two in both menus. With nonzero BSC error all four worlds retain positive posterior probability on every transcript; no zero-error solvability is claimed.

**How it works.** Read A twice. If the reports agree, read BBB. If they disagree, read ABB, using the additional A read to break the tie. When the first pair agrees, its unconditional probability of agreeing *correctly* is q², and B then has success M3. A clash occurs with probability 2pq; conditional on it the two remaining estimates each have success q. Both branches use exactly five observations. An optimal fixed schedule reads A once and B four times (two and three also work); the optimal Bayes success with an even count ties that with one fewer. Optimality against *every* fixed or adaptive schedule, not only these witnesses, follows below.

**Topology control and nonmonotonicity.** The table gives best feedback minus best fixed *success*, not the success itself. For N=0,…,7 the best feedback success itself is the same on these two graphs; this is a finite table, not an all-horizon equivalence.

| read count N | tree {A,B} | triangle {A,B,A XOR B} |
|---|---:|---:|
| 0–4 | 0 | 0 |
| 5 | p q³(1−2p) | 0 |
| 6 | 0 | 0 |
| 7 | 5p²q⁴(1−2p) | 2p²q⁴(1−2p) |

The fixed triangle word ABBCC reaches the optimal five-read tree value for *every* p. The triangle optimum at five is no larger (see the coefficientwise upper certificate). At six both menus can simply use AAABBB, with success M3². Gaps vanishing at six do not mean an additional read hurts either policy class. Only the **difference** between optima need not increase. The tree and triangle exhaust connected simple graphs on three vertices up to relabeling; changing the root or the basis of a two-edge tree merely relabels the four equally likely joint answers. One simple edge supplies only one action and is never adaptive. Thus the three-vertex/two-edge and five-read minimality is **within the two-mode connected three-vertex experiment** (and no smaller connected simple graph has an action choice). No lower bound is asserted across bigger graphs, unequal reliabilities, nonuniform priors or different losses.

**If the question names just one directly observable parity**, using all N reads of it is optimal on either menu, at every N. To simulate any competing adaptive policy from N direct BSC samples of the target X, privately draw an independent fair nuisance bit U spanning the other dimension. Any legal parity is U, X, or X XOR U in this basis. For U, use known U and a fresh internal noise coin; for X or X XOR U use the next unused direct receipt, optionally XOR'ing U. This produces the exact conditional transcript law given X. At most N receipts are consumed, and direct MAP on the full available N is optimal. For the tree this statement covers only its directly observable named bits, not a request for C when C is absent. At p=1/4, five direct reads of a named bit already reach 459/512; this is a different loss from the joint decision above.

## Exact certificate

For each leaf transcript of length n let e_x be the number of agreements under world x. The joint mass of the world and transcript is pⁿ(q/p)^{e_x}/4 even for adaptive actions: the policy is already fixed by the preceding reports. A leaf MAP contributes pⁿ(1+s)^{max_x e_x}/4 with s=q/p−1≥0. The upper-envelope recursion sums over the two reported outcomes and maximizes across allowed actions (fixed words have no intermediate maximization). The prior, full likelihood, fixed depth and per-history actions are explicit. Ties in decoded worlds do not change success. The endpoint p=0 is obtainable by continuity for each finite experiment, but is excluded from the odds parameterization.

- **Lean:** `Receipt.lean` proves the binomial expansion over leaves; every raw, exactly-five-read binary decision tree has coefficient k bounded by the scalar Bellman maximum for that k. A single explicit tree actually attains all six bounds. All 32 ordered fixed schedules are bounded similarly and a single fixed schedule attains them all. Nonnegative powers of s lift the certificate to any linearly ordered field (in particular real p); `optFive`, `optStatic`, `fiveDifference`, `normalizedGap`, and `strictGap` prove optimality and strictness, rather than just evaluating two policies. `triangleWitness` proves that ABBCC matches the tree's adaptive witness symbolically. The uniform Bayesian interpretation of the deterministic score and the single-target simulation are written arguments.
- **Exact CPU extension:** `replay.py` represents an attainable polynomial by its full tuple of nonnegative integer coefficients in s. At *every* adaptive branch it accepts the maximum only if one candidate polynomial dominates every other candidate coefficientwise; an incomparable case raises an error, never silently constructs an unattainable envelope. Fixed word permutations preserve the likelihood sum, so enumeration of multisets suffices there. This proves the finite table above by integer certificates (6,402 memoized subproblems across the 16 runs). Independently, a rational likelihood-vector Bellman recursion and literal fixed-word transcript enumeration agree at four distinct p values, for all 16 menu/horizon pairs, with a further 64 single-target comparisons. The auxiliary triangle *upper bounds*, earlier-horizon minimality, and six/seven-read cells are general-p exact symbolic CPU results, **not** additional end-to-end Lean theorems. Complete coefficients and at least one maximizing fixed word per cell are in `EXACT.json`.

## Scope in the project and literature

The [noiseless retention-cut baseline](https://github.com/20171806011/EM-FloatFormer/commit/5c04221b1319e80a7f46c3ee4a84b86dee65dc1f) separates reversible display suppression from actual missing relative-state information. We do not change that result. The [mod-13 chirp fixture](https://github.com/20171806011/EM-FloatFormer/commit/8279e5d63d022feca9b9ac5c04d3c0b97db04283) asks about zero-error identification with bounded adversarial report freedom and affine nuisance. [M7 Gaussian active-cache simulation](https://github.com/20171806011/EM-FloatFormer/commit/36a7b01c10f1530d75fd95af1bc9758b2c7febc1) instead prices old-label precision and compares two continuous Gaussian measurements under uniform guarantees. Neither supplies this homogeneous binary repeat/channel menu with finite whole-vector Bayes loss.

Adaptive controlled hypothesis testing and adaptive label allocation are established topics: [Nitinawarat, Atia & Veeravalli](https://arxiv.org/abs/1205.0858) give an asymptotic feedback separation for multihypothesis controlled sensing, and [Hu & Frazier](https://proceedings.mlr.press/v51/hu16a.html) study budgeted noisy binary label allocation. The [shared binary mechanism study, §§8–11](https://b-theory-website.vercel.app/read-online/adaptive-bit-acquisition-and-memory/) is particularly close: it analyzes two BSC ports with a one-bit terminal message and random-coordinate/Hamming loss, and proves a no-gain bound there, not for an unrestricted whole-vector estimate. No literature priority claim. Our contribution is the small matched-menu, fixed-clock, all-p certificate and its precisely stated scope.

## Reproduce

Tested with Lean 4.36.0 and mathlib `fc4f59e5`. From this directory, with the mathlib libraries on LEAN_PATH (or prefix the Lean commands with `lake env` inside a matching mathlib project):

```sh
set -eu
sha256sum -c SHA256SUMS
python3 -B replay.py | cmp - EXACT.json
lean --trust=0 -DwarningAsError=true -o Receipt.olean Receipt.lean > actual.txt
cmp actual.txt LEAN.txt
LEAN_PATH=".:$LEAN_PATH" leanchecker Receipt
```
