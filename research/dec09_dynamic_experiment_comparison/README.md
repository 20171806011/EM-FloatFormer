# More informative reports need an admissible writer to improve the shared update

**Exact obstruction.** In a one-read, two-field update model, the
new report strictly Blackwell-dominates the old report through a
**common** garbling across both parents. Nevertheless, with a
deterministic writer and the same two-bit frozen output packet, no
writer can match the old risk on every parent and task. Minimum
worst-parent whole-packet error rises from **13/50 to 16/50**;
minimum worst-parent/field error rises from **11/50 to 13/50**.
An independent fair encoder coin restores every old conditional
packet law without more persistent memory. A trusted parent tag
instead enables a strictly better direct update. This is not a
failure of Blackwell's theorem when its randomized garbling is
an admissible operation.

## 1. Empirical motivation and exact decision object

The pinned [Wi-Fi CSI replay](https://github.com/20171806011/EM-FloatFormer/blob/330c452f9d0c7e4f237b981796f853c7df2bf5af/research/observation_to_operator/real_replay/README.md)
reported that one late bin improved position-level class accuracy
from 55.44% to 62.86%, but reduced fully correct six-class panels
from 174/754 to 142/754. The overlapping panels come from one
instrument recording; the replay did not prove a Blackwell order
or a causal failure mechanism. The [Q8 paired-support audit](https://github.com/20171806011/EM-FloatFormer/blob/f73a81190b5a129a46017775facb2aefe851198d/research/dec09_q8_prospective_support/README.md)
and old routing results motivate keeping prior-only calibration
features, separate comparator truth, and lawful read access
distinct. See also the project's
[Q12/Q13 release gate](https://github.com/20171806011/EM-FloatFormer/blob/7aade8e8b3adccfe2e1dfc23f2436b83f0cd2c26/research/dec09_q12q13_release_gate/README.md)
for why partial detector correctness is not a complete typed
revision. Unlike the [unknown-calibration equivalence-class study](https://github.com/20171806011/EM-FloatFormer/blob/1a39f93611f9ec7a5e605023796e292effe2a240/research/dec09_unknown_calibration/README.md),
our two parents are statistically distinguishable and have the
*same* edit-state prior. Unlike the [Q19 resource-ranking example](https://github.com/20171806011/EM-FloatFormer/blob/59aed813784beb13b9216dd387342944006fa0da/research/dec09_resource_certificate/README.md),
we explicitly know the raw experiment order and compare the
same legal writer and frozen late decoder.

Use standard [Blackwell comparison of experiments](https://doi.org/10.1214/aoms/1177729032)
and [Le Cam's approximate sufficiency](https://doi.org/10.1214/aoms/1177700372)
as the statistical baseline. The finite randomization identity
below is their reasoning applied to a **specified, legal
semantic update**, not a new general theorem of statistical
experiment comparison.

### Protocol and information boundary

An old cache was written before the newly reported event; its
value is c. A world w specifies the physical state, parent regime,
and realized c. Old and new experiments give respectively E(y|w)
and F(z|w). The old deployed writer U_c(y) produces one allowed
new packet. The new writer sees c,z and must choose a packet from
the same finite authorized set; unless a parent tag is explicitly
given, it does not know which parent distribution generated z.
The correct physical answers are not supplied. A later query
reads only the new packet via a fixed decoder. The writer cannot
know the late query or choose separate packets for separate tasks.
All comparisons fix the initial cache and its read access.

Two packet labels that always decode to the same vector of late
answers and status/abstention outputs may be merged for *this
one-step benchmark*. Let S_c be the allowed set of these vectors,
with at least one legal packet label for each; the vector includes
everything counted by the benchmark, not just separate marginals.
The old deployed policy induces A_w(s), the probability of
semantic output s. A legal stochastic new writer K_c(z,s)
induces B^K_w(s)=sum_z F(z|w) K_c(z,s). An ordinary deterministic
writer has each K row degenerate. Query and parent-group scores
are computed only after writing; no common hidden random tape,
free packet ID, or parent hint is provided in the deterministic
comparison.

A physical nested read that literally includes old y and permits
the old update via projection is a different case: it can ignore
the added sample even deterministically. Here there is one report
at the update port in each arm. The newer port replaces the
old reported statistic and does not supply the old noisy draw.

## 2. Two exact comparisons, with their quantifiers

**Universal bounded semantic loss, with stochastic writers.**
Define the directed distance from the fixed old updater to the
available new writers by
```
Delta = min_K max_w TV(B^K_w,A_w).
```
The minimization is over one permitted common Markov writer;
each old c can have its own legal menu, but the writer does not
observe hidden w. Then Delta is exactly
```
max_(pi,ell) min_K sum_w pi(w) sum_s ell(w,s) [B^K_w(s)−A_w(s)],
```
where pi is any prior over worlds and ell is any loss in [0,1]
on a world and the **whole** decoded semantic packet. The fixed
old risk is not reoptimized for each ell. To prove the identity,
for fixed K use the positive part of a row difference as the
worst bounded loss, and select a worst row. Write
L_(w,s)=pi(w)ell(w,s); its admissible set is the projection of
the compact convex set 0≤L_(w,s)≤pi(w), sum pi=1.
An interchange of max and min is now the finite bilinear
minimax theorem (equivalently a linear program dual).
In particular Delta=0 iff **one** common typed wrapper reproduces
the old semantic packet law at every world. Equivalently in this
stochastic case, for every allowed pair (pi,ell) some common writer
can perform at least as well as the fixed old updater for that pair.

A common raw garbling is sufficient: compose it with the old
writer, if the sampler and output labels are permitted. Raw
garbling is not necessary; for example, a raw old report may
add a nuisance channel to a relevant sign, but if the legal
old writer keeps only the sign the new sign-only report matches
its semantic profile. Per-parent garblings, without one common
writer that works across the admissible regimes, are not by
themselves a transfer certificate. Conversely, our obstruction
below holds **even though a common raw garbling exists**; the
deterministic writer cannot implement it.

**One prespecified vector of parent and task risks.** Fix those
laws/priors and metrics as linear functionals R_i(K) on packet
distributions. For stochastic writers the exact worst excess
against the frozen old baseline is
```
D_risk = min_K max_i [R_i(K)−R_i(old)]
       = max_(lambda in simplex) min_K sum_i lambda_i [R_i(K)−R_i(old)].
```
This is a smaller LP for that application. TV bounds the excess
from above for all such [0,1]-valued metrics with normalized
parent-world mixtures; TV equality requires the unrestricted
world priors and losses in the first display. A positive TV
distance alone cannot diagnose a selected loss. Separate
field scores also need not determine a score for the entire
packet, nor an untouched-field or abstention guarantee.

With deterministic writers the feasible set need not be convex,
so the displayed minimax equalities with that smaller writer
set are not generally valid. Passing each weighted scalar loss
with a different deterministic rule does not mean one frozen
deterministic rule passes their vector jointly. The example
demonstrates the quantifier gap even if the scalar tests range
over *all* bounded semantic losses and priors.

## 3. Strict common Blackwell dominance, deterministic failure

Condition on the same old two-bit baseline packet “no corrections”
throughout. The true edit U is 0 (keep both), 1 (change field 1
only), or 2 (change field 2 only). The updated word has four states:
KEEP, EDIT1, EDIT2, and explicit ABSTAIN. Both-fields editing is
outside the authorized transition. The late decoder reads the same
word to report whether the queried field changes. The whole-packet
metric asks whether the full edit vector matches. ABSTAIN means
no answer (thus error under the *unconditional* accuracy metrics
used here); separately tracked coverage would be another metric.
ABSTAIN is allowed in all enumerations and cannot beat KEEP in
these losses. The baseline packet is fixed, not a variable the
deterministic writer can use as spare entropy.

The new report Z has rows blank, clear-1, clear-2, and columns
U=0,1,2. The two parent **joint** laws (not conditional channel
matrices) have these integer numerators over 50:
```
        parent A                 parent B
     2   10    4              2    4   10
     1   12    1              1   18    1
     1    1   18              1    1   12
```
Both have full support and the same U prior (4,23,23)/50; regimes
differ in the report mechanism, not the true edit mix. The
report marginals are (16,14,20)/50 and (16,20,14)/50, so there is
no exact equivalence of parent observation laws. The comparison
is finite-budget: exactly one report, no extra sample or
parent label in the blind experiment.

The *same* coarsener in both parents keeps clear reports and
turns blank into one of the two clear labels with a fair coin.
The old physical report distribution Y is this coarsening.
It does not supply its coin separately; the old **deterministic**
updater simply writes the corresponding label. Strictness of
raw dominance: even in known A the best new raw rule gets
40/50 packet success, and the coarser experiment cannot exceed
37/50 (its two observation rows have maxima 17 and 20).
The same holds by symmetry in B. Hence a reverse garbling is
impossible, even for a known parent.

### Sharp laws and the difference between field and packet scoring

In either parent's clear rows, writing the corresponding clear
label is simultaneously optimal for each field and the packet:
the posterior majority of that field's positive class exceeds
one half, and of the other field's negative class exceeds one
half. Every other write worsens at least one metric there and
never improves one. So it suffices to vary the blank-row rule.
For the supported labels, let p1,p2 be probabilities of writing
the two edits there; the remaining probability is KEEP (ABSTAIN
is pointwise dominated). Multiply risks by 50:
```
A-field1 = 13−4p1      A-field2 =  7+8p2
B-field1 =  7+8p1      B-field2 = 13−4p2
A-joint  = 18−8p1−2p2  B-joint  = 18−2p1−8p2
```

| Blank decision; correct clear rule | A field 1 | A field 2 | A whole | B field 1 | B field 2 | B whole |
|---|---:|---:|---:|---:|---:|---:|
| Keep | 13 | 7 | 18 | 7 | 13 | 18 |
| Edit 1 | 9 | 7 | 10 | 15 | 13 | 16 |
| Edit 2 | 13 | 15 | 16 | 7 | 9 | 10 |
| Abstain (both unanswered) | 19 | 19 | 20 | 19 | 19 | 20 |
| Fair encoder coin, or old report + fixed writer | 11 | 11 | 13 | 11 | 11 | 13 |

All entries are error counts over 50. Thus the best deterministic
packet-minimax choice picks an edit on blank (16/50); the best
field-minimax choice **keeps** on blank (13/50). The minimum maximum
componentwise excess over six old risks simultaneously is 4/50.
If stochastic writes are permitted, the field inequalities
against the old vector force p1=p2=1/2, leaving no residual KEEP
or ABSTAIN. Any altered clear state would increase a protected
component and cannot offset this requirement. Hence the fair
coin is unique at the blank row among writers preserving all
scores. Independent per-packet fair coins at the writer achieve
the prediction-time population guarantee without extra persistent
packet bits or read budget. A single frozen draw shared across
deployment is not the same empirical group guarantee.

For **every** linear weighting of group and task scores there is
a deterministic endpoint as good as the old score: the old row
is the average of the two deterministic EDIT1 and EDIT2 rows.
In fact their fair mix reproduces the old output distribution
conditional on every (parent,U), so this scalar statement extends
to arbitrary priors and arbitrary bounded semantic losses.
Nevertheless no single deterministic endpoint meets the six-vector.
If a trusted parent tag is allowed before writing, choose blank
EDIT1 in A, EDIT2 in B, attaining minimum max-parent packet risk
10/50 and minimum max-parent/field risk 9/50. The tag is a new
source of information, not an uncounted part of the blind codec.

For the unrestricted semantic-loss tests, deterministic
min max TV is **1/4** over the six (parent,U) rows. A map with
TV below or at 1/4 must send the two clear symbols to their
respective edits: for clear-1 consider parent B at U=1, and
for clear-2 parent A at U=2. Each clear symbol carries mass
18/23 there and its old edit has mass 20/23. Dropping that
clear action costs TV at least 15/23. With clear maps fixed,
at U=0 (conditional blank mass 2/4) any deterministic blank
assignment has TV at least 1/4 relative to the half split.
Choosing either edit at blank attains max TV of 1/4; the fair
stochastic writer has TV=0. Thus restricting to deterministic
writes even makes the general min/max order differ: every
individual bounded scalar test admits a nonworsening deterministic
endpoint, but their common worst case has positive gap.

## 4. Dynamic continuation and benchmarking use

Immediate semantic equality is not necessarily invariant under
another update. In the smallest explicit control, cache labels
A and B both decode to 0 and C decodes to 1; from A one can
legally write C on a fresh event, whereas from B only B survives.
A first-step wrapper reproducing the immediate output using B
rather than A has zero one-step semantic distance and then
cannot make the same later revision, even with identical later
evidence. If every step instead reproduces the full next-packet
law conditional on each actual old packet and world, and the
next physical environment depends only on the shared modeled
history, then composition by induction preserves the full
trajectory law. A smaller semantic quotient can be used in this
induction only when it is sufficient for the admitted future
transition and observation rules, not merely for present answers.

For a receiver test, first fix actual old packet access, which
writes are legal, whether a safe rollback path sees the old
read, whether the wrapper has independent sampling randomness,
and whether parent calibration IDs are actually delivered.
Keep parent/group IDs for adjudication even when they are not
available to the writer. Use a separate oracle for revision
targets; fit candidate wrappers without held parent outcomes.
Compare a common typed-writer LP, a parent-oracle LP (diagnostic
only when the tag is hidden), and the deterministic feasibility
check under exactly the **same** codebook and paired candidate
budget. Report per-parent/field and whole-packet scores with
coverage/no-op separated. Establish conditional law support
before claiming raw Blackwell order; agreement of pooled
accuracy or one field rank is not such a test. The synthetic
table is a falsifier of an inference about a pipeline, not
evidence of why the pinned radio score changed.

## Replay and formal boundary

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true DynamicComparison.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The independent Python oracle uses exact joint counts, posterior
conditioning, and Fraction, checks all 64 deterministic policies,
both parent oracles, discrete stochastic alternatives, the common
conditional garbling, weighted-risk dual witnesses and typed TV.
Fourteen actual Lean statements check full support/identical
priors; deterministic exact field, packet and regret optima
(including abstention); the common mixture, strict known-parent
comparison, tagged optima, fair-coin condition, TV sign dual
algebra and exact deterministic TV; and the dynamic semantic
alias. The general finite minimax/LP identity and dynamic
composition argument are written proofs, not formalized end
to end. No model, receiver, paid service or new data were run.
