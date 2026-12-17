# A cached conclusion cannot fill selectively missing current evidence

**Exact separation.** In a synthetic registered-panel update, 101
missing signed measurements can hide the distinction between truly
reversing and truly keeping the old conclusion, even with a complete
old cache and a correct authenticated list of the missing IDs.
Independently auditing **100 out of 101** still leaves minimum
worst-state forced-decision error **51/202 (~25.25%)** if the full
evidence can sit one vote from the decision boundary. If incorrect
certificates are forbidden, the best worst-state coverage at that
budget is only **50/101 (~49.50%)**. With a strong external margin
promise the required audit count changes exactly. This is selection
uncertainty about the physical input, not an emitted-delta completeness
error after the authoritative change is already known.

## Scope and provenance contract

A previously issued **provisional** binary conclusion has a positive
old integer evidence margin a. Positive and zero scores favor keeping
the old conclusion; a negative score means reverse. A fresh panel of
eligible target-epoch readings was registered independently, with
immutable reading/lineage IDs and a fixed signed score contribution
x_i∈{-1,+1} per reading. Think of a calibrated pilot read producing a
predeclared positive/negative vote, not a universal Bayesian signal
model. Delivered readings are trusted exact and their contributions
sum to v. The receipt identifies exactly which m registered readings
are absent. Their values can be missing *selectively*, with arbitrary
dependence on any panel sign; nothing assumes missing at random.
The panel and mask are fixed before any audit randomization. The full
decision score is S=a+v+sum_missing x_i. A **logically certified** old
fact would not be invalidated by adding consistent constraints;
this model concerns revision of a provisional aggregate decision.

This receipt contract is stronger than equal eligibility counts, a
new output timestamp, or legitimate citations for each delivered row.
The external manifest and the delivered values must be bound to the
same intended epoch/lineage and to the configured score. A missing
slot here is not a physical zero, a stale measurement, or a wrong-chain
measurement. Repeat queries to the same censored stream keep its
omitted values concealed. A trusted audit, when available, returns
the exact value of a selected missing slot in the registered panel by
a separate eligible acquisition or archive. A future or unmatched
reacquisition is not assumed to recreate that historical value.

## The exact unaudited decision certificate

Put A=a+v. If k of the m missing signs are positive, the score is
A+2k−m. Its feasible extremes are A−m and A+m, attained at k=0,m.
With no additional gap promise:

- **Certify keep** iff A−m≥0.
- **Certify reverse** iff A+m<0.
- Otherwise opposite full decisions fit the same entire old cache and
  receipt. Forced-decision minimax error is exactly 1/2: both possible
  worlds are observationally identical, and a fair coin achieves the
  bound. A zero-wrong policy must report uncertainty instead.

A string of authentic newer observed values can thus fail to justify
any reversal, not because the values are false but because the missing
values could have changed the aggregate. Conversely, an appropriate
margin can certify a decision despite unobserved rows. Without a
trusted m or bound on it, these inequalities are not available.

### A shared cache still needs an old margin

For G late-selectable conclusions, take independent old margins
a_i∈{2,4,…,2B}, all with the identical published old answer “keep”.
There is no old raw access after compression. A legal later panel has
2B signed readings (and may be fully delivered). Its sum v can be
any even integer in [-2B,2B]. Two different margin vectors disagree
at some i with a_i<a'_i after ordering. The same fully delivered
panel v=−a'_i requires reversal in the first history and keeps a tie in
the second. Thus any exact codec covering all fully certifiable inputs
needs at least B^G messages even though all published old answers
are the same. Sending the tuple index attains ceil(log2(B^G)) peak
retained bits, also enough to apply the missingness guard on each
late-selected question. This requirement is separate from the new
audit budget: storing extra old bits cannot fill an arbitrary missing
current increment.

## Exact missing-slot audit tradeoff

The audit sees the public receipt/old margin and can select missing
IDs adaptively; one query reveals one trusted current sign. Analyze
the hard centered receipt A=0, odd m=2k+1. Assume an independently
justified integer margin promise |S|≥2g+1, 0≤g≤k. With
L=k−g and H=k+g+1=m−L, the missing population's number of
positive signs is at most L (reverse) or at least H (keep).
The promise is *not* inferred from the delivered scores. Let J be
the positive count from q uniformly selected distinct missing IDs,
q≤m, and write J_H for the hypergeometric count at H positives:
Pr(J_H=j)=C(H,j) C(m−H,q−j)/C(m,q).

The best worst-state errors and strict-coverage scores over all
strategies with q reads are
```
forced binary decision:   R(q) = Pr[J_H<q/2] + (1/2) Pr[J_H=q/2],
strict zero-wrong output: C(q) = Pr[J_H>L].
```
In the first protocol output sample majority, with a fair independent
coin on ties. In the second, certify keep if J>L, certify reverse
if q−J>L, otherwise abstain. Coverage is the probability of a
certificate, minimized over admissible panels; it is not accuracy
conditional on the returned answer (that is 1 by construction).
Both formulas require uniform randomized audit IDs in general.
On a guaranteed-perfect budget no sampling randomization is needed.

### Converse, including adaptive indexing

Fix equal prior weights on two ensembles uniformly permuting H or L
positives over the *same* missing IDs. Both see identical old and
delivered inputs. Conditional on a transcript under either ensemble,
unread IDs are exchangeable. The probability of a plus at the next
unread index therefore depends only on the remaining counts, even
if the index is chosen using all previous values and all independent
random seeds. Re-reading an ID discloses no new sign; an early-stop
scheme can be padded with fresh reads. The law of the q observed
signs equals sampling without replacement, and conditional on its
count the order has the same distribution under both ensembles.
Chosen index labels add no information beyond the seed and signs.
Thus Bayes bounds for these two hypergeometric boundary populations
also bound the best adaptive worst-state performance.

For forced decisions the H law is the L law reflected about q/2.
If j≥q−j and j≤L, the ratio of H to L probability is
f(j)/f(q−j), where
f(t)=C(H,t)/C(L,t)=product_(i=0)^(t−1) (H−i)/(L−i);
it is nondecreasing. If j>L the L mass is zero. The reverse
comparison follows by reflection. Therefore majority is Bayes under
the symmetric boundary prior. For a zero-wrong policy any transcript
with positive probability under both boundary ensembles must be
abstained. A transcript feasible at H is infeasible at L precisely
when j>L (there are already at most L observed negatives). The
analogous condition holds at L, giving the coverage upper bound.

For arbitrary fixed placements with more than H positives or fewer
than L positives, a uniform index sample's count is stochastically
monotone in the total positives. Couple nested placements with the
same uniform subset; the count only increases when a negative is
changed to positive. Hence the majority and zero-wrong gates attain
the stated worst-case bounds at the boundary populations. In
particular, no positive coverage is possible for q≤L, even after
unanimous reports. For even q>0 the forced risk equals that for q−1:
discard a uniformly chosen sampled ID, and the remaining odd
sample keeps the majority on all non-ties and uses a fair tie-break
on ties.

### Exact perfect-audit threshold and penultimate failure

More generally, for a known m and two count classes k≤L and k≥H
(0≤L<H≤m), not necessarily centered, the two boundary transcript
supports overlap exactly when q≤m−(H−L):
the largest plus count feasible under L is min(q,L), while the
smallest under H is max(0,q−(m−H)); the other endpoints are
monotone. Thus any worst-case-perfect strategy requires
q≥m−(H−L)+1 independent distinct missing-slot reads, and a fixed
sample of that size suffices. In the centered case this is **m−2g**.
This is a lower bound for the declared single-slot audit interface,
not for a separately trusted source that can return a full subtotal
or an independently certified sufficient statistic.

For the no-gap centered case g=0 and q=m−1, the only ambiguous
transcript is a sample tie. Under H it occurs exactly when the
unaudited slot is positive, with probability (m+1)/(2m). Thus
R(m−1)=(m+1)/(4m) and C(m−1)=(m−1)/(2m).
Even a 25% worst-case error requirement demands reading all missing
slots in this case. At m=101, independently certified full-score
margin 11 instead of 1 reduces the zero-error budget from 101 to
91 and the 5%-error budget from 101 to 71 (see exact-check.txt).
Seeing more selected reports is not how to obtain that guarantee.

## How to use this in a benchmark

1. Freeze an independent slot/lineage manifest before scores arrive.
   Archive the per-slot absence mask, not merely counts or references
   to delivered winners. Preserve the old score’s decision margin,
   not merely its sign.
2. Compare a retry of the same filtered feed to a precommitted
   independent audit of omitted slots. Include near-threshold paired
   opposite worlds with identical delivered receipts and matched
   control panels where an external margin really is known.
3. Track false reversals, missed reversals, genuine abstentions and
   their coverage separately. A guarantee about a score made from a
   delivered subset is neither a guarantee about complete evidence
   nor the accuracy of a detector against physical truth.

This is an information/access statement for exact bounded signed
contributions; unknown correlated measurement errors within returned
rows, false provenance, continuous scores, and live channel drift require
other models. It neither reruns a frozen host nor fits any real sensor
or missingness mechanism.

## Replay and Lean scope

```bash
python3 -B verify.py | cmp - exact-check.txt
lean --version   # verified with Lean 4.19.0, release
lean --trust=0 -DwarningAsError=true ChangeProof.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Python independently enumerates every fresh next-index choice in
small adaptive decision trees, all uniform subsets in centered
fixtures, old response signatures, and exact support boundaries
and operating points using integer/Fraction arithmetic. Twelve Lean
statements check the signed endpoint guards, identical-receipt coin
bound, general support-overlap criterion, sharp centered threshold,
strict certification support, penultimate ambiguity, old-margin
separation, a finite all-cutoff likelihood check at m=11 and an exact
arithmetic check at m=101. The general hypergeometric statistical,
adaptive exchangeability, and message-size arguments are written
proofs, not formalized end to end. No recording, model call or paid
compute was used.
