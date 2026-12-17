# Q15: a verified unlabeled session census can cut worst-case truth-audit cost nearly in half

**Result.** Given externally certified counts of positive *sessions* but not
their identities, exact nonadaptive winner certification has a sharp weighted
formula: audit every group except one highest-total-cost **exchange class**
per census block. Sequentially choosing which independently verified
session to request can beat every such fixed plan. Five unknown sessions
give an exact **2 adaptive versus 3 fixed** separation; a scalable family
gives **$m+1$ versus $2m+1$**, or **10 versus 17** with explicit unequal
setup costs. With the *same* five-session gain and no census, the optimal
costs are **5 versus 5**. No statistical sampling confidence or empirical
claim is used.

## 1. What truth is actually available?

Freeze a complete, legally matched event ledger, both candidate binary
predictions and all denominators before requesting any new labels. A record
where predictions agree contributes zero to their accuracy difference.
For the concrete grouped model all still unadjudicated disagreements
have incumbent A predicting 0 and candidate B predicting 1. Within each
session $i$ the $w_i>0$ such events have **one independently justified common
physical truth** $x_i\in\{0,1\}$. For instance they are controlled repeats
of a stable externally defined receiver condition. A later audit purchases
a defensible independent truth join for that session, returns $x_i$ exactly,
and costs the predeclared setup/adjudication price $c_i>0$. Different sessions
may cost different amounts. This common-truth contract cannot be learned
from a model's label agreement, file dates, or a shared source name.
A mixed session must be split into independently justified units or use a
different audit model.

A separate trustworthy census may already say exactly $k$ of these named
sessions are positive, without saying *which*, or give such exact counts
in disjoint registered blocks. A count of **events** is not a count of
sessions when $w_i$ differ. The corresponding permitted label assignments
are the whole fixed-count slice (or product of slices); positivity
indices are simply unknown. Example sources would be an authorized
independent instrument inventory of which experiment runs were in fact
active in total, without the expensive session-to-record assignment.
The inventory and the common-truth qualification are prerequisites,
not sample estimates or free extra reports. An independently labeled part
of the old ledger contributes a known gain $D_0$. We charge additional
session audits only; when the census or known term must be obtained from
scratch their costs must also be charged.

The unnormalized paired gain is
$$G(x)=D_0+2\sum_i w_i x_i-\sum_i w_i.$$
Any registered common denominator leaves its sign unchanged.
The output is **B wins**, **A wins**, or **certified equality**, with no
permitted false sign. When budgets or receipts are insufficient, an
evidence check may return **uncertified/abstain**, which is neither a tie
nor successful completion of a guaranteed certification policy. The
tie-free examples below must deliver a definite sign on **every** world
under their independently verified promise, not merely on easy cases.
No per-case failure probability or expected-work shortcut is admitted.

## 2. Exact fixed-schedule theorem, even for non-threshold decisions

Let $f$ be the requested output on any fixed-count slice; it may be the
three-way gain sign or another declared output. Start with one census block.
Sessions $i,j$ are in the same *exchange class* when swapping their two
labels preserves $f$ on **every** admissible panel. This is an equivalence
relation: the transposition $(i\ k)$ is $(i\ j)(j\ k)(i\ j)$, and every
within-block swap preserves the known count. The relation concerns all
conditional **decisions**, not equal hardware or equal frequency of a
label in observations. Equal weights imply equivalence for the linear
gain; unequal weights can also be equivalent if they never straddle a
decision threshold given the census.

**Claim.** A fixed set of audits suffices precisely when all omitted
sessions in each independently counted block lie in *one* exchange
class of that block (allow empty sets). Thus the exact minimum cost is
$$
\sum_{b}\left(\sum_{i\in b}c_i-\max_{C\subseteq b\text{ exchange class}}
               \sum_{i\in C}c_i\right).
$$

**Necessity:** if two omitted sessions belong to different classes, some
admissible assignment and its swap disagree on $f$ and produce precisely
the same audited labels. **Sufficiency:** two worlds agreeing on the fixed
audits have the same number of unaudited positive bits inside each block.
Swap unmatched positives with unmatched negatives in that block until the
worlds agree. Each swap of unobserved spins is within one class, so the
requested decision cannot change. This proof applies to arbitrary output
labels on the stated product of slices and needs neither full truth
reconstruction nor any stochastic coupling assumption. A fixed **order**
with early stopping has the same minimum in worst-case charged cost:
its longest used prefix suffices as one fixed set, and costs are positive.

The test is concrete for the paired gain. For potential swap $i,j$ inside
one counted block, consider $R$ containing its other $k-1$ positives
(and any permitted other-block labels). Compare $f(R\cup\{i\})$ and
$f(R\cup\{j\})$. For the single-block threshold this is a subset-sum
reachability query with exact cardinality $k-1$ over the other session
sizes; both sums and the known offset are fixed before any label work.
The graph of pivotal swaps is **complete multipartite** by the equivalence
proof; one need not solve a generic weighted vertex-cover instance.
A numeric certificate after some audits is even simpler: the remaining
sum is bounded sharply by the sum of the smallest and largest $k'$ unknown
weights, where $k'$ is the remaining positive count. Apply the gain formula
to both endpoints; certify only if both signs agree. Contradictory counts
are invalid receipts; opposing feasible signs mean uncertified unless
more evidence is bought. No assumption that every intermediate sum is
reachable is needed.

## 3. Minimum five-session counterexample and the scalable boundary

Arrange unknown session sizes as low $L=1$, middle $M=2$, pivot $P=3$,
and high $H=4$; there may be multiple sessions of the same size, but
exactly one pivot. The independently counted quota is **two positive
sessions**, and the earlier independently labeled part has
$D_0=\sum_i w_i-9$. Thus $G=2S-9$ for positive-weight sum $S$,
so a tie is impossible and B wins iff $S\ge5$. The offset is a fixed
signed contribution from already adjudicated disagreements, not a
choice of threshold fitted after looking. For the smallest panel the
offset is $+3$.

| Result of auditing the pivot | Remaining exact question | Why |
|---|---|---|
| Positive | Is any low session positive? If yes, A wins; otherwise B. | The one other positive combines with 3; only size 1 loses. |
| Negative | Is any high session positive? If yes, B wins; otherwise A. | Among two positives from sizes 1, 2 or 4, any 4 wins; without 4 both sum to at most 4. |

For five sessions $(1,2,2,3,4)$ there are ten possible two-positive worlds.
The policy above uses **two** audits; optimal fixed work is **three**.
Indeed the four weight classes are the exchange classes: a swap between
1 and 2 can be distinguished with partner 3; between 2 and 4 with
partner 1; between 3 and 2 with the other middle partner 2; between
3 and 4 with partner 1; between 3 and 1 with partner 2; and between
1 and 4 with partner 3. A fixed plan can omit both middle sessions;
no plan can omit a different-class pair. A one-query adaptive policy is
also fixed, so two is optimal. With unit prices and a genuinely
tie-free sign decision, no smaller sorted threshold panel has a gap:
for quota 1 (or one remaining negative) it is a search for a single
marked ID, whose all-no path forces a complete one-label side.
For four sessions with quota two, create the graph whose edges are
winning pairs. Repeatedly remove either the maximum-weight vertex
(universal if it wins against the minimum) or the minimum-weight vertex
(isolated otherwise). The final two vertices then had the same relation
to every removed vertex and are interchangeable. Thus there is a fixed
plan of at most two and an adaptive one-read plan would again be fixed.
This is the standard threshold-graph deletion argument; see the
[threshold graph reference](https://pmc.ncbi.nlm.nih.gov/articles/PMC2930250/)
and [general query complexity on a fixed-weight slice](https://www.sciencedirect.com/science/article/abs/pii/S0012365X24000852).

**Unit-cost continuum of instances.** With $\ell,h\ge1$ low and high
sessions and at least $\max(\ell,h)+2$ middle sessions, the same four
exchange classes give exact fixed cost $1+\ell+h$. The same router
gives adaptive cost $1+\max(\ell,h)$. For the lower bound suppose a plan
costs at most $R=\max(\ell,h)$. Return zero on every queried nonpivot
under that budget: there always remain at least two unaudited middle
sessions. Before auditing the pivot, “two middle positives” and “pivot
plus middle positive” are both compatible and have opposite signs;
the policy must audit the pivot. If the low side is longer, answer
pivot positive. At least one low remains unaudited, since one of the
$R$ audits was already spent on the pivot; a low or a middle remaining
positive gives opposite signs. Otherwise answer pivot negative.
Some high remains unaudited, and “high plus middle” and “two middles”
disagree. Both adversarial paths are legal completions of the very same
quota and preserve every returned independent truth. At $\ell=h=m$ the
cost ratio tends to two; no assertion is made that two is a bound for
all possible audit menus or constraints.

**Unequal setup prices.** Let $C_L,C_H$ be the total costs of each
extreme side and $p$ the pivot cost. If at least two middle sessions
each cost more than $B=p+\max(C_L,C_H)$, an adaptive policy with a
smaller budget cannot touch those hidden reserve sessions. The same two
completions force pivot audit then all of a worst-side class, proving
exact adaptive optimum $B$ versus $p+C_L+C_H$ fixed. The checked
companion uses low costs $(1,3,4)$, middle $(20,21)$, pivot 2 and high
$(2,5)$: **10 versus 17**. If a protocol could cheaply ask a different
aggregate whose answer is the sign directly, it would not have this
predeclared one-session audit menu.

## 4. Why the inventory matters rather than merely early stopping

On the uncensored **unrestricted cube** (no census or other label
relations), sign of a positively weighted sum has no worst-case adaptive
discount, even with setup costs and genuine ties. A coordinate is
essential if it can flip the decision with other bits fixed. For one
threshold, if a weight $a$ is essential, every weight $b\ge a$ is
essential: exclude these two coordinates and use the witnessing subtotal
$s$. If the narrow variable pivots with the wide one zero, switch wide
instead with the narrow one zero. If it pivots with the wide one one,
switch wide with the narrow one one; the inequalities follow from
$a\le b$. A three-way sign is determined by a pair of monotone thresholds,
so the relevance implication holds for it too.

After the first audit choose the response branch retaining a witness for
the lightest remaining essential coordinate (the witness uses one fixed
value of the first bit). Every heavier essential coordinate then remains
relevant in that unconstrained residual cube. Inductively an adversary
forces one path to pay **all** initially essential costs. Querying them
as a fixed set attains it. Inessential labels cannot surprise the
protocol when the domain is a product. Worst-case cost, not expected
cost, is at issue: independent randomization with a hard cost bound and
zero failure can be fixed to a successful seed across the finite worlds;
no claim is made about positive error or worst-case **expected** cost.
That makes the independently certified quota, not generic adaptive
enthusiasm, the reason the five-session example saves work.

## Practical use and reproducibility

Lock the paired eligibility ledger and audit menu, certify scope and
constancy within sessions, authenticate the count source and known offset,
then choose the fixed class saving or a justified adaptive routing tree.
If the census is not available, do not impute it from candidate predictions,
a convenience sample, or an incorrect time join. With only fallible or
withheld truth, neither the above cost nor an apparently certified sign
applies. This is distinct from the project's [finite-frame randomized
grouped audit](https://github.com/20171806011/EM-FloatFormer/commit/d87b42f5f1729fdf68d88c9be38594a9b23c4cc9),
[crossed table margins/flows](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66),
[M8 row-lineage hypergraph auditing](https://github.com/20171806011/EM-FloatFormer/commit/3760e26a4a2ac02dc5e3e237687675eb4c7be62e)
and [Q15 clock eligibility](https://github.com/20171806011/EM-FloatFormer/commit/3eb3145627550526761a74ff52a2473af4ae64c0).
Here a purchased observation is a session's affirmative physical truth
on a matched ledger, and the independently known relational restriction
is a fixed positive-session count. Cost effects are synthetic, not a
substitute for obtaining independent event/window truth in the field.

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --version
lean --trust=0 -DwarningAsError=true PairedTruthAudit.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Independent exhaustive subset and adaptive-decision-tree oracles verify
small instances; a cardinality-indexed sum oracle also tests the fixed
cost theorem, and synthetic paths verify the scalable router and
adversary. Lean 4.19 checked 14 declarations: swap conjugation,
composition of universal decision invariance, invisibility of two
unaudited indices, weighted pivot monotonicity, gain/margin and reserve
arithmetic, and complete five-session fixed/adaptive fixtures. The
general exchange-sequence cost theorem, adversarial induction and
physical scope requirements are given as written proofs, not claimed
fully formalized. No `sorryAx`, acquisition, score from a real receiver,
private labels or hardware work.
