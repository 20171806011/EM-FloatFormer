# R151｜规划也可能错：先做粗测，再花一次机会质疑当前最可信的解释
## Unknown action law and budgets
There are two possible fixed laws θ∈{0,1}, unknown to the controller and
unchanged across scoped qualification and deployment. A production action i
either succeeds (i=θ, reveals exactly the requested payload bit) or returns an
explicit unavailable flag (i≠θ, no payload). This is a stipulated finite
interface, not a claim of an existing mode of any receiver. Payload X is a
vector of m iid fair bits, independent of law, validation, and requested
coordinate J uniform on [m]. Before the payload archive is sealed choose
at most two independent matched validation experiments; each costs ONE
report and ONE separately priced true label on its own qualification root.
No trial peek then optional unmetered true label. Each experiment type and
target are chosen before its new root is acquired. Goal is worst-θ expected
0-1 output error, averaged over payload, request, trial randomness and
controller's independent coins. Payload archive has B bits, frozen before
the single paid deployment action; no original rewind, second production
plan, or truth on miss. Actions can be chosen after J and reading archive.
Validation history is metadata independent of payload, and storing it, the
action target and truth tickets is an explicit separate resource.

A trial produces a uniform trusted sign T and an unsigned-looking report
Y=T xor L, where L is the calibrated comparator only recoverable from the
actual matched trusted label. T is independent of L, so Y alone is fair
for **every** trial type and θ; unmatched fresh reports, or parity with a
label from a disjoint independent pool, have no qualifying information.
The legal paid types:
* Rough S: L names θ with probability β∈(1/2,1).
* Challenge V_t (t∈{0,1}): L=1 with probability a∈(0,1) under θ=t and
  probability 0 otherwise. A hit certifies that tested law, a miss is
  negative likelihood evidence rather than certainty.

These conditional laws, trusted labels and independence are assumptions
that would need external validation in an application. If the channel
law itself is not from the known menu, this protocol does not magically
certify it. The unknown here is which of two action/outcome laws applies,
not which parameter to refit after the outcomes.

## Exact two-audit structural rule and adaptivity gap
Under equal prior on θ, maintain the two posterior masses. Suppose current
more likely mass p and less likely mass 1−p. Targeting the **less**
likely hypothesis with V has remaining error (1−p)(1−a): a witness proves
it, a miss makes the more likely hypothesis still more likely. Targeting
the more likely hypothesis leaves error min(p(1−a),1−p), which cannot be
lower. Thus a conclusive test, when selected, should **challenge** the
current explanation, not spend the same strongest evidence on confirming it.

After initial S, a second S leaves average β-accuracy unchanged (one-one
ties); best follow-up is V targeted opposite the reported law.
Risk (1−β)(1−a). Initial V_t: on witness stop now certified;
on miss if the next test is V, the best targets t again, yielding total
risk (1−a)²/2. If next test is S its total risk is
    ½[(1−β)(1−a) + min{β(1−a),1−β}],
which is at least the S-then-adaptive-V risk. Thus optimum for cap two:
    Q_ad = min{(1−β)(1−a), (1−a)²/2}.
For any fixed schedule of types **and challenge targets**, one rough plus
one V has the mixed formula above by commutativity of independent evidence;
with two challenges same target beats splitting them ((1−a)²/2 vs
(1−a)/2), and two S give 1−β. Hence
    Q_fixed = min{1−β, (1−a)²/2,
                  ½[(1−β)(1−a)+min{β(1−a),1−β}]}.
Each equal-prior optimum can be symmetrized by one independent fair
label-permutation bit to make errors equal in θ and achieve minimax; lower
holds for any robust rule because worst law ≥ prior average. S-then-challenge
is already symmetric. If randomization is forbidden, labels/initial target
constraints can raise deterministic minimax and these formulas are not
that metric. Even the fixed baseline here may randomize, and may stop after
a witness; it just cannot change a subsequent target based on newly seen
evidence. For β>(1+a)/2 the adaptive plan strictly improves every such fixed
mixture; at β≤(1+a)/2 a fixed repeated challenge already attains optimum.
At β=.8,a=.5, exact adaptive .1 vs fixed .125; the fitted heuristic
“follow rough and validate its likely winner” yields .2, because confirmatory
evidence with a miss does not switch the eventual decision here.
This is a new nontrivial planning boundary on where adaptive validation matters,
not a claim arbitrary fitted estimators fail or that unlimited horizons have
this exact optimal policy.

### Exact retention multiplier, including arbitrary archive codes
For m fair bits define D_m(B) as best mean Hamming risk with one of at most
2^B symbols and no side data, i.e. nearest reconstruction-vector
quantization. In either qualification contract (adaptive or fixed), at
hard cap B the exact robust deployment risk is
    Risk(B)=Q·D_m(B).
Proof: give equal prior on θ, and condition on qualification transcript,
all independent controller coins and J. Payload X remains fair independent
of θ. Even conditioned on M,J and any chosen action i, failure reveals
only which law applied and does not change the posterior about the payload;
action is a function of observed M,J,transcript, its independent coins.
The chance of failure is at least the current smaller law mass, for
every M,J and for any policy with payload-dependent action choice.
Multiplying this by conditional optimal backup miss probability and
averaging over M,J gives at least the current law error mass times
D_m(B). Average over validation: the best overall average lower is
Q·D_m(B), without assuming the backup was fixed a priori.
Attainment: use an optimal finite backup code, choose MAP law per
transcript, on hit return the actual bit, on miss decode backup. The
minimax-symmetric qualification decision makes this risk equal under
both laws; combined choice depends on no hidden payload after seal.
Independent side coins given to decoder cannot worsen a lower bound;
there is no extra payload information in the experiment/seed record.

At m=4 the exact D_m(B) for B=0…4 are
    1/2, 5/16, 3/16, 1/8, 0
by finite Hamming covering-cost enumeration (not a random asymptotic
code run). At .8/.5 the B=1 adaptive error is 1/32 vs 5/128 fixed;
e.g. a requirement .035 makes two-stage challenge with one retained bit
sufficient but rules out every fixed plan with one. A fixed plan can instead
buy the extra backup bit (risk 3/128). This scoped resource exchange
quantifies deciding **which validation to buy** and whether to retain
fallback, not equating validation tokens with storage. At B=0 with no
qualifying truth, minimax failure .5 and risk .25; assuming one fixed law
and committing to its action gives worst failure 1 and risk .5.

## Falsifiers and accounting
Both the rough accuracy β and the one-sided witness specificity matter.
Unmatched signed truth can turn a supposedly conclusive witness into a
fabricated one; the comparator must reject unverified root identity rather
than infer confidence by a marginal. A held-out independent same-law audit
can check witness specificity and conditional score and ticket provenance.
If law is allowed to redraw independently **after validation**, all
qualification histories preserve their old law and tell nothing about the
new deployment branch; no evidence-based action beats minimax guessing.
If a failed action is *silent corruption*, changes the data or can return
additional evidence on a miss, the backup factor above need not hold.
Selecting paid labels after seeing reports, using unknown trial correlations,
or data-dependent eligible payload trials also exceed the proof. Clocked
horizon two uses tiny posterior/experiment status storage; exact report and
truth counts, installed conditional likelihoods, seed/public permutation
and addressed production query are additional fields. No claim that mean
errors guarantee every realized payload query, and no measurement of physical
I/Q, native model, training, hardware, energy or external actions.

Replay `python3 audit.py | cmp - audit.json`: enumerate all fixed two-test
programs and exact posterior decision recursion under rational laws,
unsigned marginal checks, and all four-bit backup codebooks by size.
