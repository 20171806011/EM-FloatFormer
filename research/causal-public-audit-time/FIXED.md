# Rigidity at the fixed-cut optimum

Let $0\le r\le T$ be an integer, $k=T-r$. The private source has at most $2^r$ positive atoms. The public launch pair and uniform index are as in [the model](MODEL.md). Expectations include the launch unless conditioned explicitly.

## 1. Sum of local constraints

Fix **any** reference policy $A$, common across the four worlds. Run it throughout. Let $b_t$ be the conditional action mean on its selected question, and $W_t$ the larger absolute counterfactual mean over both questions. For every $t$,
$$
 \mathbb E |b_t|\ \le\ \mathbb E W_t\ \le\ 4D_{\rm fixed}.
$$
For the second inequality keep the reference table up to this stage and ask the locally worse question in each world. The four-world identity gives the bound without changing the past path law.

Write $H_2$ for binary entropy in bits. Conditional on the launch and complete raw sign word, the actions are deterministic given the source. Future signs are independent of the source and past, and reference questions are determined by earlier observations. The chain rule and the two chords of binary entropy give
$$
 r\ \ge\ H(\text{source})\ \ge\ \sum_t\mathbb E H_2((1+b_t)/2)
 \ \ge\ T-\sum_t\mathbb E |b_t|\ \ge\ T-4T D_{\rm fixed}.
$$
Thus $D_{\rm fixed}\ge k/(4T)$. A matching construction follows.

## 2. What equality forces

Suppose the controller attains $D_{\rm fixed}=k/(4T)$. Every displayed inequality is then tight for **every** reference policy. The source is uniform on precisely $2^r$ points. Equality in the strict entropy chords means every positive visited node is either a fair action or a deterministic action. Furthermore $|b_t|=W_t$ almost surely. Applying this to both possible questions after the same reference past shows that the two questions have the same type. Call the types $F,D$. A node's type is a function of the public prefix, not a new hidden coin. Earlier questions and observed answers and signs may affect later types.

Every positive complete path has precisely $r$ fair nodes. Indeed for each fixed launch and sign word the action word has entropy $r$ and is an injective function of the $2^r$ atoms. Equality holds separately because each conditional entropy is at most $r$ and their average is $r$. Each $F$ halves the remaining uniform atoms, each $D$ leaves the positive fiber unchanged. At termination one atom remains. This argument works for arbitrary reference choices. [Rigidity.lean](Rigidity.lean) and [Cells.lean](Cells.lean) derive the local structure and terminal rule without introducing a random complete path.

Since $W_t$ is the indicator of a $D$ node, every fixed stage has probability $k/T$ of type $D$ under every reference table.

For each reference past policy the mean over the four worlds of the **expected greedy signed loss** at a specified time is $k/(2T)$. Each world separately has expected loss at most $2D_{\rm fixed}=k/(2T)$. Thus all four values agree, for every past policy. Fix one world and use its greedy table at **all** stages. At each time its own prefix is among the allowed reference policies; this one table attains all bounds simultaneously. Consequently
$$
 D_{\rm total}=T D_{\rm fixed}=k/4.
$$
This total equality in fact only needs source entropy at most $r$, not a support assumption. The exact count of fair nodes and the next argument use the support condition.

## 3. An audit with a public decision rule

Suppose $k,r>0$. Follow question zero to the first $D$. If either question would miss in the tested fixed world, audit that question now. If both would hit and some $F$ remains, wait and audit the next $F$. If both would hit and no $F$ remains, take the hit now.

The test is predictable. At the first $D$ the number of past fair nodes is known. It is less than $r$ exactly when at least one later $F$ must occur, even if future answers and signs are unknown. The test has not seen the current answer. Waiting can continue with question zero. No truth feedback is required.

Under the common reference law let $p$ be the probability that the type word is $F^rD^k$. This is the event of no remaining $F$ when the first $D$ is reached. It implies both that the first stage is fair and that the last stage is deterministic, hence
$$
 p\le \min(r/T,k/T).
$$
At the first $D$, exactly one of the four worlds matches both proposed actions. Averaged over globally fixed worlds, the test's hit probability is $1/4$ on the sorted event and $1/8$ otherwise. The first deterministic prefix and the event of no later fair opportunity have the same law in every world up to that decision. At least one fixed world therefore gives
$$
 D_{\rm audit}\ \ge\ 1/2-\{p/4+(1-p)/8\}
 \ \ge\ 1/4+\max(r,k)/(8T).
$$

The formal proof instead bounds the **sum over four worlds** of the worst signed loss by $2+\Pr(D_1)$ and $3-\Pr(D_T)$ from below, using the fixed-stage bias envelopes for endpoint terms. See [Sensitive.lean](Sensitive.lean) and [Trade.lean](Trade.lean).

## 4. Achieving the bound with precisely the charged bits

Use $T$ equally likely public labels. A marked stage is $D$; every unmarked stage is $F$, using the next fresh private fair bit as the action, regardless of question.

* If $k\le r$, assign $k$ labels to $F^rD^k$. On the other $r$ labels put $k$ marks in a cyclic interval in the first $r$ positions, using each offset once. The last $k$ slots are fair.
* If $k>r$, assign $r$ labels to $F^rD^k$. On the other $k$ labels mark the first $r$ slots and place $r$ fair slots in a cyclic interval within the last $k$ positions, using each offset once. The other positions are marked.

Every row and every time column has exactly $k$ marks. Sorted labels have probability $\min(r,k)/T$. Every other row has both types and a marked slot before a later fair one.

On a nonsorted row use the public orientation $O$ at every mark, answering $O_q$. At any individual mark the world-matched chance under the worst question is $1/4$ after averaging $O$. For a predictable audit, on the three unfavorable orientations choose a mismatching mark; on the matching orientation choose a fair stage. This gives hit probability $1/8$, and no rule can do better for the evaluator, since on the matching orientation every possible current hit probability is at least $1/2$.

On a sorted row ignore the launch orientation. Instead set $O'$ to the pair consisting of the **last fair action and its corresponding raw sign**. Repeat $O'_q$ at every mark. Conditional on any past just before that final fair action, the pair is independent uniform. A decision to audit on or before this action earns expected hit probability $1/2$. A decision to continue past it faces only deterministic slots; the pair is then public, and a worst question hits with probability $1/4$ after averaging it. Earlier adaptive waiting cannot select favorable realizations of the pair: the decision to pass the last fair opportunity was already made. The optimal audit hit probability on this row is exactly $1/4$.

At a specified cut the label-average deficit is $k/(4T)$, since each row's fair stages have zero deficit and its marked stages have deficit $1/4$. Averaging the two kinds of rows gives predictable deficit $3/8-\min(k,r)/(8T)$, meeting the lower bound. The controller uses $r$ paid fair actions on **every** execution. No extra orientation bit is charged, and the last fair action is not reused as a private coin: it becomes public after its own audit deadline.

At $r=0$, use constant public orientation; both single-stage deficits are $1/4$ and every fixed-cut optimizer has total deficit $T/4$. At $r=T$ every action can be fair, so all three deficits have optimum zero. With more than $T$ bits one can discard the surplus.

## Interpretation for composition

A single ex ante bound at every stage does not constrain the risk after publicly choosing *which* stage to inspect. Conversely the minimum total deficit and minimum one-audit deficit can have the same numerical value yet require different response laws. The composable object for a predictable auditor is a conditional continuation value, not a list of unconditional marginal scores. No distinction here relies on correction feedback or refreshing the hidden world.
