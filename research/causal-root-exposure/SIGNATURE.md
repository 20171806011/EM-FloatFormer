# The root-only exposure test

## 1. Contract

Fix a nonempty group $H$ of old histories assigned the same deterministic name. The old history $h$ was visible at the write and is lost afterwards. There is no prior over $H$. The benchmark may still use $h$. The controller knows the group and all calibrated kernels but cannot look up which member it was.

The public continuation is a finite tree. An internal node offers stop and finitely many labelled purchases $a$. Purchase $a$ produces a public receipt $o$ with conditional probabilities $q_{h,a,o}>0$, summing to one. Its child is indexed by $(a,o)$. A leaf only offers stop. The public path (including past actions) is remembered, so this is one **entrance** memory cut; no subsequent register constraint. Transition rows are calibrated for actually taking the action and may depend on the whole public path and $h$. Every action is available to all histories at that node. Positivity means a reached public branch remains possible under every member of the group.

At each node there is a conditional bit mean $p_h$ and a nonempty menu $V_h$ of allowed terminal witnesses. On stopping the controller outputs $d$ and $z\in V_h$. The expected Brier loss is

$$
(1-p_h)d^2+p_h(1-d)^2=R_h+(d-p_h)^2,\qquad R_h=p_h(1-p_h).
$$

Only the reached stop must be certified. Witnesses have no effect on prices, transitions or future choices. There is no free pre-stop feedback from the verifier. The general theorem allows a changing bit, for instance a new conditional bit at the next stage. Section 5 specializes to a fixed bit. The calibrated objects are assumptions, not outputs of a learning procedure.

After the write and before acting, a full **public schedule** $P$ of nonnegative fees is specified independently at every public node and action. The same $P$ is used across $H$. The evaluator starts only at the root. We ask

$$
\forall P\quad \exists\ \text{one public contingent policy }\pi_P\quad
\forall h\in H:\quad
\pi_P\text{ is valid and attains the informed minimum for }h.
$$

The loss is the expected sum of purchase fees plus the terminal Brier loss. There is **no** budget constraint on a realized path. The tariff range can be limited to $[0,1]$: at any node a purchase priced at least 1 is strictly worse than stopping with $R_h\le 1/4$ and a valid witness for the informed benchmark. Truncating higher prices at 1 does not change its optimal choices or any zero-regret policy on reached branches. We require one optimizer, not preservation of every optimizer at ties. For finite $H$ a hidden history-independent lottery over policies changes nothing here: admissibility and nonnegative regret imply a full-measure set of valid optimal realizations for each $h$; intersect them for that fixed schedule.

## 2. Scalar accounting

Suppress $h$ and the node when convenient. Denote the informed minimum by $R-F(P)$, the saving when all purchases are free by $U=F(0)$, and the cost rise relative to that free optimum by $D(P)=U-F(P)$. Write $P_{ao}$ for the child's schedule. For an action define its **raw** free saving and base disadvantage

$$
A_a=R-\sum_o q_{ao}(R_{ao}-U_{ao}),\qquad r_a=U-A_a.
$$

Dynamic programming with stop included gives

$$
\begin{aligned}
U&=\max(0,\max_a A_a),\\
F(P)&=\max\left(0,\max_a\{A_a-c_a-\sum_o q_{ao}D_{ao}(P_{ao})\}\right),\\
D(P)&=\min\left(U,\min_a\{r_a+c_a+\sum_o q_{ao}D_{ao}(P_{ao})\}\right).
\end{aligned}
$$

At a leaf $U=F=D=0$. In general $0\le D\le U\le R\le1/4$ and $r_a\ge0$. $A_a$ can be negative for changing bits. The optimality identities follow by minimizing the strictly proper terminal loss and then backward induction. With positive $q$, an optimal valid policy buying $a$ must have a valid optimal suffix on **every** receipt of $a$, since all conditional excesses are nonnegative. This argument does not require validity on other actions.

## 3. Pruned economic label and verification

In a recursive call let $b>0$ be a common cutoff and $w_h>0$ a history-dependent path weight. Initialize $b=1$ (a finite number strictly above any stop risk) and $w_h=1$. These are units of expected cost and probability, **not** a resource allotment or an additional signal to the agent. For a single history write

$$
\begin{aligned}
C(P)&=\min(b,wD(P)),& T&=\min(b,wU),\\
L_a(P)&=w r_a+w c_a+\sum_o w q_{ao}D_{ao}(P_{ao}),&
G_a&=[T-L_a(0)]_+ .
\end{aligned}
$$

Thus $C(P)=\min(T,\min_a L_a(P))$ and $0\le C\le T\le b$. $G_a$ is remaining room below the cheaper of the stop baseline and the ancestor cutoff after committing to $a$ with free continuation.

**Individual profile.** At this public node record:

1. $T$, and $w$ only if $T>0$;
2. $p$ only if $T<b$;
3. for each $a$, its $G_a$, and if $G_a>0$ the profiles of all children computed with
   $b'=G_a$, $w'=w q_{ao}$.

Use public action and receipt labels, not unordered multisets. Mark a stop obligation here exactly when $T<b$. A subtree with $G_a=0$ is not entered for that action. Labels are computed per individual; agreeing parent entries give the same next $b$ but not necessarily the same next $w$.

**Theorem 1.** A group works under the root-only contract iff its individual profiles agree and at every marked stop the histories admit one jointly valid witness, i.e. $\bigcap_{h\in H}V_h\ne\varnothing$ there. In particular neither equal clipped costs alone nor mere reachability is the test.

With no binding verification this equality is the coarsest lossless partition. With verification the minimum number of deterministic entrance names for a finite population is the minimum cover by pairs (one profile, one table of valid witnesses for its marked stops). Each such pair serves exactly those histories having the profile and accepting the table. An encoder induces this cover by the theorem. Conversely, choose any covering pair per history. The covered subsets still satisfy the criterion. Pairwise intersections of allowed witnesses need not suffice.

## 4. Proof by descent and assembly

For a subtree use the stronger auxiliary contract:

- $C_h(P)$ agrees across histories for every $P$.
- For every $P$ with this common quantity **strictly below** $b$, there is a common valid optimizer of the original, unclipped conditional problem at this node.

No optimization or witness is demanded at the cutoff in this auxiliary contract. It is not a new option to terminate without a witness in the actual problem.

**At the root these conditions are equivalent to the original requirement.** The strict test is automatic there. To see that agreement of $C$ is necessary, fix all descendant prices and isolate one action $a$ by quoting 1 to every competitor. Its nonnegative threshold before the local price is

$$
B_a(P)=[A_a-\sum_o q_{ao}D_{ao}(P_{ao})]_+ .
$$

If two histories had different thresholds, a fee strictly between them would force that action for one and stop for the other. Therefore the thresholds agree for every action and descendant schedule. With nonnegative local fees this fixes $F(P)=\max(0,\max_a(B_a(P)-c_a))$ and $U$, hence $D$ and $C$. For a leaf these quantities are zero. At equality of the two competing costs this argument imposes no strict decision.

**Necessity in a recursive call.** Quote 1 to all local actions. Informed stop is strictly required and $C=T$, so $T$ agrees. If $T<b$, strict scoring and validity force a common $p$ and witness. If $T>0$, compare any pair $h,k$ at a uniform fee $x$ on all local purchases, with free descendants. For both histories take
$0<x<\min(U_h,U_k,b/w_h,b/w_k)$; such a choice exists. Then $D=x$, $C=wx$. Equal responses identify the two weights. If $T=0$ no slope can be inferred here.

Isolate $a$ at price zero with descendants free. Then $C=T-G_a$, so every $G_a$ agrees. For $G_a>0$, $L_a(0)=T-G_a$ also agrees. Now vary **only one** child's schedule $Q$ at receipt $o$, keeping the action isolated at zero. The parent sees exactly

$$
C(\text{focused schedule})=
L_a(0)+\min(G_a,wq_{ao}D_{ao}(Q)).
$$

Consequently the child's clipped responses agree at $b'=G_a$, $w'_h=w_hq_{h,a,o}$. If that clipped response is strictly below $G_a$, the parent lies strictly below $T\le b$, so it has a common optimizer. It must buy $a$: the other purchases cost 1 and stopping is strictly worse. Its suffix is a common valid optimizer at the selected child. This is precisely the child contract. Induction gives all profile and verification conditions, with no demand at unused ties.

**Sufficiency.** Assume the profile conditions and the child contracts. For $G_a=0$ the bill cannot go below $T$. For $G_a>0$ we have $T>0$, so $w$ is recorded and agrees. The following formula uses only stored economic entries and the quoted prices:

$$
C(P)=\min\left(T,\min_{a:G_a>0}
  \left\{T-G_a+w c_a+\sum_o C_{ao}(P_{ao})\right\}\right).
$$

Indeed all child terms in the true bill are nonnegative. Replacing each by its clipping at $G_a$ either changes nothing or leaves the expression at least $T$; it cannot create a new strict improvement. This proves common clipped costs. More strongly, any purchase with bill strictly below $T$ for one member has identical **unclipped** bill for every member: every child contribution is then strictly below $G_a$, common by induction, and the base and price terms agree.

For $C<T$, choose any minimizing such action in a fixed public order. Since $C<b$, it is optimal for the actual, unclipped problem, simultaneously for all members. Each child has clipped response strictly below its cutoff and supplies a common valid suffix, so stitch them by receipt. For $C=T<b$ we have $T=wU$, $C=wD$, hence $F=0$; halt with the common forecast and witness. This includes ties. For $C=b$ no suffix is requested. At the true root $C<b$ always; starting there the compiler only invokes strict child calls. In particular it needs neither an oracle for $h$ nor an unverified witness on any reached stop. This proves the inductive equivalence and Theorem 1.

**Exactly which moves can be forced?** For one history, take a path of prescribed purchases and receipts followed by a last prescribed stop or purchase. Say it is forced if some schedule makes the prescribed move uniquely optimal at each indicated node, conditional on those receipts. Each indicated purchase must have $G_a>0$ and the indicated stop must satisfy $T<b$. To see this, start with $C<b$ at the root. A strict purchase gives $C<T$, so every child lies strictly below its next cutoff. At a stop $C=T$. Conversely, isolate the last prescribed purchase at zero with free descendants, or price every action at 1 for a marked stop. The result has $C<b$. Carry this schedule up via the one-child focus construction, making each ancestor purchase strictly optimal. This also works simultaneously on a group with the same profile. It forces the moves, not the random receipts themselves.

Thus the profile follows price-exposable **moves**, not just reachable nodes. Merely being on some optimal path, possibly through a tie, is too weak. Equally, restricting the old data fields to nodes on strict purchase paths can retain excess information: even at those nodes their stop forecast or a locally useful action may be invisible.

## 5. A fixed calibrated truth

Now impose the martingale condition, separately for every history and available action:

$$
p=\sum_o q_{ao}p_{ao}.
$$

This holds when the same bit is forecast throughout and experiments do not change it. Conversely on this finite tree the stated means and kernels can be realized with a fixed bit: draw it at the root with mean $p$, and for each action condition receipt probabilities on bit 1 and 0 as $q_{ao}p_{ao}/p$ and $q_{ao}(1-p_{ao})/(1-p)$ respectively. At a zero denominator that bit value is impossible at that node and may use any row. Positivity and the martingale identity give the required posterior at every feasible child.

Define the **all-node economic label** recursively: $p$; for each $a$, $[A_a]_+$; for each $o$ the probability $q_{ao}$ if $A_a>0$ and $U_{ao}>0$, and a blank otherwise; and **all** child labels. This is the old label with the forced-start permission. It determines every $U$. Here all $A_a$ are nonnegative.

**Theorem 2.** For a fixed calibrated bit a group works from the root iff:

1. The entire all-node economic label agrees.
2. The root requires a joint witness. Visit every child of each action with $A_a>0$ from a visited node, whether or not that node itself required a witness. At such a child require a joint witness exactly when
   $A_a>q_{ao}U_{ao}$.
   Skip all children of $A_a=0$.

The strict test is well-defined on an agreeing group: $q$ is needed only when $U_{ao}>0$ and $A_a>0$. If all witnesses are automatic or a common full table already exists, the economic memory requirement is unchanged by removing forced starts.

**Proof.** The variance identity is the key:
$$
A_a=\sum_o q_{ao}\left((p_{ao}-p)^2+U_{ao}\right).
$$

It follows by expanding the Bernoulli risks and using the martingale identity. Thus $q_{ao}U_{ao}\le A_a$. At equality $p_{ao}=p$ because $q_{ao}>0$. In particular if $A_a=0$, every child has its parent's forecast and zero free saving. The entire dormant subtree under it has this constant forecast, zero offers and no recorded probabilities, by induction.

At the root $wU\le b$. At any node satisfying this inequality we have $T=wU$ and $G_a=wA_a$. Therefore each visited child inherits $w'U_{ao}=wq_{ao}U_{ao}\le w A_a=b'$. The strict stop test at the child is exactly the inequality of part 2; at equality its forecast follows from the parent's, **not** its witness.

To recover the all-node label from equal pruned profiles, start with the exposed root forecast and proceed down. At each visited node, $T>0$ gives a common $w$ and thus common $U$ and $A_a=G_a/w$. If $T=0$ all offers are zero. At a live child, either its stop is exposed so its forecast is recorded, or equality propagates the common parent forecast. If its $U_{ao}>0$, then $T'>0$ identifies its weight; dividing by the already identified parent weight gives the common $q_{ao}$. A dormant edge has the constant economic subtree just proved. This establishes full equality, including nodes never forced.

Conversely equal all-node labels give equal $U$ and $A_a$ at every node. Starting with common weight 1, the active $q$ entries propagate equal weights wherever the child has positive free saving. Zero-saving children have $T=0$ and need no weight. Consequently the pruned profiles agree. The exact remaining verification obligations are those of part 2, so Theorem 1 completes the proof.

The distinction is substantive: calibration lets one **infer an unasked forecast** from the parent at a tight boundary. It supplies no new valid proof of a hidden old record.
