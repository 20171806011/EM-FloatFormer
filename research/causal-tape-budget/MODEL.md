# The precise experiment

## Old memory and new randomization

Let $S$ be a nonempty block of $s$ old histories in a fixed ambient population of size $n$. The encoder knows the history at its single write and retains **only** a deterministic name. No saved tape, action log, old side information, clock, or seed correlated with the true history is available. The name identifies $S$, not its member. Public downstream prices and the new receipts, the controller's own actions and any live private random state can be used after writing. Here the charged resources are the old names and a separately specified bound on the source of randomization. Real-valued calculation, exact probabilities, tables and working space are not part of the old-name count.

A complete list of nonnegative fees is posted after the write, before acting. A deterministic plan chooses whether to pay the root fee and, contingent on each possible first receipt, whether to stop or which second sensor to buy. It specifies a forecast at each stop or terminal. Loss $J_i$ for member $i$ is expected squared error on an unchanged binary truth $Y$ plus the fees actually incurred. Stopping needs no proof. For a specified randomization class $\mathcal P$ the diameter is
$$
D_{\mathcal P}(S)
=\sup_{c\ge0}\ \min_{\pi\in\mathcal P(c)}\
\max_{i\in S}\left[J_i(\pi,c)-\min_{\pi_i} J_i(\pi_i,c)\right].
$$
The informed comparator $\pi_i$ knows $i$. The common plan or lottery may know $S$ and $c$, not $i$. The expectation over physical noise and the private draw is inside the maximum over members. This is neither a simultaneous realized-tape guarantee nor a prior-averaged loss. The minimum is attained for fixed finite constraints here: clip forecasts to $[0,1]$, enumerate finitely many purchase patterns and optimize continuous objectives over compact forecast and probability tables. Arbitrary random laws need no more than finitely many deterministic patterns after averaging reports within each pattern.

- **Support $K$:** one lottery of at most $K$ complete contingent plans, with both plans and probabilities allowed to depend on prices. It need not be executable with finitely many fair bits.
- **Uniform $K$:** one uniform draw from $K$ values, each mapped to a plan. Mapping several values to the same plan is allowed. For $K=2^r$ this is exactly at most $r$ fair private bits per path: pad any unused bits and regard one $r$-bit tape as fixing the whole contingent plan. An adaptive reader may reuse the same unseen suffix in counterfactual branches. There are not $r$ new bits at every node.
- **Finite catalogue:** one of finitely many probability vectors is selected deterministically from prices and the name. Their masses are fixed before prices, but the map of each atom to a plan can be recomputed. Zero-pad unequal lengths. A randomized choice among vectors would itself need counting.

The history is fixed independently of all downstream coins. No extra seed shared with the writer is assumed. For all three resources a finite controller tape may supply entrance, action and reporting choices, and the controller may remember its sampled index throughout. This is why support is defined on **whole plans**, not per-branch lists. When we construct a deferred lottery below, the two branch rules are explicitly paired into whole plans.

## Switched sensors

Under each member, $Y$ is fair. Entrance costs $c_0$ and gives one fair bit $R$ independent of the member and truth. The second menu is inaccessible before entrance. Each action $a=(j,b)$, $j$ an ambient label and $b\in\{0,1\}$, costs $c_{R,a}$ at its reached branch. It is informative for exactly the members in
$$
A_{R,(j,b)}=\begin{cases}
\{j\},&R=b,\\
\{1,\ldots,n\}\setminus\{j\},&R\ne b .
\end{cases}
$$
With $0<u<1/2$, it returns a binary sign $Z$ with
$$
\Pr(Z=z\mid Y,i,R,a)=\tfrac12+z(2Y-1)u\,\mathbf1_{\{i\in A_{R,a}\}} .
$$
All atoms are positive. The tag is marginally fair in each member. Its posterior for $Y=1$ is $1/2+zu$ on a match and $1/2$ otherwise. The menu has $2n$ actions even on a proper subgroup. Every fixed second action has ex ante free informed saving $U/2$, $U=u^2$, if the gate bit is observed but not used to choose it. The informed adaptive agent can save $U$. The remaining proofs only require an exclusive matching action for every member on each branch, with all informative actions using the same posterior direction and strength and all other actions uninformative.

## Normalized savings and a charge identity

In all proof pages divide fees, regrets and savings $1/4-J$ by $U$. Use $c$ for the normalized entrance price. The optimal saving without the next read is zero before either purchase. A report $1/2+Zux$ saves $2x-x^2$ on a match and $-x^2$ otherwise, before fees. The formulas are valid for real $x$; clipping the actual forecast can only improve any loss. For lower bounds independent real forecasts on the two tags are allowed.

Write $d_{ir}$ for the cheapest informative price for $i$ on branch $r$. The normalized informed option values are
$$
V_{ir}=[1-d_{ir}]_+,\qquad
W_i=[(V_{i0}+V_{i1})/2-c]_+ .
$$
An informed agent can attain $W_i$ by stopping at zero, otherwise buying a cheapest match where the local value is positive and reporting the posterior. Its normalized regret comparison against a common strategy of savings $G_i$ is $W_i-G_i$.

For later use, when a branch is assigned to serve member $i$ with amplitude $x_i\ge0$, buy a cheapest match if $d_{ir}<1$ and otherwise stop. The branch saving on true member $h$, including one entrance charge, is at least
$$
2x_i\mathbf1_{\{h=i\}}-x_i^2-e_{ir},\qquad
e_{ir}=c+\min(1,d_{ir}).
$$
If it stops, $2x_i-x_i^2\le1$ validates the inequality. If $W_i>0$, then $(e_{i0}+e_{i1})/2=1-W_i$. When $W_i=0$, a whole plan assigned only to $i$ can instead stop at the root, satisfying the same bound with both $e_{ir}=1$. When sharing a paid entrance with another assignment, a branch assigned to such an $i$ must pay $c$ even if it stops. We may then use $e_{ir}=1$ only when $c\le(1-x_i)^2$, as checked in each application.

## Cell orientation and compensation

Suppose a plan atom of probability $w$ assigns one branch to member $i$ and the other to $j$ (possibly the same). Between the two orientations choose the one with lower total $e$ charge. Its expected normalized charge bound, including the root once, is at most
$$
\frac w2[(1-W_i)+(1-W_j)]
$$
by averaging the two orientations. The assignment masses $q_i$ are the total probabilities of the assigned branch cells, each contributing $w/2$. The gate is fair under every history. As a result the common saving on member $h$ is at least
$$
G_h\ \ge\ \sum_i q_i(W_i-1-x_i^2)+2q_hx_h. \tag{1}
$$
No actual read from the other branch is taken. If a plan atom serves the same member on both branches it can simply use the informed purchase pattern, shrinking its reports to amplitude $x_i$, and stop initially when $W_i=0$.

Choose a real level $t$ and probabilities
$$
p_i=\sqrt{(W_i-t)_+/2},\qquad \sum_i p_i=1. \tag{2}
$$
The sum is continuous and ranges from at least 1 to 0 between $t=-2$ and $t=1$. The level may be negative. Always $W_i\le t+2p_i^2$ with equality if $p_i>0$. If $q$ is a probability vector never positive outside the positive $p$'s, set
$$
x_i=p_i^2/q_i\quad(q_i>0),\qquad x_i=0\quad(q_i=0).
$$
From (1), for any $h$,
$$
W_h-G_h\ \le\ 1-\sum_{i:q_i>0}q_i(2p_i^2-x_i^2)
              +2\max_{i:q_i=0}p_i^2. \tag{3}
$$
An empty maximum is zero. If $q=p$, the improvement over one is at least $\sum_i p_i^3\ge1/s^2$ by convexity. This gives a self-contained unrestricted upper bound by assigning one complete plan to each positive $p_i$. The matching lower bound is the [free private-key test](TAPE.md#1-free-private-keys).
