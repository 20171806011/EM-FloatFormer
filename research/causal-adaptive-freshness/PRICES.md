# Two questions and one optional private read

Use the [two-stage protocol](MODEL.md). Set $b=B_1$, $z=Z_1$. Both are independent fair bits before the second question, but $z$ is public. The second private bit is neutral about the world and the truths; $\Pr(B_2\ne b\mid B_1=b)=\rho$, where $0\le\rho\le1/2$. The purchase fee is $c\ge0$ in match units. The first bit is prepaid, with no additional charge in this objective.

Write $q$ for the first question, $a=f_q(b)$ for the first action, and $j=W(a,z)$ for the second question. The second decision may depend on $(q,b,z,j)$, thus also on $a$. It chooses one of the six moves
$$
\operatorname{skip}(x),\qquad \operatorname{buy}(x,y),\qquad x,y\in\{0,1\}.
$$
A purchase uses $x$ when $B_2=b$ and $y$ when $B_2\ne b$. For target-coordinate value $i$ the net expected second-stage payments are
$$
C_i(\operatorname{skip}(x))=\mathbf1\{x=i\},\quad
C_i(\operatorname{buy}(x,y))=(1-\rho)\mathbf1\{x=i\}+\rho\mathbf1\{y=i\}-c.
$$
A buy with identical outputs is weakly dominated by skipping with that output. For the remaining moves, oriented toward $x$, the high and low payments (at $i=x$ and $i\ne x$) are
$$
(H_0,L_0)=(1,0),\qquad(H_1,L_1)=(1-\rho-c,\rho-c).
$$
The index $u=1$ denotes buying and flipping the response on the rare outcome. Always $L_u\le H_u$, even at large fees. The worst-case guarantee for a single move against an unknown coordinate is $G=\max(0,\rho-c)$.

## 1. Precommitted optimum

For fixed questions and a uniform average over the four worlds, the first match has mean $1/2$. At the second step each move's two payments sum to at most one, and the observation law does not reveal a world coordinate. The sum is at most one on average and hence in some fixed world. Conversely using $b$ twice, never buying, gives expectation one in every fixed world for every precommitted pair of questions. Thus the optimum is **one**.

## 2. Public-adaptive optimum

For the upper bound it suffices to use $q=0$. The first map on two points is constant or bijective.

**Constant.** Pick $h(0)$ opposite the first action and ask question one next. The first score is zero. Averaging the two choices of $h(1)$ bounds the second by $1/2$ on average, since the same decision law is used for both values. The total guarantee is at most $1/2$. No inference of $b$ from a constant action is used.

**Bijection.** The first expected hit is $1/2$ in every world. The action publicly reveals $b$ from the known program. At each $(b,z)$ there are two possible second moves $m,n$, one for each announced question. In a fixed world $(i,j)$ the selector can force the smaller of $C_i(m)$ and $C_j(n)$ by a table indexed only by $(a,z)$. This compares *conditional expected* payments before any optional receipt is read. The selector does not see $B_2$. The table can be different for different fixed worlds, but the chosen world stays fixed over the entire tree.

Average that minimum over all four worlds, still at a fixed $(b,z)$. The orientations of the two moves just permute the four terms. After dropping dominated buys the average is
$$
F_{uv}=\tfrac14\left(\min(H_u,H_v)+\min(H_u,L_v)+
\min(L_u,H_v)+\min(L_u,L_v)\right).
$$
For identical purchase statuses $F_{uu}=(H_u+3L_u)/4$. Thus
$$
F_{00}=1/4,\qquad F_{11}=1/4+\rho/2-c.
$$
With only one purchase, bound the two terms facing skip-payment one by the corresponding purchased payments and the two facing skip-payment zero by zero. This gives $F_{01}=F_{10}\le(1-2c)/4\le1/4$. The bound allows negative payments and does not presume buying decisions are constant across questions, signs, or private points. Interchanging two finite averages over $(b,z)$ and $(i,j)$ gives the total upper bound
$$
A=3/4+\max(0,\rho/2-c).
$$

**Matching strategy.** First play $b$. For a second question zero orient the response toward $b$; for a second question one orient it toward $z$. Use the same purchase status $u$ everywhere: buy if $c<\rho/2$, skip otherwise. The rule works for either first question. For each fixed world the two orientations range uniformly over all four pairs. Every selector yields at least the average of the branchwise minima, now exactly $F_{uu}$. The strategy therefore attains $A$. This argument averages the four orientations *before* the selector's question is observed; it does not assert conditional independence given that selected question.

## 3. Prefix protection and the joint region

A controller has guarantee $g$ if:

* for every first question and world its expected first hit is at least $g$;
* for every positive-probability first public record $(q,a,z)$, every possible second question and every world, its conditional expected net second payment is at least $g$.

This is a conditional mean before the optional purchase, not a pathwise lower bound after the realized private outcome, and not a guarantee on the expected sum remaining. Under a first-action collision one must average over all private points in the fiber. Equivalently, for every record and $j$, require
$$
g\,\mathbb E_b[\mathbf1\{f_q(b)=a\}]
\le \mathbb E_b[\mathbf1\{f_q(b)=a\}\,C_{h(j)}(m(q,b,z,j))].
$$
The sign's common probability has canceled. Impossible prefixes impose $0\le0$.

A positive guarantee forces both first maps to be bijections; otherwise some first-stage score is zero. Now every visible first action identifies $b$. At **each** second move the coordinate opposite the orientation must still earn at least $g$. A skip cannot do this, and neither can buying with identical outputs. Hence for $g>0$ every branch at both questions must use a genuine buy, and $g\le\rho-c$. Conversely, taking this buy everywhere secures $\rho-c$ whenever positive, while always skipping secures zero. The first hit probability $1/2$ is no constraint since $G\le1/2$.

The same argument fixes the entire joint region. A **single** program guarantees net total at least $x$ and prefix protection at least $g$ if and only if
$$
g\le G,\qquad
x\le
\begin{cases}
A,&g\le0,\\
3/4+\rho/2-c,&g>0 .
\end{cases}
$$
Necessity at positive $g$ uses the preceding four-world bound with $u=v=1$ at every prefix. For sufficiency the two-orientation strategy buys everywhere for $g>0$ and uses the total-optimal status for $g\le0$. In the latter case it never has negative worst conditional mean. The jump $c-\rho/2$ for $\rho/2<c<\rho$ is the cost of demanding even arbitrarily small strictly positive protection. At $c=\rho/2$ there is no jump, and at $c=\rho$ no positive protection is feasible.

## 4. Forgetting the first public sign

Keep the first sensor and report, but make the first raw sign and any memory of it unavailable for the second move and question. The selector now uses just $a$, and the controller uses $(q,b,j)$. The optimum becomes
$$
A_{\rm forgotten}=1/2+G.
$$

The constant case remains bounded by $1/2$. For a split first action at $q=0$, select a **single** world by setting $h(b)$ opposite the orientation of the second move at private bit $b$ and second question $b$, for each $b=0,1$. Use the public first-action inverse as the next question, so that $j=b$. Both second moves then earn at most $G$. This construction works only because the orientations cannot vary with the first sign. First playing $b$ and then using a move with low value $G$ everywhere attains the bound.

Public randomness therefore has two distinct effects. It allows a known orientation table to range over more pairs before the world is scored, yet it cannot hide any uncertainty from a selector conditioning on that very table. The private-bit cost in [Theorem 2](FRESHNESS.md) is not the count of all random-looking symbols on the transcript.
