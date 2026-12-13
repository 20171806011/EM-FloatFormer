# A common optimal number, two different policies

Use the [public-launch game](MODEL.md). This section optimizes the distribution on **at most $K$ private points**, not every fixed law on that support.

## 1. A scalar charge lower-bounds both deficits

Condition on launch $U=u$. Follow the reference table asking zero throughout and stop predictably to maximize $\mathbb E|b_0|$. Write $C_u$ for this charge. It is at most the unrestricted bias envelope for one audit, so the four-world bound gives
$$
  4D_{\rm audit}\ \ge\ \mathbb E_U C_U.
$$

The same lower bound holds for $4D_{\rm total}$ for another reason. Compile two tables that both ask zero until that same stopping decision. At the stopping stage, the first asks zero iff $b_0>0$, the second asks zero iff $b_0<0$. Both ask one forever after. They have the same law up to the decision, not necessarily afterwards. Write $S_0$ for the expected sum of actions on questions about coordinate zero. The difference of the two $S_0$ values is exactly $\mathbb E_U C_U$. Each $S_0$ is the mean of the signed hit-minus-miss totals in the two fixed worlds $(+,+)$ and $(+,-)$. Its absolute value is bounded by $2D_{\rm total}$ by also using their complements. Hence
$$
  4D_{\rm total}\ \ge\ \mathbb E_U C_U.
$$

The tables may depend on the observed launch, never the private point. This is worst expected loss, not worst loss conditional on a realized launch.

## 2. Exact weighted-support recursion

Let $f_t(K)$ be the least reference charge for $t$ stages with freely chosen weights on at most $K\ge1$ atoms. Set $f_0(K)=0$, $f_t(1)=1$ for $t>0$. For $t>0,K\ge2$,
$$
 \boxed{f_t(K)=\min_{1\le i<K}\phi(f_{t-1}(i),f_{t-1}(K-i)),
 \qquad \phi(u,v)=\frac{u+v}{2+|v-u|}.}
$$

The two root action masses are $p,1-p$ and the child support capacities can be taken as $i,K-i$. With both masses positive, any unused capacity can be assigned to either child. With only one action possible, stopping now gives charge one and cannot beat the displayed minimum. The sign is revealed after this split: each sign-specific continuation for a given action has the same conditional source law. Induction gives a lower bound
$$
 \max\{|2p-1|,\; pu+(1-p)v\},\qquad u=f_{t-1}(i),\quad v=f_{t-1}(K-i).
$$
When $u\le v$ and the maximum is $z$, add $(v-u)(2p-1)\le(v-u)z$ to twice the continuation bound. This gives $u+v\le(2+v-u)z$. Swapping actions covers the other case. See [Capacity.lean](Capacity.lean).

For attainment choose a minimizing split, calling the cheaper child positive. Take
$$
 p=\frac{1+v}{2+v-u}.
$$
Then $1/2\le p\le1$ and $2p-1=pu+(1-p)v=\phi(u,v)$. Combine the two child sources on disjoint atoms, scaling by $p,1-p$, and use the same child program for both raw signs. Omit zero-mass atoms. For $K=1$ always answer positive. This gives a private sign word $X_1,\ldots,X_T$ whose conditional means
$$
 B_t=\mathbb E[X_t\mid X_1,\ldots,X_{t-1}]
$$
are nonnegative and satisfy $\mathbb E[B_{t+1}\mid X_{<t}]=B_t$ for $t<T$. In particular $B_1=f_T(K)$. For $T=1$ no next-mean condition is needed. [Word.lean](Word.lean) constructs the witness, counting only one live branch if $p=1$.

The weights are rational by induction, not necessarily dyadic. Sample one leaf at time zero and read its word. No additional private branch randomizer is required.

For $1\le K\le T$ one has $f_T(K)=1$: a nondeterministic split strictly reduces positive support on each path, so the first deterministic action is publicly detectable. For $K>T$, splitting into $1,K-1$ gives $f_T(K)<1$ by induction. The recursion gives $f_T(K)=0$ exactly for $K\ge2^T$.

## 3. Single-audit optimum: keep the orientation

Use a public independent pair $O$. Answer $a_t=O_{q_t}X_t$. Earlier $X_j$ are recoverable from the public record. Only those symbols, the launch and the independent raw signs can affect a query or audit decision. Thus the conditional mean of $X_t$ remains $B_t$. Put $d_i=h_i O_i$. At any predictable audit,
$$
  \mathbb E[h_{q_\tau}a_\tau\mid h,O]\ \ge\
  \min(d_0,d_1)\,\mathbb E[B_\tau\mid h,O]
  =\min(d_0,d_1)f_T(K).
$$
The last equality follows by summing the conditional increments multiplied by the public indicators of continuing beyond each stage. It holds even when the audit decision depends on past signs and questions. For every globally fixed $h$ the orientation average of the minimum is $-1/2$. This proves $D_{\rm audit}=f_T(K)/4$. Always asking a coordinate minimizing $d_i$ also shows that this policy has $D_{\rm fixed}=f_T(K)/4$ and $D_{\rm total}=T f_T(K)/4$.

## 4. Cumulative optimum: alternate within each coordinate

Let $N_{t-1}(i)$ count earlier questions about $i$. Answer
$$
 a_t=(-1)^{N_{t-1}(q_t)}O_{q_t}X_t .
$$
Inversion of earlier symbols remains public. The mean identity implies $B_t=\mathbb E[X_T\mid\text{public past}]$. Each multiplier $d_{q_t}(-1)^{N_{t-1}(q_t)}$ is chosen before $X_t$. In the expected signed sum replace each $X_t$ by $X_T$, then replace the common $X_T$ by $B_T$, since all multipliers are fixed before the last action.

The multiplier sum telescopes to the sum of $d_i$ over coordinates asked an odd number of times. It is bounded below by $\min(d_0,d_1)$ for odd $T$, and by $\min(0,d_0+d_1)$ for even $T$. Either floor averages to $-1/2$ over $O$. Since $B_T\ge0$ and its expectation **conditional on each orientation** is $f_T(K)$, the signed total is at least $-f_T(K)/2$. Thus $D_{\rm total}=f_T(K)/4$. [Compose.lean](Compose.lean) proves both policy inequalities directly by induction against arbitrary observation-dependent question and audit trees.

For $T\ge2$ the second stage already realizes deficit $f_T(K)/2$ for this alternating policy: if a coordinate is initially unfavorable ask the other one first and then that coordinate, otherwise repeat. No predictable choice can do worse since $\mathbb E B_\tau=f_T(K)$. Both its fixed and predictable deficits are therefore $f_T(K)/2$. This comparison is about the explicit policies, not a claim that joint attainment is impossible for every $K$.

## 5. Hard-bit control

For $m$ equally likely atoms, the least **unnormalized reference charge** is
$$
 c(0,m)=0,\qquad
 c(t,m)=\min_{0\le i\le m}\max\{|2i-m|,\ c(t-1,i)+c(t-1,m-i)\}.
$$
Each labeled action fiber inherits equiprobable atoms. The two sign-specific subtrees can each attain the same optimal continuation. Consequently $c(T,m)/(4m)$ lower-bounds both deficits for this source law. This argument does not require a general hard-bit attainment claim.

For $T=4,m=8$, $c=4$ and $f_4(8)=2/5$. The [explicit eight-word source](EXACT.json) uses seven atoms of mass $1/10$ and one of mass $3/10$. Thus the weighted optimum $1/10$ is strictly smaller than the hard three-bit lower bound $1/8$. Public labels cannot silently sample that private source: conditional on each launch one still has just a uniform eight-point tape in the hard model.
