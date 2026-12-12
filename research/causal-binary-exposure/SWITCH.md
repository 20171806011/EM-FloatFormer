# The switched binary menu

## 1. Exact contract and law

A history $h$ is known at a single deterministic write; the agent retains only its name. Fix a nonempty set $S$ of $s$ histories sharing that name within an ambient population of $n$ histories. No old side data, correlated seed or record can be recovered. Later public receipts and the agent's own actions are remembered. The full nonnegative price list $c$ is announced after writing. Forecasts and purchasing decisions can depend on it. There is no proof constraint. Denote expected Brier loss on the same unchanged binary truth plus fees paid by $J_h(\pi,c)$. The diameter is
$$
D(S)=\sup_{c}\min_{\pi}\max_{h\in S}
       [J_h(\pi,c)-\min_{\pi_h}J_h(\pi_h,c)] .
$$
The informed policy $\pi_h$ knows $h$. The common policy $\pi$ is either a deterministic contingent plan or a lottery over plans chosen without knowing $h$. Nature chooses the history independently of the controller's coins, not after seeing their realization. All controller randomization can be sampled as one tape before sensing; the controller retains its own sampled plan while executing. This is not free access to the old history or a randomized write. The loss is averaged over that tape and the physical observations **before** taking the worst history. A tolerance is inclusive, and the common policy may depend on the price list but not on which member of $S$ is present.

Given any old history, $Y$ is fair. At the root one may stop or pay $c_0$ for a fair bit $r$ independent of both history and truth. At the resulting branch one may stop or pay $c_{r,a}$ for one action $a=(j,b)$, where $j$ is an ambient history label and $b$ a bit. This action gives a binary sign $Z\in\{-1,1\}$. Define its informative set
$$
A_{r,(j,b)}=
\begin{cases}
\{j\}, & r=b,\\
\{1,\ldots,n\}\setminus\{j\}, & r\ne b .
\end{cases}
$$
Fix $0<u<1/2$, $U=u^2$. The physical conditional law is
$$
\Pr(Z=z\mid Y,h,r,a)=\frac12+z(2Y-1)u\,\mathbf1_{\{h\in A_{r,a}\}} .
$$
The tag is marginally fair in **every** member, and the posterior centered at $1/2$ is $zu$ on an informative member, 0 otherwise. All tag-bit atoms are strictly positive. Neither $Y$ nor a missing-knowledge flag is supplied. For a fixed action chosen before $r$, exactly one branch is informative for each $h$. Even retaining $r$, its informed free saving averaged over $r$ is $U/2$. The informed adaptive controller selects $(h,r)$ and gets $U$ at zero prices. Thus the switch is useful even though the first bit does not predict the truth by itself.

Importantly, the second menu is available **only after paying for the first bit**. We compare actual posted fees on the reached path, not a fictitious purchase of every candidate. Within a subgroup the physical action alphabet is still the same $2n$ actions.

## 2. Savings benchmark and planned reads

It is convenient to use savings $1/4-J$, relative to immediate forecast $1/2$. A centered report $d$ against centered posterior $p$ has expected squared loss $1/4-p^2+(d-p)^2$. Thus on informative actions reporting $1/2+Zxu$ saves $(2x-x^2)U$ before fees. On uninformative actions it saves $-x^2U$. On either branch with no final read the optimal saving is zero.

Let $c_{h,r}$ be the cheapest price of an action informative for $h$ at $r$; one always exists. With $[x]_+=\max(0,x)$ the informed option values are
$$
V_{h,r}=[U-c_{h,r}]_+,\qquad
W_h=[(V_{h,0}+V_{h,1})/2-c_0]_+ .
$$
Use a deterministic minimizing action and stop on ties to zero. Let $z_h\in\{0,1/2,1\}$ be the probability this informed plan actually takes the second read, including the root stop. Its expected fees are $C_h=z_h U-W_h$. In particular $0\le W_h\le z_h U$. A plan designed for $h$ incurs the same fees and read probability on **every** true member, since the first-bit law is common. Use this plan's choices, but shrink its final report to $1/2+Zxu$ with $x\ge0$. On true member $i$ the resulting net saving is at least
$$
W_h+z_h U(2x\mathbf1_{\{h=i\}}-1-x^2).
$$
Other members may also benefit from that action, so this is a lower bound, not an identity for them. At $x=1$ and $i=h$ it attains the informed benchmark.

## 3. An explicit randomized policy for arbitrary prices

Take $s\ge2$. Set $a_h=z_h U$. For a nonnegative threshold $t$ define
$$
p_h(t)=
\begin{cases}
\sqrt{(W_h-t)_+/(2a_h)},&a_h>0,\\
0,&a_h=0 .
\end{cases}
$$
If the sum at 0 is at most 1, take $t=0$. Otherwise take a $t\in[0,U]$ making the sum 1, which exists by continuity since the sum at $U$ is zero. Write $p_h=p_h(t)$. In either case
$$
\sum_h p_h\le1,\qquad t\sum_h p_h=t,\qquad
W_h-2a_hp_h^2\le t
$$
with equality in the last relation whenever $p_h>0$.

**Execution:** choose plan $h$ with probability $p_h$, independently of the old member, and set $x=p_h$ for its final reports. With leftover probability stop immediately at $1/2$. The sampled index describes a plan, not an estimate certified to be the actual history. Nothing in this construction requires knowledge of the true member.

On true member $i$ the expected saving $G_i$ satisfies
$$
\begin{aligned}
G_i&\ge \sum_h p_h[W_h-a_h(1+p_h^2)] +2a_ip_i^2\\
   &= t-\sum_h a_hp_h(1-p_h^2)+2a_ip_i^2 .
\end{aligned}
$$
Thus
$$
W_i-G_i\le \sum_h a_hp_h(1-p_h^2)
          \le U\sum_h p_h(1-p_h^2)\le U(1-1/s^2).
$$
For the last step put $b=1/s$. The tangent bound
$p(1-p^2)\le(1-3b^2)p+2b^3$ follows from $(p-b)^2(p+2b)\ge0$. Its linear coefficient is nonnegative for $s\ge2$, so summing uses only $\sum p_h\le1$. This covers a genuinely slack entrance and a plan buying on only one branch. No minimax interchange or prior-dependent controller is used.

## 4. Sharp lower bound against every lottery

At one allowed price list take $c_0=0$, set the singleton actions $(j,r)$ for $j\in S$ free at branch $r$, and price every other action at $U$. Each informed agent saves $U$.

Use a uniform analysis prior over $S$ for a lower certificate. A deterministic common plan has no information about the member from the first bit. A free singleton read at either branch has a fair tag in every history; the mixture posterior is $1/2+Zu/s$. Hence its maximum average saving is $U/s^2$, even with two unrelated real reports on the two signs. A priced action cannot have positive net average saving, and stopping saves at most zero. The common plan's overall average saving is at most $U/s^2$. This remains true after averaging **any** independent lottery. Its largest individual regret is at least its average regret, $U(1-1/s^2)$.

Combining the two directions gives
$$
\boxed{D_{\rm mix}(S)=U(1-1/s^2).}
$$
The singleton case gives zero by retaining its optimizer. In the lower proof, the schedule can be selected for the subgroup under test because the upper requirement is uniform over every schedule. Equivalently one can give all ambient singleton actions at a branch zero fee: those indexed outside $S$ convey no information on $S$.

## 5. Deterministic policies: triples versus pairs

At the same schedule, a deterministic plan can select at most two free informative singleton labels, one per branch. If $s\ge3$ at least one member receives no informative free read on either branch. Priced actions cannot help relative to the informed optimum, and immediate stop cannot help this lower bound. Its saving is at most zero. Conversely the common fair stop always has regret at most $U$. Therefore $D_{\rm pure}(S)=U$ for $s\ge3$.

Here is a direct **uniform** bound for any pair $i,j$, without a price-grid or compactness assumption. If both $W$ values are at most $15U/16$, stop. Otherwise order them so $W_i>15U/16$. Whenever a member has $W>3U/4$ it buys on both branches, since a single useful branch saves at most $U/2$. Consequently
$$
c_0+(c_{i,0}+c_{i,1})/2=U-W_i<U/16 .
$$
For every read below, report $1/2+Zu/2$, saving $3U/4$ if informative and $-U/4$ otherwise before fees.

- If $W_j\le3U/4$, buy the gate and serve $i$ on branch 0 only; on branch 1 stop. Fees average less than $U/16$. Thus $i$ saves at least $3U/8-U/16$, and $j$ at least $-U/8-U/16$. Both regrets are at most $15U/16$.
- If $W_j>3U/4$, serve $j$ on its cheaper branch and $i$ on the other. The expected charge of $j$'s assigned branch is at most $(U-W_j-c_0)/2<U/8$. The gate plus $i$'s assigned charge costs less than $U/16$. Each is served on at least one branch, averaging saving at least $U/4$ before total fees below $3U/16$. Each saves at least $U/16$ net.

This proves strict pair-versus-triple separation under unbounded nonnegative fees. It is not an exact formula for every pair.

## 6. Witnesses versus old names

The deterministic encoder is fixed before prices, and policies may use its name. At each schedule they can choose a policy separately for each name. Thus a block passes iff its diameter is at most $\epsilon$. For mixed policies the largest admissible group size is
$$
b_*=\max\{1\le s\le n:U(1-1/s^2)\le\epsilon\},\qquad \epsilon\ge0.
$$
Exactly $\lceil n/b_*\rceil$ old names are necessary by counting and sufficient by partitioning into blocks of size at most $b_*$. At $15U/16$ the mixed capacity is four (or $n$ if smaller), whereas the pure capacity is two (or $n$ if smaller). The sampled plan, later branch bit, public tariff list and decoder table are not charged as old memory.

For the **witness** question, strict increase of $D_{\rm mix}(s)$ means that at $\epsilon=U(1-1/(n-1)^2)$ every proper nonempty subgroup passes yet the whole set fails. In contrast a triple already witnesses the pure cost of any larger group. This is not a large pair-to-group *ratio* in the mixed example: for $n\ge2$, $D_{\rm mix}(n)/D_{\rm mix}(2)=4(1-1/n^2)/3$. A large number of histories can be indispensable for an exact threshold even when coarse pairwise control is good.
