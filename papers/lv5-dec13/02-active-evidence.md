# What survives a destructive read? Exact memory costs for timed evidence and repair

**Research manuscript · 13 December 2026 · Draft for review**

## Abstract

An inspection can return the correct value of a bit and destroy the copy that supplied it. If the inspector must later restore the record, how much private memory must survive a forced loss of working state? We study a zero-error device with early and late repair quotas, a fixed partial rescan and one question revealed only after that rescan. We characterize the exact minimum number of persistent labels by matching initial records to physically attainable pairs of labels and rescan outcomes. For all records of fixed weight, an incidence argument reduces every matching obstruction to one of $p+1$ prefixes, where $p$ is the number of rescanned positions. For eight ones in 31 positions with 22 rescanned, the total number of outcomes gives a lower bound of 14 labels. The exact minimum is 125. In a family with $m$ unrescanned positions, the two endpoint tests require at most two labels while the optimum is asymptotic to $\binom{m}{\lfloor m/2\rfloor}$. We identify the changes in protocol that turn this matching problem into a covering problem or a comparison of restoration calendars. The laws price specified access rights, not total storage or energy in a physical device.

## 1. The same record can serve three different purposes

Suppose a controller has inspected a row of indicators. Before it loses its working notes it can relight some of them. Which should it choose? Relighting an indicator that will never be seen again can discharge an obligation to restore the row. Relighting a position that will be inspected a second time can carry a message. The second inspection destroys that message and creates another bill. A controller that counts only the number of relights misses this distinction.

Consider the following three contracts. Each uses deterministic programs and demands exact success on every allowed input. Each charges for restoring a previously lit position that a read has extinguished.

| What the controller can still access | What must the controller preserve? | Structural test |
|:--|:--|:--|
| Working notes survive until final settlement | A replacement must reproduce successful outputs using the available recovery slots | Effective capacity of every suffix |
| Notes disappear and no second read is available | All possible late answers and the remaining repair list | Cover by common repair lists |
| Notes disappear, then a prescribed region is rescanned | The label together with the new readings must specify the whole record, under the questions below | Matching to attainable outcomes |

These are distinct contracts, not three bounds on the same optimum. Sections 2–4 prove the matching result first. Sections 5–6 remove the rescan or the memory interruption to show precisely which proof steps change. Sections 7–8 consider a second task in which the controller chooses observations, and distinguish preserving an answer from preserving its evidence.

**Relation to earlier mathematics.** The existence theorem for a system of distinct representatives is Hall's [1]. The two-position covering calculation is the complement form of Turán's graph bound [2]. In a different storage problem, Rivest and Shamir [3] study how to reuse memory under one-way changes of stored bits. Here the allowed transitions are determined by the *original* record, inspection is destructive, and the final state must equal that original. Our contribution in this setting is the reduction from legal operations to the incidence relation and then to explicit prefix inequalities. The argument uses elementary normalized counting on Boolean layers. We make no priority claim for the underlying matching, covering or counting methods.

## 2. The inspection and repair contract

A board has $k$ labelled positions partitioned in advance as $P\sqcup N$, with $|P|=p$ and $|N|=n=k-p$. Its initial state is a pair $x=(V,H)$ with $V\subseteq P$, $H\subseteq N$, and $|V|+|H|=s$. Membership means that the position is lit. Let $X$ be any nonempty family of such boards. The **full layer** contains all $\binom{k}{s}$ boards. A read reports the current bit and clears it. A repair relights one original lit position that is currently dark. Rewriting a lit position and borrowing an initially dark position as scratch space are both forbidden.

The public order of operations is the following.

1. **Inspect.** Read each position exactly once, first $P$ and then $N$ in fixed orders, and report each value immediately. No repair may occur during this pass. The controller can keep the readings until the next step.
2. **Repair and forget.** With the board now dark, relight at most $r$ positions and select one label $z\in\{1,\ldots,M\}$. Erase all other working state. The external reports, branch choices and addresses of prior actions cannot be read back. The physical board survives. Neither elapsed time nor write feedback supplies another channel.
3. **Rescan.** Read the prescribed $p$ positions in $P$ once each, again destructively and without intervening writes. Call the set of positive readings $T$. We call $T$ the *receipt*. It records the result of this pass, not the original values. The second stage can retain $z$ and $T$.
4. **Answer and settle.** If $N\ne\varnothing$, an arbitrary $j\in N$ is revealed. Report whether $j\in H$. If $N$ is empty, there is no question. Relight at most $\ell$ positions and restore the original board exactly. Over both repair opportunities the total number of paid relights is at most $s+b$.

All budgets are nonnegative integers, enforced on each path. One controller must handle every $x$ and every legal question; there is no prior distribution. Internal computation and program tables are unrestricted within the two stages. The private memory price is $\lceil\log_2 M\rceil$ fixed-length bits at the interruption. It excludes the persisting board and both stages' temporary workspace. In particular, $M=1$ means zero *private bits at that cut*.

A simple obstruction already shows why arbitrary binary codewords are inappropriate. On a board with $V=\varnothing$ the second reading must be all zero, even if all $p$ read slots and many repair slots are available.

### 2.1. Which receipts can a board produce?

Write $K\subseteq H$ for the early repairs outside the rescan region. Inside it, the early repairs must be exactly $T\subseteq V$. After the rescan only $K$ remains lit. Thus the required late action is uniquely
$$
(V,H\setminus K).
$$
Its cost is $s-|K|$, and the total cost is
$$
|K|+|T|+s-|K|=s+|T|.
$$

Set
$$
u=(s-\ell)_+,\qquad h=\min\{b,r-u\}\quad\text{when }r\ge u,
$$
where $a_+=\max(a,0)$. The board is feasible for some receipt if and only if $r\ge u$ and $|H|\ge u$. Subject to these tests its exact receipt family is
$$
\mathcal T(x)=\{T\subseteq V:|T|\le h\}.
$$

Indeed at least $u$ positions in $N$ must be repaired early because those are the only early repairs that survive. This leaves at most $r-u$ repairs for sending positive readings, and every such reading costs one above the base bill $s$. Conversely, choose the first $u$ members of $H$ in a fixed public order as $K$. Every $T$ in the displayed family is then affordable, with late cost $s-u$. This choice of $K$ is a rule known to both stages. It is not a second transmitted label.

### 2.2. Why identification is forced

Suppose two boards produce the same pair $(z,T)$. If their hidden parts $H$ differ, a question at a coordinate of the symmetric difference demands opposite answers from the same late state. If their visible parts $V$ differ, restoration on $P$ requires different late actions because that region has just been cleared. For the latter argument choose the same legal question in both cases, or the no-question branch when $N$ is empty. Thus both parts agree.

Only one question is asked. The deduction uses its quantifier: it can be *any* position in $N$, chosen after the same early decision. It does not require an actual sequence of $n$ questions.

**Theorem 1 (the receipt criterion).** For $Y\subseteq X$ put
$$
\mathcal D_h(Y)=\bigcup_{x\in Y}\mathcal T(x).
$$
A controller exists if and only if $r\ge u$, every board has $|H|\ge u$, and
$$
|Y|\le M\,|\mathcal D_h(Y)|\qquad\text{for all }Y\subseteq X. \tag{1}
$$

**Proof.** Form a bipartite graph with the boards on the left and all pairs $(z,T)$ on the right. A board is adjacent to a pair exactly when $T\in\mathcal T(x)$. The ledger in Section 2.1 accounts for every edge. Section 2.2 shows that any successful controller selects distinct neighbors for the boards. The neighborhood of $Y$ has exactly $M|\mathcal D_h(Y)|$ elements, proving necessity.

For sufficiency, Hall's theorem [1] gives an injection assigning each board one adjacent pair. The first pass identifies the board from the actual reports. The controller uses its assigned label, repairs the assigned $T$ and the canonical $K$ from Section 2.1, and discards the reports. The second pass reads exactly $T$. The inverse of the assignment, stored in the program table, gives $V,H$ and hence the canonical $K$. The controller answers and repairs $(V,H\setminus K)$. Each action is legal by construction. This is an integral assignment, not an average over possible controllers. $\square$

## 3. All matching obstructions reduce to prefixes

For the full layer, feasibility of the ledger is equivalent to
$$
r\ge u,\qquad \ell\ge\min(p,s).
$$
The smallest attainable $|H|$ is $s-\min(p,s)$. If either test fails, more labels cannot help.

Use $\binom ab=0$ for $b<0$ or $b>a$. Define the prefix demand and the number of potential receipts by
$$
W(a)=\sum_{i=0}^a\binom pi\binom n{s-i},
\qquad
D(a)=\sum_{t=0}^{\min(a,h)}\binom pt .
$$

**Theorem 2 (full-layer price).** For $0\le s\le k$, subject to the two ledger tests, the exact minimum number of labels is
$$
\boxed{\displaystyle M_*=\max_{0\le a\le p}
\left\lceil\frac{W(a)}{D(a)}\right\rceil.} \tag{2}
$$
The prefix index is the number of original lights in the rescanned region. It is not the time of a read.

**Proof.** The family with $|V|\le a$ has size $W(a)$ and can only emit receipts of size at most $\min(a,h)$. This proves $W(a)\le M D(a)$ for every $a$. It remains to rule out a more restrictive asymmetric family in (1).

Fix any $Y$ and let
$$
w_i=\binom pi\binom n{s-i},\qquad y_i=|\{x\in Y:|V|=i\}|.
$$
Write $d_t$ for the number of distinct size-$t$ receipts in $\mathcal D_h(Y)$, taking $d_t=0$ for $t>h$. For $t\le\min(i,h)$, count pairs of a board in the $i$th layer of $Y$ and a size-$t$ subset of its $V$. Each board contributes $\binom it$. A fixed receipt is contained in at most $\binom{p-t}{i-t}\binom n{s-i}$ such boards. Consequently
$$
y_i\binom it\le d_t\binom{p-t}{i-t}\binom n{s-i}.
$$
Using $\binom pi\binom it=\binom pt\binom{p-t}{i-t}$, this gives
$$
f_i:=\frac{y_i}{w_i}\ \le\ g_t:=\frac{d_t}{\binom pt}
\qquad (w_i>0,\;t\le\min(i,h)). \tag{3}
$$
Put $f_i=0$ for empty layers. In words, any fraction of a board layer reaches at least that fraction of **each** accessible receipt layer. The size of the fraction can vary with the layer.

For a height $v\in[0,1)$, let $a$ be the largest index with $f_a>v$. If none exists, the demand at that height is zero. Otherwise (3) gives $g_t>v$ for every $t\le\min(a,h)$. Hence
$$
\sum_{i:f_i>v}w_i
\le W(a)\le M D(a)
\le M\sum_{t:g_t>v}\binom pt .
$$
Integrate over $0\le v<1$. The finite step functions give
$$
|Y|=\sum_i w_i f_i\le M\sum_t\binom pt g_t=M|\mathcal D_h(Y)|.
$$
This is (1) for an arbitrary subfamily. Theorem 1 supplies one simultaneous assignment. Since the empty receipt is always available, every denominator in (2) is positive. $\square$

The height argument uses fractions only to prove inequalities for integer counts. A finite sum over the common denominator of the layer fractions gives the same proof; the formal development uses integer heights. Computing the price requires only cumulative binomial sums, even when writing out the controller obtained from the matching would be prohibitively expensive.

**Boundaries.** With $h=0$ the only receipt is empty, so $M_*=\binom ks$. The same holds at $p=0$ because every position can then be queried. At $p=k$ there is no late question, and $\ell\ge s$ is required. In that case all boards lie at visible weight $s$, and the total count divided by the number of attainable receipts, rounded up, is exact. Removing the late question when $p<k$ changes the problem: $H$ need no longer be identifiable.

## 4. How badly can total volume misprice memory?

### 4.1. A six-position reversal

Set $k=6$, $s=3$, $b=2$. Compare two repair calendars with the same five available slots: $A=(r,\ell)=(3,2)$ and $B=(1,4)$. On each row of the table the two programs have exactly the same mandated reads and possible late questions.

| Rescan size | Minimum labels under $A$ | Minimum labels under $B$ | Success with $M=6$ |
|--:|--:|--:|:--|
| 2 | 6 | 7 | $A$ only |
| 3 | Infeasible | 5 | $B$ only |

At $p=2$, the prefix demands are $4,16,20$. The receipt counts are $1,3,4$ for $A$ and $1,3,3$ for $B$. Even under $A$, five labels supply only 15 slots for the 16 boards with at most one visible light. At $p=3$ there is a board with all lights in $P$. Its three late repairs exceed the two allowed by $A$ regardless of memory. Under $B$ the prefix prices are $1,3,5,5$.

The reversal concerns an alphabet with six names. An unrestricted three-bit register can represent eight names and would remove the first row's separation. Changing $p$ changes both the rescan and the question set, so the comparison is not an assertion that an optional extra read can make a controller worse.

### 4.2. A bottleneck hidden among nearly eight million boards

Take $k=31$, $s=8$, $p=22$, $r=\ell=b=8$. The controller can choose any subset of its originally visible lights as the receipt. There are $7{,}888{,}725$ boards and $600{,}370$ possible receipts. The global count suggests only 14 labels. The prefix calculation shows where those nominal possibilities become unavailable.

| $a$ | $W(a)$ | $D(a)$ | $\lceil W(a)/D(a)\rceil$ |
|--:|--:|--:|--:|
| 0 | 9 | 1 | 9 |
| 1 | 801 | 23 | 35 |
| 2 | 20,205 | 254 | 80 |
| 3 | 214,245 | 1,794 | 120 |
| **4** | **1,135,935** | **9,109** | **125** |
| 5 | 3,347,991 | 35,443 | 95 |
| 6 | 6,034,059 | 110,056 | 55 |
| 7 | 7,568,955 | 280,600 | 27 |
| 8 through 22 | 7,888,725 | 600,370 | 14 |

With 124 labels the fourth-weight prefix has a deficit of $1{,}135{,}935-124\cdot9{,}109=6{,}419$ slots. No rerouting outside the prefix can help because those boards cannot produce larger receipts. With 125 labels every cut passes and the matching exists. Seven private bits suffice; six do not. The [separate reconstruction check](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/HOLDOUT.json) assigned and decoded every board at 125 labels, and extracted this same deficient family at 124 without using the prefix formula as the decision rule.

### 4.3. An exponential separation from the two endpoint tests

**Theorem 3.** Let $m\ge1$, set $n=s=r=\ell=b=m$, and take $p\ge3m^2$. The endpoints $a=0,p$ of (2) require one and at most two labels respectively. Nevertheless
$$
\frac{m}{m+1}\binom{m}{\lfloor m/2\rfloor}
\ \le\ M_*\ \le\ \binom{m}{\lfloor m/2\rfloor}. \tag{4}
$$

**Proof.** Here $h=m$ and $w_i=\binom pi\binom mi$ for $0\le i\le m$. For $i<m$,
$$
\frac{\binom p{i+1}}{\binom pi}=\frac{p-i}{i+1}\ge2m,
\qquad
\binom mi\le m\binom m{i+1}.
$$
Thus $w_{i+1}\ge2w_i$. The total demand is at most $2w_m=2\binom pm$, and the last denominator includes $\binom pm$. The first prefix has one board and the empty receipt.

Put $a=\lfloor m/2\rfloor$. When $a\ge1$, the earlier terms in $D(a)$ sum to at most $2\binom p{a-1}\le\binom pa/m$. The same bound on the empty sum holds when $a=0$. Counting just $w_a$ in the numerator now gives the lower bound in (4). For the upper bound, every term $w_i$ is at most $\binom m a\binom pi$, and there is no demand beyond $i=m$. Sum up to each prefix and apply (2). $\square$

For $m=20$ and $p=1{,}200$, the exact peak is 184,613 labels, or 18 bits, while the two endpoint bounds are one and two labels. The exponential scale here is in $m$, the size of the *unrescanned* region, not the full width $k$. The central layer bound $\binom m{\lfloor m/2\rfloor}\ge2^m/(m+1)$ already shows the separation without asymptotic estimates.

## 5. Without a rescan, labels may describe a common action

Why does Theorem 1 require identification whereas an ordinary controller may merge histories? To see the difference, keep the forced first inspection and the working-memory interruption. Remove the rescan. Let $Q$ now be any fixed subset of the $k$ positions, not necessarily all of them. The last stage may be asked one $j\in Q$ or no question. It must then restore the board using at most $\ell$ relights without reading any position, including those already repaired. The early quota is $r$. Every successful path costs exactly $s$ repairs.

Use $B$ for an initial board as a subset of the $k$ positions. Put $d=(s-r)_+$ and $Y_R=\{B\in X:B\cap Q=R\}$. Define $\tau(Y,d)$ to be the least size of a family of $d$-sets such that every member of $Y$ **contains** at least one of these sets. Take $\tau(\varnothing,d)=0$ and $\tau(Y,0)=1$ when $Y$ is nonempty.

**Theorem 4 (residual repair lists).** Feasibility is equivalent to
$$
\ell\ge d,\qquad M\ge\sum_{R\subseteq Q}\tau(Y_R,d). \tag{5}
$$

**Proof.** A used label determines the answers it would give to every possible question, hence a single signature $R$. In the no-question branch it also determines a repair list. All boards assigned that label must have exactly that list still outstanding: any extra relight or omitted debt violates the action rules. Its length is at least $d$, so the late quota must be at least $d$. Select a fixed $d$-subset of this list. It is contained in every board carrying the label. Grouping labels by signature proves the lower bound.

Conversely, choose a minimum covering family in every nonempty signature class. For a board $B$ take a member $D\subseteq B$ of its family's cover. Relight $B\setminus D$ immediately and store the index of $(R,D)$. The late program answers by membership in $R$ and relights $D$. These steps cost $s-d\le r$ and $d\le\ell$. $\square$

In (5) two boards may end the early phase with different physical patterns and still share a label. This happens whenever their signatures agree and they share a legal remaining list. For example, with $d=1$ and no questions, any two of $\{1,2\},\{1,3\},\{2,3\}$ have a common repair. All three do not. The obstruction concerns the whole label class, even in this tiny instance.

### 5.1. The price of a question revealed after the interruption

Write $T(v,j,a)$ for the preceding covering number on all $j$-subsets of a $v$-element set, with value zero for $j>v$. For the full layer, $q=|Q|$ gives
$$
M_*=\sum_{t=0}^{\min(q,s)}\binom qt
\,T(k-q,s-t,(d-t)_+). \tag{6}
$$
Indeed a signature with $t$ positive answers can contribute $\min(d,t)$ common positions to every repair list. Any list must contain at least $(d-t)_+$ positions outside $Q$. Removing the signature positions and trimming to that number gives the lower bound; adding the same $\min(d,t)$ signature positions to every exterior list gives the upper bound.

For $0<s<k$ and $\ell\ge d$, restoration adds no labels beyond those required for the answers alone exactly when $r\ge s$ or $k-q\le r+1$. To check this, set $v=k-q$ and $j=s-t$. A nonempty signature class needs more than one exterior list precisely when $r<j<v$: a positive exterior debt is required and no single position lies in all $j$-sets. For $r<s$ such a class exists exactly when $v\ge r+2$, as witnessed by $j=\min(s,v-1)$.

**A 100-position record.** Let $s=50$ and $(r,\ell)=(48,2)$. With no question we must choose pairs so that every 50-set contains a pair. Equivalently, the graph of chosen pairs has independence number at most 49. The complement bound of Turán [2] says that a minimum is achieved by all edges within 49 groups of sizes as equal as possible. Two groups have size three and 47 have size two. The exact price is $2\binom32+47\binom22=53$.

With two candidate questions, both negative requires 49 labels by the same calculation on 98 positions. Exactly one positive gives two possible signatures, each requiring $98-49+1=50$ singleton choices. Both positive need one label. The total is $49+2\cdot50+1=150$.

| Early / late quota | Candidate questions | Labels | Private bits |
|:--|--:|--:|--:|
| 48 / 2 | 0 | 53 | 6 |
| 48 / 2 | 1 | 102 | 7 |
| 48 / 2 | 2 | 150 | 8 |
| 0 / 50 | Any | $\binom{100}{50}$ | 97 |

All four rows read 100 positions and perform 50 repairs. In the final row the late list must be the full original record. In the first row the controller has already acted on almost everything it saw. This is how restoring part of a record can save memory without making the restored part readable. Formula (6) leaves higher-order covering numbers as genuine combinatorial problems.

## 6. What if working memory survives until the deadline?

A different contract allows the controller to retain the working record throughout one transaction. In each of $q$ ticks it may read one chosen position or skip, and then repair at most $c_i$ outstanding lights. The total paid cost is capped at $w$. Repeated inspection is allowed; reading a restored light can create a new debt. A single final output and restoration of the initial board are required. No intermediate reports are owed. The original board and any private entry label are fixed when the transaction begins.

Define the effective suffix ranks
$$
R_i(c)=\min\left\{\sum_{j=i}^{q} c_j,\ 1+R_{i+1}(c)\right\},
\qquad R_i(c)=0\ \text{for }i>q.
$$
Only one new debt can arise per tick, regardless of how many repairs can be made in a batch.

**Theorem 5 (calendar replacement).** A calendar $c'$ can replace $c$ for every successful transaction program if and only if
$$
R_i(c')\ge R_i(c)\qquad\text{for every }i. \tag{7}
$$
For each original program the replacement is chosen before the unknown board is seen. On every board where the original program succeeds it produces the same final output, restores the board, pays no more, and obtains a subsequence of the original position–reading pairs. The installed board encoding and entry labels may be kept unchanged. Conversely, violating (7) can destroy feasibility even if recoding is allowed.

**Proof.** First note two elementary facts. In any successful run, let $b_i$ be the indicator of a positive read at tick $i$. Every suffix satisfies $\sum_{j\ge i} b_j\le\sum_{j\ge i} c_j$, since those repairs could not have occurred earlier. As $b_i\le1$, backward induction strengthens the bound to $\sum_{j\ge i}b_j\le R_i(c)$. Conversely, for a fixed sequence of debt arrivals, servicing as many outstanding positions as possible yields the debt counts
$$
D_0=0,\qquad D_i=(D_{i-1}+b_i-c_i)_+.
$$
Expanding this recurrence shows that the final debt is the maximum of zero and the excess of arrivals over repair slots in any suffix. Thus the suffix inequalities suffice to settle the actual debts.

For sufficiency, simulate the old program while tracking two sets: the original program's virtual debts and the replacement's actual debts. A requested position in virtual debt would read dark. If it is in actual debt but not in virtual debt, it is an original light that the old program would see lit. In these two cases synthesize the old answer internally without a physical read. Otherwise the two boards agree at that position, so read it. Apply the old repair decisions only to the simulation and service actual debts greedily with $c'_i$. These choices depend only on information already available to the replacement.

On an original successful path each actual positive read is an old positive read at the same tick. Its suffix counts are therefore bounded by $R_i(c)$, hence by $R_i(c')$ and the available new slots. Greedy service settles all actual debts. The original and replacement both start debt-free, so the number of repairs equals the number of positive reads on each path. Actual readings form a subsequence and the paid cost cannot rise. If the replacement calendar ends first, (7) forces every remaining old read on a successful path to be dark. The rest of the simulation can be completed internally. If the old program ends first, the replacement skips and settles remaining debts.

For necessity suppose $R_{j+1}(c')<R_{j+1}(c)$ and set $a=1+R_{j+1}(c')$. Use one label, $a$ lights, $j+1$ dark positions and $w=a$. Distinguish all boards of this weight. Under $c$ read the first $a+j$ positions and infer the final one. The rank at $j+1$ is at least $a$, and ranks decrease by at most one per tick. Thus there are enough ticks and every suffix has enough slots for all its possible positive readings. Greedy repair succeeds.

Under $c'$ answer dark on the first $j$ ticks whenever a position is queried. This is consistent with at least one further dark position and all $a$ lights among the untouched positions. Thereafter let the next $a$ distinct previously untouched positions queried be lit. Until all $a$ have been discovered, at least one light and one dark position remain unassigned, so the board cannot be identified. The constructed branch is consistent with a fixed initial board, yet success would require at least $a$ positive readings after tick $j$, contradicting the suffix rank. If the calendar ends earlier, the same ambiguity already prevents success. Since all possible boards are needed to encode that many distinct names with one label, recoding cannot evade the argument. $\square$

### 6.1. Why the rank criterion stops at the interruption

For any common prefix and $\ell>0$, the calendar tails $(r,\ell)$ and $(0,r+\ell)$ have identical ranks. Their final ranks are one, their penultimate ranks are $\min(r+\ell,2)$, and their tail sums agree. Backward induction gives equality everywhere. Yet Section 5 gave 6 versus 97 private bits for precisely these tails with $r=48$, $\ell=2$ and no late question.

There is no contradiction. The simulator in Theorem 5 has to remember both its own outstanding addresses and the debts of the program it simulates. Section 5 erases those sets unless their surviving information is paid for. It also fixes the scan order and forbids new observations after erasure. Rank is complete under the first contract, but it does not record the information required at a change of stage.

### 6.2. A case where one more read has a precise exchange value

Store a $k$-bit word with one pair of lights per bit, exactly one lit in each pair. Let $1\le m\le k$ private bits be available and write $n=k-m$. Only terminal repair is permitted. The minimum worst-path number of relights is $n$ at $n$ reads and $\lfloor(n+1)/2\rfloor$ at $n+1$ reads. Fewer than $n$ reads cannot distinguish all words.

For the lower bound, one label must distinguish at least $2^n$ words. At $n$ reads every binary transcript is needed, including all ones. At $n+1$ reads fewer than $\lfloor(n+1)/2\rfloor$ positive readings would allow strictly fewer than half of all transcripts, by pairing each word with its complement and noting the missing middle layer. Variable-depth leaf paths can be padded with zeros since they are prefix-free. For attainment at $n$ reads, store $m$ raw bits. At $n+1$ reads, store $m-1$ bits and one bit indicating the less frequent symbol on the remaining $n+1$ positions. Read just that symbol's side in every remaining pair. The physical encoding is unchanged; the private label rule is not. This precise exchange applies to that code and deadline, not to an arbitrary extra observation.

## 7. When the controller must choose where to look

So far a rescan was prescribed or a controller was allowed to consult a stored board until a single deadline. We now separate a read of the *environment* from a read of a *record the controller has already written*. Board readback in this section is **nondestructive**. This change permits a direct comparison with the cost of one private bit.

### 7.1. Determination must precede deployment

Let each world $x$ prescribe a $d$-bit target. Each row of the output board has a positive and a negative lamp. Exactly the lamp corresponding to the target bit must be lit by the deadline. Initially both are dark; no incorrect lamp may ever be lit. At tick $t=0,\ldots,T-1$ a controller may choose one binary test from that tick's menu or skip. It observes the result and can then flip at most $U(t+1)-U(t)$ lamps, where $U(0)=0$ and $U$ is nondecreasing. Real tests cost one, including repetitions. For this first claim, history within the transaction is free.

For a set $S$ of possible worlds let $D(S)$ count rows whose target is not constant on $S$. Set $F(t,\varnothing,r)$ true. For a nonempty $S$, require
$$
D(S)\le U(T)-U(t).
$$
At $t=T$ this is the only test. At earlier times, also require a legal action $a$ with cost $c(a)\le r$ such that
$$
F(t+1,\{x\in S:h(t,a,x)=v\},r-c(a))
$$
holds for both $v=0,1$. A skip has zero cost and constant answer zero.

**Proposition 6 (protected installation).** A controller with read budget $R$ exists if and only if $d\le U(T)$ and $F(0,X,R)$ holds.

**Proof.** At a common history no lamp in a disputed row can yet be lit, so every such row requires a future slot. Every realized branch obeys the read cap. This proves necessity. For sufficiency follow a witnessing test tree and after each response fill as many already determined, unwritten rows as possible. Determination is permanent as the compatible set shrinks. If some rows remain blank at the end, either every slot was used, contradicting $d\le U(T)$, or there was a last tick with unused capacity. At its end every remaining row was disputed. The displayed inequality at that cut leaves enough later slots, all of which are used. This is again a contradiction. $\square$

The test tree and its branches must be shared by the controller. Choosing the best test separately for each hidden world would not establish feasibility. For the corresponding theorem and its finite-menu assumptions see [the active-test calendar](https://github.com/20171806011/EM-FloatFormer/blob/0f96eafe1d3fabec8f52f389c900bd68f0156799/research/causal-active-test-calendar/README.md).

### 7.2. Exact price with a finite register

Let the world be $(i,b,c)$ with $i$ a $k$-bit address and $b,c$ unrestricted bits. The output has $k+4$ rows: the address followed by four rows indexed by bit pairs, all equal to one except row $(b,c)$. There are exactly $k+4$ ticks and one flip per tick. At the first $k$ ticks the corresponding address bit is offered. At tick $k$ the controller can select one address $j$ and observe $b\,\mathbf 1\{j=i\}$. The next two ticks offer $b$ and $c$ globally, in that order. The last tick offers no environmental test.

Now only the public tick and an $m$-bit private register are directly available across ticks. Before choosing that tick's environmental test, the controller can probe individual lamps of the previous board at unit cost. In sequential mode the next lamp can depend on preceding same-tick answers. In batch mode the entire list must be fixed from the tick and register. Neither mode charges these operations against the write slots. Let $R$ cap environmental tests and $Q$ cap board probes, separately on each path.

**Theorem 7 (access price).** Feasibility requires $R\ge k+2$. Under this condition the exact least readback budgets are
$$
\begin{aligned}
Q_{\mathrm{seq}}&=(k-m)_++(2-m)_+
+\mathbf 1\{m=0\}\bigl(1+\mathbf 1\{R=k+2\}\bigr),\\
Q_{\mathrm{batch}}&=Q_{\mathrm{seq}}+\mathbf 1\{m=0\}.
\end{aligned} \tag{8}
$$

**Proof.** The deadline forces a new correct lamp at every tick. Along $(i,0,0)$ every address bit is needed: flipping an unobserved bit leaves every gate answer zero and gives a different target. The last environmental bit is also necessary. Unless the controller selects the correct address gate, four payloads remain possible after tick $k$, leaving four disputed rows for three writes. The address and gate decisions up to this point cannot depend on $b,c$. Thus every address uses all $k$ address tests and the correct gate, and the global $c$ is needed as well.

At the gate the controller must distinguish $2^k$ addresses. With $2^m$ register states and at most $a$ binary probes, at most $2^{m+a}$ gate choices are distinguishable. Some address therefore costs at least $(k-m)_+$ probes. Fix that address. Before seeing $c$, both rows with first index $1-b$ must be written positive: those are the only two payload rows safe to fill. The last two writes concern rows $(b,0),(b,1)$. The index and sign of the last write alone determine both $b$ and $c$. The same counting argument on these four payloads forces $(2-m)_+$ probes for some payload **at the already selected address**. These bounds occur along one path.

When $m=0$, the tick observing $c$ also needs $b$, hence a probe. The preceding tick needs $b$ as well, and at $R=k+2$ there is no budget for the global $b$. Without a register the first decision whether to probe depends on the public tick alone, so both extra costs apply on every path for which they are required.

For a batch of two final probes, each coordinate is constant as $c$ varies for at least one of the two $b$ groups. Only a lamp in the row group indexed by the actual $b$ can carry the last change. If both probes are constant on the same group, that group cannot distinguish its two values of $c$. Otherwise the two groups, to distinguish their own values, must occupy a whole row and a whole column of the square of two-bit probe answers. They intersect. Thus three probes are necessary for the final batch with $m=0$.

For attainment, write the address as received, keep $\min(k,m)$ bits and probe the remaining positive lamps at the gate. After acquiring $b$ write $(1-b,0)$ positive, then $(1-b,1)$ positive on the next tick. Recover $b$ from the register, the global test when affordable, or the positive lamp at $(0,0)$. At the $c$ tick write $(b,c)$ negative, retaining $b$ if possible and also $c$ if there is room. At the final tick write $(b,1-c)$ positive. If needed, probe $(0,0)$ positive for $b$ and $(b,0)$ negative for $c$. A register-free batch probes both possible negative lamps as well as $(0,0)$ positive. This realizes (8). $\square$

At $k=10$, $R=12$, sequential readback costs 14 probes with no private bits and 10 with one. An extra environmental test instead reduces 14 to 13. Once that first bit is present the extra test has no value for this objective. The first bit helps at multiple decision times; the extra test is available at only one.

### 7.3. Which repetitions supply new protection?

A related [fixed-fault experiment](https://github.com/20171806011/EM-FloatFormer/blob/13783f5677d473e0e876d936a3e98bfffe7d8a82/research/causal-erasure-calendar/README.md) inserts six early gate opportunities after a one-bit address. The first two cover address zero, the remaining four address one. A fault erases every test bearing the same domain identifier. Take the no-fault scenario and each of four single-domain faults as equally likely. Compare the domain strings
$$
(0,1,2,2,3,3)\quad\text{and}\quad(2,2,0,1,3,3).
$$
The number of erasures is identical under each paired fault. Each individual gate also has the same marginal readout law. Yet the first device always has a successful gate for the true address. In the second, fault 2 erases both early opportunities for address zero. Even after all nine tests are purchased, a safe four-row commitment may be impossible with three final writes. One extra write-only tick removes the obstruction. This comparison gives the controller unrestricted history again. It does not claim that (8) survives correlated erasures.

## 8. What must an answer retain about its evidence?

The previous sections used restoration to force a shared action. A similar requirement arises when a later claim must point to a valid source. Here no board is repaired. Instead an auditor holds an independent sealed copy of an archive.

Let $V_0=\{00,01,10,11\}$. At window $i$, the six slots are indexed by the two-element subsets $S$ of $V_0$. A slot contains the common bit $\theta$ if $x_i\in S$ and an erasure otherwise, where $x_i\in V_0$. The encoder sees the complete archive and retains a single label. A later question reveals $i$; the required answer is $\theta\oplus B_i$ with a freely varying fresh bit table $B$. At most one new observation is allowed: a fresh bit or an archived slot. To certify the answer the decoder must also return one slot at window $i$ that actually contains $\theta$.

**Proposition 8 (a common witness).** Every exact decoder must observe $B_i$. An answer-sufficient label can be upgraded without changing the encoding to return a valid slot if and only if at every window the points $x_i$ among histories with that label take at most two distinct values.

**Proof.** Flipping $B_i$ changes the answer while leaving all other possible observations unchanged. Thus the decoder must spend its only observation on $B_i$. Fix $B_i=0$. The answer gives $\theta$ and the decoder must choose a common two-element slot for that label and window, so every possible $x_i$ lies in that pair. Conversely, extend each set of at most two possible points to a pair and return it. The answer rule is unchanged. $\square$

This criterion gives a sharp separation without changing the single fresh read. Let $n=2^m-1$ and identify windows with nonempty subsets of $\{1,\ldots,m\}$. Compare unrestricted point tables with tables of the form
$$
x_i=\left(\bigoplus_{j\in i} z_j,\ \eta_i\right),
$$
where $z$ is an arbitrary $m$-bit string and the second coordinates $\eta_i$ are unrestricted. Exact answering costs one bit in either case. Certification costs $n+1$ and $m+1$ bits respectively. For the upper bounds store $\theta$ and the first-coordinate table or its seed. The seed is recoverable from singleton windows by checking which first-coordinate pair contains a nonerased value. For the lower bounds project onto all $n$ unrestricted windows or the $m$ singleton windows. On $a$ such windows every one of $2\cdot4^a$ signed point assignments is attainable; each label covers at most $2^a$ by Proposition 8.

Under independent uniform choices of the free variables, any two different parity coordinates are independent fair bits because their nonzero coefficient vectors over $\mathbb F_2$ are distinct. For $m\ge2$ the two archives consequently match on every pair of full window rows together with all fresh bits and answers. At 31 windows the exact certificate costs are nevertheless 32 and 6 bits. Every pair of histories with the same $\theta$ has a joint witness at each window. Three histories can destroy that possibility. The [sealed-archive development](https://github.com/20171806011/EM-FloatFormer/blob/0c5effd6b618043e8245bc9a2c0d2292e2356c6b/research/causal-traceable-proof-memory/README.md) makes the support and sampling assumptions explicit.

### 8.1. Limits of the deterministic comparison

Three changes in the question alter what it means for evidence to be usable. The following comparisons come from separate models; they are not deductions from (2).

**Which claims have to hold together?** A [private randomized archive](https://github.com/20171806011/EM-FloatFormer/blob/2b33c0e51429b5ffddf1721de234b37101902e6e/research/causal-private-traceability/README.md) with 175 unrestricted windows needs 173 old bits for a 99% witness guarantee separately at each window, with answers always correct. Requiring one record to pass all windows together with probability at least 99% costs 176 installed bits even with a free shared seed. In a [seven-window decoder](https://github.com/20171806011/EM-FloatFormer/blob/506f6d459938a51e873194105b0fde89cc04b432/research/causal-tight-traceability/README.md), separate code choices conditioned on the fresh table pass a 75% test, while a single old encoder forced to work before that table is known can be held to at most 50% on some question and fresh outcome. An analogous distinction appears in [timing calibration](https://github.com/20171806011/EM-FloatFormer/blob/4045bd76a3af00517bd55d5086910fbae8e4e1d2/research/causal-prospective-lineage/README.md): equal capture, release and latency marginals can give different probabilities that the *same* receipt is both fresh and available on time.

**What counts as useful information?** With worst regret over public prices for a single optional read, [a full-support example](https://github.com/20171806011/EM-FloatFormer/blob/d7e9b2fd7b9ec3b8ae7a617d338d44b04df7fc94/research/causal-rare-receipts/README.md) makes every pair of histories compatible at a given tolerance while still requiring $\lceil n/2\rceil$ labels for $n$ histories. In the [equal-informed-saving model](https://github.com/20171806011/EM-FloatFormer/blob/0f874f6a6f80d67bda3b16139e5a3e747b44588f/research/causal-receipt-dimension/README.md) with a fair hidden bit, squared forecast loss and $k\ge3$ possible receipt labels, the sharp witness size is $k+1$, dropping to $k$ for exactly identical receipt masses. Under a different loss allowing abstention, [a costed evidence example](https://github.com/20171806011/EM-FloatFormer/blob/e5d6d8a6ad508229652fff37712fa2cccedec0b1/research/causal-costed-evidence-order/README.md) reverses the preferred single sensor when one old answer is retained. A [two-mechanism example](https://github.com/20171806011/EM-FloatFormer/blob/b39d472f057f7bbb8a72460891849c147b26bb90/research/causal-reference-quotient/README.md) instead separates an intervention that no passive record can replace below a risk threshold from the memory needed to use that intervention online.

**What is priced?** In a [normalized clock model](https://github.com/20171806011/EM-FloatFormer/blob/943d939861575313627f421b95977f3c1257c755/research/causal-evidence-clock-energy/README.md), erasure feedback can save mean energy where a pathwise cap gives no advantage. In a [graded two-read experiment](https://github.com/20171806011/EM-FloatFormer/blob/5b78fb3e37ec5ab71ef520df7840e3e5d57576eb/research/causal-graded-evidence-clock/README.md), fixing the same stopping decisions and an expected loss cap of $1111/9720$ still permits an expected cost change from $85/18$ to $40/9$ by timing the second read according to the first. Both policies average $5/3$ reads. A [different calibration](https://github.com/20171806011/EM-FloatFormer/blob/cc056db1bd140123a3b0864de99083f13fdb1844/research/causal-hard-energy-evidence/README.md) gives a strict pathwise energy separation. These costs use a stipulated duration law, not measured joules. Similarly, the [fractional-center gap](https://github.com/20171806011/EM-FloatFormer/blob/f7308d2f901bcf6957d85a4db38a525ae07f326a/research/causal-physical-margin/README.md) and the [placement of write capacity](https://github.com/20171806011/EM-FloatFormer/blob/54686208a0ef497dfcc2d2aa735e59fbf3bc6e1e/research/causal-timed-capacity/README.md) address indivisible output changes. A fractional center or a count of total slots need not describe any available action at the required tick.

## 9. Verification, interpretation and limits

The main results require a deterministic zero-error program, full knowledge of the allowed family, public timing and exactly the stated read and write ports. In particular, (2) does not price choosing the rescan set from a label, adapting that set to new answers, noisy readback, limited table size or bounded within-stage work. The formula computes a minimum alphabet size; it does not give a small decoder circuit. A mutable external process can also break the identity between a late repair and the original bit. No claim about such a process follows from the static board.

The main methodological consequence is specific. Decide first what the next stage has to *do* on a shared observation. If a common repair suffices, count covers as in (5). If the required answers and repairs jointly force identification, count distinct realizable observations as in (1). In the full layer, (2) replaces an exponential family of subset tests with one test per possible visible weight. This is stronger than counting all observations once, and weaker than a general theorem for agents acting in arbitrary worlds.

### 9.1. Formal proof ledger

The links below point to fixed revisions of the research records. Counts include named lemmas and reused dependencies; they must not be summed as new theorems. They describe the recorded Lean runs, not an independent formalization of this manuscript. The proofs above restate the mathematics; the height integral in Section 3 is presented as an integer sum in Lean, and the successful-path argument in Section 6 is implemented by induction on programs and a separate full-layer capacity theorem.

| Claim | Pinned formal entry points | Recorded modules / named statements |
|:--|:--|:--|
| Theorems 1–2 | [Device](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/Device.lean), [prefix equivalence](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/PrefixCuts.lean), [price](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/Price.lean) | 20 / 87 for the rescan package |
| Theorem 3 and numerical thresholds | [Separation](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/Separation.lean), [Fixtures](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/Fixtures.lean), [axiom output](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/LEAN.txt), [checker](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/CHECKER.txt) | Same package, not additional |
| Theorem 4, rank equality and 100-position example | [Deploy](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/Deploy.lean), [Ranks](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/Ranks.lean), [Hundred](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/Hundred.lean), [audit](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/AUDIT.md) | 20 / 95 |
| Theorem 5 and the paired-light example | [Compiler](https://github.com/20171806011/EM-FloatFormer/blob/c69ac4bb77931d7298ad5895a49f4acc9c527c7a/research/causal-reset-read/Compiler.lean), [Universal](https://github.com/20171806011/EM-FloatFormer/blob/c69ac4bb77931d7298ad5895a49f4acc9c527c7a/research/causal-reset-read/Universal.lean), [OneMore](https://github.com/20171806011/EM-FloatFormer/blob/c69ac4bb77931d7298ad5895a49f4acc9c527c7a/research/causal-reset-read/OneMore.lean), [audit](https://github.com/20171806011/EM-FloatFormer/blob/c69ac4bb77931d7298ad5895a49f4acc9c527c7a/research/causal-reset-read/AUDIT.md) | 20 / 112 |
| Proposition 6 | [Bellman](https://github.com/20171806011/EM-FloatFormer/blob/0f96eafe1d3fabec8f52f389c900bd68f0156799/research/causal-active-test-calendar/Bellman.lean), [audit](https://github.com/20171806011/EM-FloatFormer/blob/0f96eafe1d3fabec8f52f389c900bd68f0156799/research/causal-active-test-calendar/AUDIT.md) | 46 / 311, of which 16 / 105 additional |
| Theorem 7 | [Frontier](https://github.com/20171806011/EM-FloatFormer/blob/abfe6792fd2087609b6355560a9827f9aaf1d155/research/causal-board-readback/Frontier.lean), [audit](https://github.com/20171806011/EM-FloatFormer/blob/abfe6792fd2087609b6355560a9827f9aaf1d155/research/causal-board-readback/AUDIT.md) | 50 / 350, of which 12 / 88 additional |
| Fixed faults | [ErasureLaw](https://github.com/20171806011/EM-FloatFormer/blob/13783f5677d473e0e876d936a3e98bfffe7d8a82/research/causal-erasure-calendar/ErasureLaw.lean), [audit](https://github.com/20171806011/EM-FloatFormer/blob/13783f5677d473e0e876d936a3e98bfffe7d8a82/research/causal-erasure-calendar/AUDIT.md) | 57 / 393, of which 12 / 87 additional |
| Proposition 8 and the two archives | [Common](https://github.com/20171806011/EM-FloatFormer/blob/0c5effd6b618043e8245bc9a2c0d2292e2356c6b/research/causal-traceable-proof-memory/Common.lean), [Windows](https://github.com/20171806011/EM-FloatFormer/blob/0c5effd6b618043e8245bc9a2c0d2292e2356c6b/research/causal-traceable-proof-memory/Windows.lean), [Matched](https://github.com/20171806011/EM-FloatFormer/blob/0c5effd6b618043e8245bc9a2c0d2292e2356c6b/research/causal-traceable-proof-memory/Matched.lean) | 7 / 49 |

The rescan package checks the finite Hall theorem separately against a pinned Mathlib source. Its [audit](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/AUDIT.md) specifies the accepted axiom dependencies, `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. The [integer check](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/EXACT.json) covers 17,234 full-layer parameter choices and 15,950 restricted-family cases. The $m=20$ computation and conversions from alphabet size to bits are elementary numerical consequences. The archive's matched-law proof formalizes a permutation; the implication for uniform probabilities is a written corollary. Section 8.1 reports contextual results with their own linked scopes. No Lean verification of a Python interpreter, real hardware or this English text is implied.

### 9.2. Reproducing the main calculation

From a local checkout containing the cited commit, extract the rescan directory into an empty working directory. Use the prepared toolchain described in the [pinned README](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/README.md): Python 3.12, Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The toolchain root contains `lean-4.36.0-linux` and `mathlib4` with its prebuilt dependencies.

~~~bash
rev=368e7d201c801156205c29aef1a06a866064ffe6
pkg=research/causal-partial-rescan
work=$(mktemp -d)
git archive "$rev" "$pkg" | tar -x -C "$work"
cd "$work/$pkg"
sha256sum -c SHA256SUMS
M2_TOOLS=/absolute/toolchain/root bash replay.sh
~~~

The replay runs the physical matching and exact arithmetic checks, rebuilds the local Lean modules and the indicated finite Hall module, runs `leanchecker`, and compares the recorded outputs. It does not rebuild all of Mathlib. For a quick independent evaluation of (2) after checking feasibility, the following uses only integer arithmetic.

~~~python
from math import comb

def labels(k, s, p, r, late, extra):
    assert 0 <= p <= k and 0 <= s <= k and min(r, late, extra) >= 0
    u = max(0, s - late)
    if r < u or late < min(p, s):
        return None
    h = min(extra, r - u)
    demand = receipts = best = 0
    for i in range(min(p, s) + 1):
        demand += comb(p, i) * comb(k - p, s - i)
        if i <= h:
            receipts += comb(p, i)
        best = max(best, (demand + receipts - 1) // receipts)
    return best

assert labels(31, 8, 22, 8, 8, 8) == 125
assert labels(1220, 20, 1200, 20, 20, 20) == 184613
assert [labels(6, 3, p, r, late, 2)
        for p in (2, 3) for r, late in ((3, 2), (1, 4))] == [6, 7, None, 5]
~~~

## References

1. P. Hall. [On Representatives of Subsets](https://doi.org/10.1112/jlms/s1-10.37.26). *Journal of the London Mathematical Society* s1-10 (1935), 26–30.
2. P. Turán. [On the theory of graphs](https://doi.org/10.4064/cm-3-1-19-30). *Colloquium Mathematicum* 3 (1954), 19–30.
3. R. L. Rivest and A. Shamir. [How to Reuse a “Write-Once” Memory](https://people.csail.mit.edu/rivest/pubs/RS82c.pdf). *Information and Control* 55 (1982), 1–19.

**Primary research records.** The central derivations and program evidence are archived separately: [fixed partial rescan](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/README.md), [repair obligations after a memory flush](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/README.md), [destructive-read calendars](https://github.com/20171806011/EM-FloatFormer/blob/c69ac4bb77931d7298ad5895a49f4acc9c527c7a/research/causal-reset-read/README.md), and [priced board readback](https://github.com/20171806011/EM-FloatFormer/blob/abfe6792fd2087609b6355560a9827f9aaf1d155/research/causal-board-readback/README.md). Each link fixes the revision rather than relying on the current state of a branch.
