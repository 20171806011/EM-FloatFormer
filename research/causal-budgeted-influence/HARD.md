# Full control: an exact two-budget composition law

In this section $\lambda=1$ only. A pre move determines the output before a proposal. A post move can change the proposal after it is seen. The budgets are separate, pathwise upper bounds. All sections of a tree correspond to the next bit in the observation order. The numerical statements below use nonnegative integers.

## 1. The two operations

For an event in $n$ bits with $m$ successful leaves define the worst-case value
$$
 W(n,r,s,m)=\min_{|A|=m} V_{r,s}(A).
$$
Here $\min$ is over all events of that size and the controller sees the event specification first. For a fixed event the answer remains the Bellman value, not the size-only minimum.

Let $Q_n(m)$ be the minimum size of a **closed** one-step Hamming neighbourhood of a family of $m$ vertices. Let $P_n(m)$, for $n\ge1$, be the size of the zero section at the **last labelled coordinate** in the first $m$ subsets of $[n]$ by increasing cardinality, breaking ties lexicographically by increasing element list. Read coordinates $n,n-1,\ldots,1$. For example $P_3(4)=3$, $Q_3(4)=7$. The empty and full families are allowed, including the zero-dimensional cube.

With $d=n-\min(n,r)$, let $P_{n\to d}$ mean application of $P_n,P_{n-1},\ldots,P_{d+1}$ in that order, the identity if $n=d$. Then
$$
 \boxed{W(n,r,s,m)=2^{-d}Q_d^{\,s}\big(P_{n\to d}(m)\big).}
$$
Here $Q^s$ means composition, not exponentiation of the count. There is a commuting square
$$
 P_n Q_n=Q_{n-1}P_n .
$$
Thus applying the post enlargements at the original dimension and then projecting gives the same answer. A **single event** attains the minimum for every $r,s$: the stated initial segment. This is a statement about the optimum over events, not free interchange of operations on a fixed arbitrary event. When $r+s\ge n$ the value is one for $m>0$ and zero for $m=0$.

## 2. The scalar identities behind the formula

We derive the identities without importing a graph inequality as a hypothesis. Initially extend the following numerical recurrences to all nonnegative integer arguments:
$$
 \begin{aligned}
 Q_0(m)&=m,&
 Q_{d+1}(m)&=\min_{i+j=m}[\max(Q_d(i),j)+\max(Q_d(j),i)],\\
 c_0(m)&=0,&
 c_{d+1}(m)&=\min_{i+j=m}\max\{|i-j|, c_d(i)+c_d(j)\}.
 \end{aligned}
$$
The symbol $Q$ is provisionally a number. The geometric interpretation follows below. It is nondecreasing (shrink the split coordinatewise) and at least its argument. Its empty value is zero and $Q_d(2^d)=2^d$ by splitting at equal halves and using the lower bound.

Define $H_d(m)=\max\{j:Q_d(j)+j\le m\}$ and $L_d(m)=m-H_d(m)$. Thus $Q_d(H_d(m))\le L_d(m)$, $H_d\le L_d$, and both are nondecreasing since $j+Q_d(j)$ is strictly increasing. Also
$$
 (L_d,H_d)(Q_d(j)+j)=(Q_d(j),j).
$$
Each fits inside $2^d$ when $m\le2^{d+1}$ by monotonicity and the endpoint. The mixed law uses $P_{d+1}=L_d$.

**Inversion.** We have $c_{d+1}(m)+2H_d(m)=m$. Indeed the integer charge $c_{d+1}(m)$ lies in $[0,m]$ and has the parity of $m$, first by nearest halving and then by induction. At $d=0$, $c_1(m)+2b\le m$ iff $2b\le m$. At the next dimension this charge inequality requires child counts $i+j=m$, both at least $b$, whose child capacities $(i-c_{d+1}(i))/2,(j-c_{d+1}(j))/2$ sum to at least $b$. Split $b=x+y$ within these capacities. Induction makes the two required sizes
$$
 i\ge x+\max(Q_d(x),y),\qquad
 j\ge y+\max(Q_d(y),x).
$$
Spare count may go to either child, so the exact constraint is $m\ge b+Q_{d+1}(b)$. This proves inversion. In particular $2L_d(m)=m+c_{d+1}(m)$. From the defining upper bound on $c$ it follows that
$$
 L_{d+1}(i+j)\le\max\{i,j,L_d(i)+L_d(j)\},\qquad L_0(i+j)\le\max(i,j). \tag{1}
$$

**Stable split.** Put $x=L_d(m)$, $y=H_d(m)$. Then
$$
 Q_{d+1}(m)=Q_d(x)+x,\qquad
 L_d(Q_{d+1}(m))=Q_d(x),\quad H_d(Q_{d+1}(m))=x. \tag{2}
$$
For proof, the canonical split has the stated cost. Any competing $X\ge Y$ with $X+Y=m$ and $Q_d(Y)\le X$ has $X\ge x$ and costs no less. These are all cases for $d=0$. Otherwise $Y\le X\le Q_d(Y)$. For $d\ge1$ write $B=Q_{d-1}$ and take the previous-dimensional canonical splits $X=a+b$, $Y=c+e$. By induction $Q_d(X)=B(a)+a$, $Q_d(Y)=B(c)+c$. We know $B(b)\le a$, $B(e)\le c$, $c\le a$. Also $b\le c$, since otherwise $X>B(c)+c$; and $a\le B(c)$ by applying $L_{d-1}$ to $X\le B(c)+c$. Transposing the two sections gives
$$
 Q_d(b+e)\le a+c,\qquad Q_d(a+c)\le B(a)+B(c)
$$
by the defining recurrence. The resulting split $(a+c,b+e)$ is stable and costs no more than $Q_d(X)+Q_d(Y)$. The first identity follows; the other two follow by inversion of $j\mapsto Q_d(j)+j$. This is the transposition argument in [Transpose.lean](Transpose.lean). All quantities for actual events stay in range, even though allowing unbounded numerical arguments simplifies the algebra.

## 3. Bellman comparison at all budgets

Write $B(n,r,s,m)$ for the proposed right-hand side. It is nondecreasing in $m$. Equations (2) give
$$
 B(n+1,r+1,s,m)=B(n,r,s,L_n(m)),\quad
 B(n,r,s+1,m)=B(n,r,s,Q_n(m)).
$$
At $n=0$ put $B(0,r,s,m)=m$ numerically. At $r=s=0$ use $m/2^n$.

Take two child counts $i,j$ at depth $n$. The formula substituted in the after-observation branch of the Bellman equation gives $E(n,r,s;i,j)$, defined by
$$
 E(n,r,0;i,j)=\tfrac12[B(n,r,0,i)+B(n,r,0,j)],\qquad
 E(n,r,s+1;i,j)=\tfrac12[B(n,r,s,I)+B(n,r,s,J)]
$$
where $I=\max(Q_n(i),j)$ and $J=\max(Q_n(j),i)$. The two terms encode the two keep-or-change decisions **separately**. In particular $Q_n(I)\ge J$ and $Q_n(J)\ge I$, by monotonicity and $Q_n(a)\ge a$. Hence
$$
 E(n,r,s+1;i,j)=E(n,r,s;I,J). \tag{3}
$$
This identity includes $s=0$. For positive $s$, the maximum in each arm collapses since the current section's enlargement covers the other.

Let $K(n,r,s;i,j)$ be $E$ if $r=0$; for $r>0$ take also the maximum with $B(n,r-1,s,i),B(n,r-1,s,j)$. We claim
$$
 B(n+1,r,s,i+j)\le K(n,r,s;i,j). \tag{4}
$$
With no pre, iterate (3), using $Q_{n+1}(i+j)\le I+J$, down to $s=0$ where there is equality. For $r+1$ pre, the case $n=0$ follows from (1). At child depth $n+1$, use (1):
$$
 B(n+2,r+1,s,i+j)
 \le B(n+1,r,s,\max\{i,j,L_n(i)+L_n(j)\}).
$$
The first two choices are covered by spending pre immediately. The sum choice is bounded inductively by $K(n,r,s;L_n(i),L_n(j))$. Its after-observation terms equal those at the current node by the projection formula, and any pre terms are the current pre terms. Thus it too is bounded by $K(n+1,r+1,s;i,j)$. This proves (4).

**Attainment.** For $i=L_n(m)$, $j=H_n(m)$, the after-observation term is at most $B(n+1,r,s,m)$. First take $s=0$. With $r=0$ this is equality. With $r>0$, the comparison reduces by one dimension and one pre, using
$$
 L_{n-1}(H_n(m))\le H_{n-1}(L_n(m)),
$$
which follows by applying $H_{n-1}$ to $Q_n(H_n(m))\le L_n(m)$ and using (2). At $n=0$ the bound is immediate from $H_0\le L_0$. For $s>0$ use (3): $(I,J)$ is exactly $(L_n,H_n)(Q_{n+1}(m))$ by (2). Induction on $s$ finishes the comparison. If a pre term is available, its maximum is exactly the desired $B$ since $i\ge j$. Combined with (4) this proves equality at the canonical split in every case.

Now induct on the event tree: every child value is bounded below by $B$ at its count and the Bellman operation is monotone in all child values. So (4) gives the universal lower bound. Recursively taking the canonical split attains equality at every budget. See [Cascade](Cascade.lean), [Expand](Expand.lean), [Hard](Hard.lean) and the quantifier-level [operational_cascade](Replay.lean).

## 4. Geometric meaning of the common event

The canonical events $I_d(m)$ are nested in $m$. For any $A$ with sections $A_0,A_1$, its closed one-step neighbourhood has sections $N[A_0]\cup A_1$ and $N[A_1]\cup A_0$. Taking maximum cardinalities inside those unions gives exactly the lower-bound recurrence for $Q$. For $I_{d+1}(m)$ the two unions are nested by induction: their sizes are $Q_d(L_d(m))$ and $L_d(m)$. Thus $N[I_{d+1}(m)]=I_{d+1}(Q_{d+1}(m))$ by (2). This proves the geometric statement, including the empty and full endpoints.

To identify these events with the simplicial order, split an initial segment at the largest label. Its zero and one sections $X,Y$ are initial segments in the previous dimension. Deleting the last label or replacing it by any missing smaller label shows $N[Y]\subseteq X$. If $Y$ is not full let $R$ be the first omitted set in its order. Then $X\subseteq N[Y\cup\{R\}]$: sets smaller than $R$ already belong, those of its size have a deletion in the enlarged segment (or are empty), and any larger set in $X$ must have size $|R|+1$ and precede $R$ with the last label appended. Removing its largest element gives a list no later than $R$. Consequently $Q_d(|Y|)\le |X|\le Q_d(|Y|+1)$, excluding the next possible minority count. If $Y$ is full both sections are full. This proves the claimed section sizes and hence the order by induction.

There is also a direct explanation of the upper bound. Feed independent fair bits to all non-pre positions in chronological order. The first $d$ of these proposals always exist. From a successful output delete all pre positions and all but the first $d$ of the other positions, preserving relative order. Renumbering makes surviving labels no larger, so the shortened output belongs to the projected initial segment. At most $s$ of its entries differ from those $d$ fair proposals. Their Hamming-neighbourhood probability is precisely the proposed bound. The argument does not endow the controller with foresight.

For $r=1,s=0$, the excess is $c_n(m)/2^n$. At any strength $\lambda$ one pre simply multiplies this excess by $\lambda$; see [selective_one](Replay.lean). The multiplication is not a general multi-opportunity law.
