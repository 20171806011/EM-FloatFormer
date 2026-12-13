# The integer inverse is a closed vertex-neighbourhood problem

Write $Q_d=\{0,1\}^d$, with Hamming distance. Throughout, $N[S]=\{v:\exists w\in S,\ d_H(v,w)\le1\}$ is **closed**. Thus $N[\emptyset]=\emptyset$. There is one vertex in dimension zero.

## 1. Two separate recurrences

The [game](GAME.md) gives the integer stopping charge

$$
 c_0(n)=0,\qquad c_{t+1}(n)=\min_{i+j=n}\max\{|i-j|,c_t(i)+c_t(j)\}.
$$

Independently, take the two coordinate sections $S_0,S_1$ of a vertex family in $Q_{d+1}$. The sections of its closed neighbourhood are

$$
 N[S_0]\cup S_1,\qquad N[S_1]\cup S_0.
$$

Each union is at least as large as its larger operand. This motivates a **number**, not yet presumed to be a graph minimum:

$$
 J_0(b)=b,\qquad J_{d+1}(b)=\min_{x+y=b}
 \big\{\max(J_d(x),y)+\max(J_d(y),x)\big\}.
$$

All splits in both recurrences range over nonnegative integers, initially without a subcube capacity constraint. By induction on the section formula, $|N[S]|\ge J_d(|S|)$ for every family. This lower bound alone does not prove simultaneous attainment of the two maxima.

The basic facts $J_d(0)=0$, $J_d(b)\ge b$, $J_d(1)=d+1$ and monotonicity follow by induction. For monotonicity, shrink a minimizing pair for the larger argument componentwise to any desired smaller sum. See [Neighbor](Neighbor.lean).

## 2. Parity and the inverse

For $t\ge1$, $0\le c_t(n)\le n$ and $c_t(n)\equiv n\pmod 2$. At $t=1$ this follows by nearest halving. Thereafter both arguments of the maximum have the parity of the parent count and are at most that count. The parity statement need not hold at $t=0$.

For **every** $d,n,b\ge0$,

$$
 \boxed{c_{d+1}(n)+2b\le n\quad\Longleftrightarrow\quad b+J_d(b)\le n.} \tag{1}
$$

At $d=0$ either side means $2b\le n$. In the induction step the left side at $d+1$ requires a split $i+j=n$ with

$$
 i,j\ge b,\qquad c_{d+1}(i)+c_{d+1}(j)+2b\le n.
$$

By parity, $(i-c_{d+1}(i))/2$ and $(j-c_{d+1}(j))/2$ are nonnegative **integers**. They sum to at least $b$ iff they can accommodate integers $x,y$ with $x+y=b$. Apply (1) in the children. Their necessary and sufficient sizes are

$$
 i\ge x+\max(J_d(x),y),\qquad
 j\ge y+\max(J_d(y),x).
$$

These enforce $i,j\ge b$ too. Adding and minimizing gives the other recurrence; any spare mass can be assigned to a child. The integer feasibility step is [ibill_iff](Integer.lean); the inverse is [inverse_bridge](Bridge.lean).

Define the minority and majority section sizes

$$
 H_d(n)=\max\{y:y+J_d(y)\le n\}=\frac{n-c_{d+1}(n)}2,\qquad
 L_d(n)=n-H_d(n).
$$

In the Lean sources these are `high` and `low`, referring to a present and absent coordinate, respectively. Both are nondecreasing: $H_d$ increases by at most one per unit since $y+J_d(y)$ is strictly increasing. We have

$$
 J_d(H_d(n))\le L_d(n),\quad H_d(n)\le L_d(n),\qquad
 (L_d,H_d)(J_d(x)+x)=(J_d(x),x). \tag{2}
$$

In particular $L_d(n)$ is the least $X$ in any split $X+Y=n$ satisfying $J_d(Y)\le X$. See [Threshold](Threshold.lean).

## 3. Overflow is a shift, not truncation

For all $b\ge0$,

$$
 J_d(b+2^d)=J_d(b)+2^d,\qquad
 c_{d+1}(b+2^{d+1})=c_{d+1}(b). \tag{3}
$$

The first statement starts with $J_0(b)=b$. Suppose it holds for dimension $d$ and set $M=2^d$. Shift both entries in an optimal split of $b$ by $M$ for the upper bound at $b+2M$. Conversely, in a minimizing split of $b+2M$, subtract $M$ from both entries if possible. If one entry is smaller than $M$, the other, say $x$, is at least $b+M$. The cost is at least

$$
 J_d(x)+x\ge J_d(b)+b+2M\ge J_{d+1}(b)+2M,
$$

where the last inequality uses the split $(b,0)$. This covers highly asymmetric overflow. Now $J_d(2^d)=2^d$, and the threshold defining $H_d$ shifts by $2^d$ when its argument shifts by $2^{d+1}$: check the last feasible index and the next one. This proves the second statement.

For $b\le2M$, bounded splits suffice in dimension $d+1$. An oversize section costs at least $2M$; it can be replaced by $(M,b-M)$ of cost exactly $2M$. Equivalently, (2), monotonicity and the full-cube endpoint guarantee the canonical split fits. No family larger than a cube is claimed to exist.

Some endpoints for $t\ge1$:

* $c_t(0)=c_t(2^t)=0$. More generally $c_t(n)=0$ iff $2^t\mid n$: zero forces equal child counts and both child charges zero, and the converse follows by splitting equally.
* $c_t(n)=n$ iff $n\le t$, by testing $b=1$ in (1).
* For $a,b\ge0$, the inequality $c_{d+1}(a+b)+2b\le a+b$ also handles $a<b$ correctly. Replacing it by a truncated natural-number subtraction would be wrong.

## 4. Why a stable split attains the minimum

Put $(x,y)=(L_d(n),H_d(n))$. Then

$$
 \boxed{J_{d+1}(n)=J_d(x)+x.} \tag{4}
$$

At the canonical split the displayed cost follows from (2). Every split $X\ge Y$ with $J_d(Y)\le X$ costs $J_d(X)+X\ge J_d(x)+x$. The only issue is a split that has not absorbed the smaller section's neighbourhood.

Induct on $d$; at zero every sorted split is already stable. In the remaining case $d\ge1$, $Y\le X\le J_d(Y)$, set $A=J_{d-1}$ and take the two lower-dimensional canonical splits

$$
 X=a+b,\qquad Y=c+e.
$$

Then $A(b)\le a$, $A(e)\le c$, $a\ge c$, and by induction $J_d(X)=A(a)+a$, $J_d(Y)=A(c)+c$. We have $b\le c$: otherwise $a\ge A(b)\ge A(c)$ would force $X>A(c)+c$. Also $a\le A(c)$ by monotonicity of $L_{d-1}$ and (2) at $X\le A(c)+c$.

Transpose the two-by-two array, giving $X'=a+c$, $Y'=b+e$. The defining minimization gives

$$
 \begin{aligned}
 J_d(Y')&\le\max(A(b),e)+\max(A(e),b)\le a+c,\\
 J_d(X')&\le\max(A(a),c)+\max(A(c),a)=A(a)+A(c).
 \end{aligned}
$$

The new split is stable, and its cost $J_d(X')+X'$ is at most $J_d(X)+J_d(Y)$, the original cost. This closes the induction. See [Transpose](Transpose.lean). It is not assumed that *every* minimizing split is stable.

## 5. The graph minimum is attained, with nested neighbourhoods

Construct $I_d(n)$ recursively for $0\le n\le2^d$. Use the empty family and singleton in $Q_0$. In dimension $d+1$, take the absent and present sections $I_d(L_d(n))$ and $I_d(H_d(n))$. They fit, have total size $n$ and are nested as $n$ increases. In fact

$$
 N[I_d(n)]=I_d(J_d(n)).
$$

For the induction step, the neighbourhood sections of the parent are $I_d(J_d(x))$ and $I_d(x)$: in the first union the smaller section is absorbed by the neighbourhood of the larger, and in the second use $J_d(y)\le x$. Equations (4) and (2) say these are exactly the sections of $I_{d+1}(J_{d+1}(n))$.

Combined with the arbitrary-family lower bound, this proves

$$
 J_d(b)=\min_{S\subseteq Q_d,\ |S|=b}|N[S]|,\qquad 0\le b\le2^d.
$$

The [Cube](Cube.lean) definitions use Boolean tuples and arbitrary Boolean characteristic functions. `ball_spec` verifies closed Hamming distance at most one. [Extremal](Extremal.lean) proves `segment_optimal` and `inverse_geometric` using no graph inequality as an axiom or input hypothesis.

## 6. Identification with the classical ordering

Order subsets by size and, within a size, earlier if they contain the least element of the symmetric difference. Regard the split bit as the **last** coordinate $d+1$. The two sections of an initial segment are initial segments of the order on $[d]$. Call them $X,Y$ with counts $x,y$, absent and present.

By deletion and by replacing the last coordinate with a smaller one, $N[Y]\subseteq X$. By induction on dimension this says $J_d(y)\le x$. If $Y$ is not full, let $R$ be the first omitted set on its side, before adjoining $d+1$. Then $X\subseteq N[Y\cup\{R\}]$:

* Sets in $X$ smaller than $R$ already lie in that extended segment. A set of size $|R|$ has a deletion in it, unless empty, in which case it is included.
* A larger set in $X$ can have size only $|R|+1$. Since it precedes $R\cup\{d+1\}$, deleting its largest element gives an increasing list lexicographically no later than $R$.

Thus $x\le J_d(y+1)$, excluding the next minority count $y+1$ at total size $x+y$. If $Y$ is full there is nothing to add. These are precisely the thresholds (2). This identifies the nested construction with simplicial initial segments; it is not a uniqueness assertion about other minimizers.

**Context.** The classical result is L. H. Harper, [*Optimal numberings and isoperimetric problems on graphs*](https://doi.org/10.1016/S0021-9800%2866%2980059-5), J. Combinatorial Theory **1** (1966), 385–393. The closed-neighbourhood formulation and the lex convention here agree with [Räty, Theorem 1, pp. 1–2](https://arxiv.org/pdf/1806.11061#page=2). For the external vertex boundary convention see [Keevash and Long, p. 1](https://people.maths.ox.ac.uk/keevash/papers/VIP.pdf#page=1); subtract the family size. The proof above is self-contained. No priority claim is made for the graph result, ordering, or their recurrences.
