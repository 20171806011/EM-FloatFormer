# One opportunity: the exact price frontier

## Linear strength, discrete geometry

For an event $A$ let $m=|A|$, $P(A)$ be its unnormalized value with one certain pre replacement, and $Q(A)$ its analogous post value. Put $m_i=|A_i|$, $h=\max_i m_i$. The recursion is

$$
P(A)=\max\{\textstyle\sum_i P(A_i),3h\},\qquad
Q(A)=\textstyle\sum_i\max\{Q(A_i),h\}.
$$

Both are the indicator at a leaf. At any $0\le u\le1$ the two respective totals are exactly

$$
m+u(P(A)-m),\qquad m+u(Q(A)-m).
$$

Indeed, the pre alternatives interpolate from the same baseline $m$. The post alternatives at proposal $i$ interpolate from the same baseline $m_i$; sum their maxima. The induction also gives $m\le P(A)\le Q(A)$, since $\sum_i\max\{Q_i,h\}$ dominates both $\sum_i P_i$ and $3h$. See [Single.lean](Single.lean).

## A checkable lower certificate

At depth $t$ propose lower tables $p_t(m),q_t(m)$ for $P,Q$, indexed from zero. At depth zero both return $m$. At depth one both rows are $(0,3,3,3)$. At depth two and three the rows are:

```text
p2 = 0 3 6 6 6 9 9 9 9 9
q2 = 0 5 7 8 8 9 9 9 9 9
p3 = 0 3 6 9 9 12 12 12 12 15 18 18 18 21 21 21 24 24 24 24 24 27 27 27 27 27 27 27
q3 = 0 7 11 14 16 17 18 19 20 21 22 23 24 24 25 25 25 26 26 26 26 27 27 27 27 27 27 27
```

For each ordered triple $v$ of legal child sizes, write $m=\sum v_i$ and $h=\max v_i$. The finite checks at steps $t=0,1,2$ are just

$$
p_{t+1}(m)\le a_t(v)=\max\{\textstyle\sum_i p_t(v_i),3h\},
\quad q_{t+1}(m)\le b_t(v)=\textstyle\sum_i\max\{q_t(v_i),h\}.
$$

There are respectively 8, 64 and 1,000 triples. The inequalities lift to all events by the monotonicity of the two recursions. There is **no** substitution of a fictitious child that jointly attains the two lower bounds. Now at $t=3$ test $v=(i,j,27-i-j)$ for all 406 ordered feasible choices. The conclusion, with $\succeq$ denoting coordinatewise greater than or equal, is

$$
 (a_3(v),b_3(v))\succeq(42,63)
 \quad\text{or}\quad\succeq(45,61)
 \quad\text{or}\quad\succeq(48,60).
$$

[Bounds.lean](Bounds.lean) checks these finite inequalities in the kernel and transfers them. The CPU route instead enumerates attainable child price pairs and finds **88** distinct root pairs at mass 27. The ordered lower-bound test gives the same minimal frontier.

## Realizing the frontier

Write $[A,B,C]$ for a node with the indicated children. Let $e(i,j,k)$ have depth two, accepting the first $i,j,k$ letters in the respective last-position sections. Define

| Symbol | Tree | Symbol | Tree |
|---|---|---|---|
| $e_0$ | $e(0,0,0)$ | $e_1$ | $e(0,0,1)$ |
| $e_4$ | $e(0,2,2)$ | $e_5$ | $e(0,2,3)$ |
| $e_6$ | $e(2,2,2)$ | $e'_6$ | $e(0,3,3)$ |
| $e_7$ | $e(2,2,3)$ | $e_8$ | $e(2,3,3)$ |

The subscript is the number of accepted words. Build the depth-three blocks

$$
\begin{array}{ll}
B_5=[e_0,e_1,e_4],&B_6=[e_1,e_1,e_4],\\
B_8=[e_0,e_4,e_4],&B_{11}=[e_1,e_4,e_6],\\
B_{15}=[e_4,e_4,e_7],&B_{16}=[e_4,e_4,e_8],\\
B'_{11}=[e_0,e_5,e'_6].&
\end{array}
$$

Direct substitution gives:

| Name | Event | Mass | $P$ | $Q$ |
|---|---|---:|---:|---:|
| L | $[B_8,B_8,B_{11}]$ | 27 | 42 | 63 |
| M | $[B_6,B_6,B_{15}]$ | 27 | 45 | 61 |
| R | $[B_5,B_6,B_{16}]$ | 27 | 48 | 60 |
| Twin | $[B_8,B_8,B'_{11}]$ | 27 | 42 | 64 |

The first three events are pairwise incomparable and attain the lower certificate. Twin is intentionally dominated here; it will separate two modes [on a fixed event](CROSSING.md). [Witness.lean](Witness.lean) and [Twin.lean](Twin.lean) kernel-check the counts.

At depths one through three the events accepting just one of three letters, $e(0,1,2)$, and $[e_1,e_4,e_4]$ attain the two lower tables simultaneously at fair mass $1/3$. The ratios of the **separate minimum gains** post/pre at depths 1–4 for positive $u$ are therefore $1,5/3,2,11/5$. At depth four no event gives both minima. The individual gains are $(15u/81,33u/81)$ when listed separately. They must not be put together as an attainable pair.

## Choosing the timing before or after a public lottery

Fix $u>0$. A designer picks an event or commits to a finite lottery on events of mass 27. A mode selector chooses either one pre or one post. The controller always learns the realized event and mode before the game, and optimizes for that event. Regret is controlled success minus the best separate minimum for the selected mode. Larger is worse for the designer.

In units of $u/81$, the possible regret pairs $(x,y)$ are bounded below, coordinatewise, by one of $(0,3),(3,1),(6,0)$. All three are attained. Consequently:

* If the mode can depend on the realized public draw, $\mathbb E\max(x,y)\ge3$, attained by a pure L or M. This gives $u/27$.
* If the mode must be chosen with knowledge of the lottery but **before** the draw, $2x+3y\ge9$ for every event, so $\max(\mathbb E x,\mathbb E y)\ge9/5$. Draw L with probability $2/5$ and M otherwise; the two expected regrets both equal $9/5$. This gives $u/45$.

For a fixed weight $\alpha$ on pre regret, take the minimum of the three affine costs $3(1-\alpha),1+2\alpha,6\alpha$. The preferred event switches from R to M at $1/4$ and from M to L at $2/5$, with ties at the switches. This weight is not the strength $u$. At $u=0$ all regrets vanish. [Regret.lean](Regret.lean) proves the two timing results over arbitrary finite convex mixtures. The weighted-envelope description follows from the three displayed costs.
