# How many complete plans?

Use the [normalized model](MODEL.md). Let $K\ge1$, $N=2K$, $b=1/s$, $s\ge2$. A lottery here may specify arbitrary new probabilities at each posted price list. All assignments below pair the two contingent receipt branches **before** counting plans.

## 1. Any strict improvement: exact threshold

For both support at most $K$ and uniform $K$-outcome seeds,
$$
D<U\qquad\Longleftrightarrow\qquad s\le2K .
$$
If $s>N$, at the [free private-key list](TAPE.md#1-free-private-keys) a collection of $K$ plans can target at most $N$ distinct free keys across the two branches. An omitted member cannot have positive saving: its free keys are never bought, and a paid action cannot save more than its charge. Since informed saving is one, this gives the lower bound. Immediate fair stop proves the upper bound one at every price list.

Conversely suppose $s\le N$. Here is an explicit **uniform** margin, not just a strict inequality at each list. Put $z=1/N$, $L=1-z^2$. If $\max_i W_i\le1-z^2/2$, stop. Otherwise call a member active if $W_i>L$. Fill $N$ cells with active members, using each at least once. This is possible since the maximum is active. For each active $i$ put
$$
a_i=W_i-L>0,\qquad x_i=a_i/(2z).
$$
Then $a_i\le z^2$, $x_i^2\le a_i/4$ and $W_i>3/4$. Both branches of its informed plan are profitable. Pair the cells arbitrarily and use the favorable orientation of [MODEL.md](MODEL.md). With each cell of mass $z$, (1) gives
$$
G_h\ge L-1+\sum_i q_i(a_i-x_i^2)+2q_hx_h.
$$
An unassigned member has $W_h\le L$; any assigned member has $2q_hx_h\ge a_h$. The sum is at least $z\max_i a_i/2>z^3/4$ from one occurrence of the best member. Thus normalized regret is at most $1-z^3/4$ uniformly, including the initial stop case. Only the existence of some strict margin is asserted to be sharp.

For a fixed deterministic encoder of an ambient population of $n$ members this gives an exact count: there exists a common tolerance strictly below $U$ with one policy per name iff the largest block has size at most $2K$. The fewest names for **some** such tolerance is $\lceil n/(2K)\rceil$. This does not characterize the number at every smaller tolerance.

## 2. Matching the unrestricted value

Let $L_*(s)$ be the smallest support budget that attains the unrestricted all-price value $U(1-b^2)$. We prove
$$
\boxed{\lceil s/2\rceil\le L_*(s)\le\lfloor s/2\rfloor+1.}
$$
The lower bound is immediate from Section 1. For $s=2$, a single plan is the same as a one-outcome uniform source, which fails by [the finite-source obstruction](TAPE.md); thus $L_*(2)=2$. For every odd $s\ge3$ the displayed bounds coincide. For even $s\ge4$ this argument leaves one atom unresolved.

If all $W_i\le1-b^2$, stop. Otherwise $c<b^2$. Compute the probabilities $p_i$ from strip (2) of [MODEL.md](MODEL.md). Work on the positive $p_i$'s, called live below. Group them into pairs and singles. A pair $i,j$ becomes **one** plan of mass $p_i+p_j$, assigning one branch to each. A single becomes one plan of mass $p_i$, assigning both branches to itself. The actual masses on members are therefore $q_i=q_j=(p_i+p_j)/2$ on a pair and $q_i=p_i$ on a single.

Use the compensated amplitude $x_i=p_i^2/q_i$. For a live member with $W_i=0$, $p_i$ is minimal among all members, so $x_i\le p_i\le b$. We have $c<b^2\le(1-b)^2$, which validates the paid-entrance charge even if the member stops at its assigned branch. Orient each pair to minimize its total charge. Formula (3) now applies with zero omitted-mass term.

### Pairing loss and available reserve

Define for $p\ge0$
$$
F(p)=(p-b)^2(p+2b),\qquad H(p)=(p-b)^2(p+b).
$$
Then $0\le H\le F$ and $\sum_i F(p_i)=\sum_i p_i^3-b^2$, summing also over any zero probabilities. Relative to leaving two weights $p,q>0$ single, pairing them loses
$$
\begin{aligned}
P(p,q)&=p^3+q^3-2m(p^2+q^2)+(p^4+q^4)/m,\qquad m=(p+q)/2\\
&=\left[2(p+q)-\frac{pq}{p+q}\right](p-q)^2
\le 2(p+q)(p-q)^2 .
\end{aligned}
$$
It suffices to pay all losses from the reserve $\sum_i F(p_i)$. Two bounds make this possible:

1. If $p,q$ are on the same side of $b$ and $p$ is farther away, then
   $P(p,q)\le 2[H(p)-H(q)]$. Indeed
   $H(p)-H(q)-(p+q)(p-q)^2=(p-q)(q-b)(p+2q+b)\ge0$.
2. A crossing of $b$ costs at most $4[F(p)+F(q)]$. In fact
   $2[F(p)+F(q)]-(p+q)(p-q)^2=
   2b(p+q-2b)^2+(p+q)((p-b)^2+(q-b)^2)\ge0$.

An alternating matching of a list pairs consecutive items starting at its first position, or starting at its second position, leaving unmatched endpoints as singles. The two alternatives together use each consecutive edge once.

### General bound, including zero weights

Separate live weights into a high list $p\ge b$ and a low list $p<b$, each ordered by decreasing distance from $b$. Use two alternatives: start pairing the high list at position one and the low list at position two; or reverse those choices. By the same-side bound, the sum of losses of both alternatives is at most twice the sum of the $H$ values at their two far ends (ignore an empty list). This is at most twice the total reserve. The cheaper alternative is valid.

If there are $l$ live weights, each alternative uses at most $\lfloor l/2\rfloor+1$ groups. An odd-length list leaves one single, an even nonempty list leaves zero or two. Starting the two lists oppositely prevents both even lists from leaving two. This proves the stated upper bound for even $s$ and for odd $s$ with at least one zero weight.

### Removing the extra group when all $s$ weights are live and $s$ is odd

The target is $(s+1)/2$ groups. If all $p_i=b$, any consecutive pairing works. Otherwise there are weights on both sides, with equalities assigned to the high list.

If both sides have at least two members, concatenate the high list from far to near and the low list from near to far. Take the two alternating matchings of this **single** list. Each has exactly one single. For either side write $f$ and $a$ for its farthest and nearest weights. Its internal edges together cost at most $2[H(f)-H(a)]$ by telescoping. Since $F-H=b(p-b)^2$ increases with distance, this is at most $2[F(f)-F(a)]$. The single crossing edge across both matchings costs at most four times the sum of the two nearest $F$'s. Total loss across both alternatives is thus at most twice the sum of the four endpoint $F$'s. These are four distinct entries, so the cheaper matching costs at most the whole reserve.

If one side consists of a single outlier, leave it single and pair the opposite even list consecutively. Let $t$ be the distance of the outlier and $a$ the largest opposite distance. Because $\sum_i(p_i-b)=0$, $t$ is the sum of the opposite distances, so $a\le t$.

- For a **low** outlier, $a\le t\le b$. Total loss is at most $2H(b+a)=2(2b+a)a^2\le6ba^2$. The outlier and the farthest high weight supply at least $F(b-a)+F(b+a)=6ba^2$ since $F(b-t)\ge F(b-a)$.
- For a **high** outlier, $a\le b$. Total loss is at most $2H(b-a)\le4ba^2$. The two corresponding reserves sum to at least $F(b-a)+F(b+a)=6ba^2$.

Here $F$ is nondecreasing with distance along either side on the nonnegative axis, as follows by expansion or differentiation. The budget covers all cases. Consequently the constructed lottery has normalized regret at most $1-b^2$ uniformly in prices. All its positive-mass plans may share a deterministic root choice; the sampled plan can be chosen after the gate receipt with no extra old memory.
