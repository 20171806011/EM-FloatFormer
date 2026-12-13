# When does seeing the next symbol count twice?

## Hard intervention budgets, common extremizers, and the price of a predictable audit

**Research draft · 13 December 2026**

## Abstract

A controller can spend an opportunity before seeing a random symbol, or wait until it sees the symbol and pay only if it tries to replace it. Is one opportunity of the second kind worth two of the first? For balanced binary events the answer is yes to leading order after minimizing over events. We give a uniform relative estimate that also covers vanishing replacement strength. At full strength an exact projection and neighbourhood formula supplies a common binary extremizer for all budgets. At partial strength even one advance opportunity and full supply need not share an extremizer. On four ternary symbols two advance opportunities and one reactive opportunity have the same worst-case success probability, $29/54$, at half strength. Yet two fixed events of the same mass rank the budgets in opposite orders at every positive strength. We prove the reversal by finite integer certificates and give a related stopping-time interpretation of the binary projection cost. The scalar asymptotic law, equality of guaranteed values, and substitutability on individual tasks therefore answer distinct questions.

## 1. The order of decisions

Suppose the favourable continuation of a fair binary draw is the right branch. Directing the draw towards that branch with probability $\lambda$ gives it probability $(1+\lambda)/2$. Inspecting the draw first and intervening only on a left proposal gives exactly the same present distribution. But in the second procedure the controller keeps its opportunity on half the paths. Whether this saving matters depends on what remains to be done on those paths.

Three comparisons are needed. First, fix an event and compare two budgets on that event. Second, for each budget take the worst event of a prescribed mass. Third, ask whether the same event attains both worst cases. Equality in the second comparison gives neither pointwise equality in the first nor joint attainment in the third.

The binary pre-observation problem goes back to [Lichtenstein, Linial and Saks](https://doi.org/10.1007/BF02125896), including their discussion of limited bias. The binary after-observation model at certain replacement has a precedent in [Etesami, Gao, Mahloujifar and Mahmoody](https://opencryptology.org/2021/1464). The geometric comparison uses closed vertex neighbourhoods as in [Harper's cube inequality](https://doi.org/10.1016/S0021-9800%2866%2980059-5). At full supply, the set of conditional laws also has the form studied for [generalized Santha–Vazirani sources](https://arxiv.org/abs/1412.6641). We optimize a one-sided event probability under two pathwise budgets. We make no priority claim for the single-budget endpoint results.

### 1.1. Game and normalization

Let $A\subseteq\{0,\ldots,q-1\}^n$, with $q=2$ or $3$. Symbols are proposed independently and uniformly in a fixed order. A controller knows $A$ and the finalized prefix. At each position it chooses one of the following:

* **Pre.** Before seeing the proposal, spend one of $r$ available pre attempts and designate a letter. With probability $\lambda$ the designated letter is used; otherwise the fair proposal is used.
* **Inspect.** See the proposal. Keep it freely, or spend one of $s$ available post attempts to replace it with a designated letter with probability $\lambda$. Failure leaves the proposal in place.

All attempt coins are independent and fresh. A failed attempt is paid for. The limits hold on every path; there is no retry or second mode at the same position. The pre decision can depend on the past, so pre does not mean fixing all intervention times in advance.

Write $V_{r,s}(A)$ for the maximum probability that the finalized word lies in $A$, with $q,n,\lambda$ implicit. Write $v_{r,s}(A)=q^n V_{r,s}(A)$ for the unnormalized total and

$$
W_{q,n}(r,s;m)=\min_{|A|=m}V_{r,s}(A).
$$

The controller may optimize separately for each $A$. A common minimizer is a single event minimizing several such values, not a single policy that must work without knowing the event.

### 1.2. Bellman identity

At a leaf the total is its membership indicator. At an internal node let $A_i$ denote the sections indexed by the finalized symbol. Write $k_i=v_{r,s}(A_i)$, $p_i=v_{r-1,s}(A_i)$ and $z_i=v_{r,s-1}(A_i)$ whenever the indicated budgets exist. The pre and inspection totals are

$$
\begin{aligned}
U&=(1-\lambda)\sum_i p_i+q\lambda\max_i p_i,\\
I&=\sum_i\max\{k_i,(1-\lambda)z_i+\lambda\max_j z_j\}.
\end{aligned}
$$

Omit $U$ if $r=0$ and put $I=\sum_i k_i$ if $s=0$. The total is the maximum of the available alternatives. A post request targeting the proposal itself is redundant because keeping it is free.

**Proof.** Condition on the first decision, then on the proposal when it is inspected. An unsuccessful post attempt leaves $z_i$, not $k_i$, as its continuation. Every legal continuation is bounded by its child optimum. Conversely, the maximizing choices and their optimal child rules can be pasted into a legal policy because the constraints are pathwise. Independent randomization of the controller cannot improve a maximum of conditional expectations. This proves the recursion by backward induction. $\square$

For $r+s\ge n$ the split is irrelevant on every event. At each child there is still full supply; writing the child totals as $f_i$, the common recursion is $(1-\lambda)\sum_i f_i+q\lambda\max_i f_i$. Either a pre attempt or a post attempt directed to a largest child realizes it. At $\lambda=0$ or with no budget the total is $|A|$.

## 2. A finite obstruction on three letters

Set $q=3$, $u=\lambda$ and abbreviate $W_n(r,s)=W_{3,n}(r,s;3^{n-1})$. The event has fair mass $1/3$. All counts in this section are in total units unless normalized.

**Theorem 1 (equal guarantees, reversed preferences).** At depth four,

$$
\begin{aligned}
81W_4(2,0)&=27+30u+6u^2,\\
81W_4(0,1)&=27+33u.
\end{aligned}
$$

For $0<u\le1$ the two minima have disjoint sets of optimizers. Two fixed events, denoted $L'$ and $R$ below, have opposite strict orderings throughout this interval. At $u=1/2$ their probabilities are:

| Event | Two pre | One post |
|:---|---:|---:|
| $L'$ | $29/54$ | $91/162$ |
| $R$ | $65/108$ | $29/54$ |

The separate minima differ by $u(2u-1)/27$, so the sign changes at $1/2$. The ordering on each of these two fixed events does not change there.

**Consequence.** Fix any positive strength. There is no real score $c(r,s)$ and family of nondecreasing functions $g_A$ such that $V_{r,s}(A)=g_A(c(r,s))$ for all mass-$1/3$ events even at depth four. The scores of $(2,0)$ and $(0,1)$ would be comparable; either comparison contradicts one row. This rules out an event-independent monotone price. It does not rule out encoding a pair of integers by a single number.

### 2.1. One-attempt prices and their frontier

Let $P(A)$ and $Q(A)$ be the one-pre and one-post totals at $u=1$. For child sizes $v_i=|A_i|$, $m=\sum_i v_i$ and $h=\max_i v_i$, the Bellman equations give

$$
P(A)=\max\left\{\sum_i P(A_i),3h\right\},\qquad
Q(A)=\sum_i\max\{Q(A_i),h\}.
$$

At general strength the totals are $m+u(P(A)-m)$ and $m+u(Q(A)-m)$. The alternatives for pre have common intercept $m$ at zero strength; for post the alternatives inside each maximum have common intercept $v_i$. Induction proves the interpolation. The same recursion proves $P(A)\le Q(A)$.

Here is a finite certificate of the relevant minima. For a function $f$ write $S_v f=\sum_i f(v_i)$. Start with $p_0(m)=q_0(m)=m$ for $m=0,1$; the lower-case $q_t$ denotes a price table, not an alphabet size. At height $t+1$ take the separate minima, over $0\le v_i\le3^t$ with sum $m$, of

$$
a_t(v)=\max\{S_v p_t,3h\},\qquad
b_t(v)=\sum_i\max\{q_t(v_i),h\}.
$$

Call the rows $p_{t+1}$ and $q_{t+1}$. They bound every event from below by monotonicity. The separate minima do not presuppose a child realizing both.

For clarity, the following finite calculation specifies every iteration needed to verify the frontier. The notation $x\preceq y$ means coordinatewise inequality.
We give the certificate as executable integer arithmetic. The loop over ordered triples at the final root has only 406 cases.

```python
from itertools import product

def splits(t, m):
    d = 3**t
    for i in range(min(m,d)+1):
        for j in range(min(m-i,d)+1):
            k = m-i-j
            if k <= d:
                yield (i,j,k)

p = [[0,1]]
q = [[0,1]]
def S(f,v):
    return sum(f[i] for i in v)
def prices(t,v):
    h = max(v)
    return max(S(p[t],v),3*h), sum(max(q[t][i],h) for i in v)
def ge(a,b):
    return all(x>=y for x,y in zip(a,b))

for t in range(3):
    rows = [list(map(lambda v: prices(t,v), splits(t,m)))
            for m in range(3**(t+1)+1)]
    p.append([min(x for x,y in row) for row in rows])
    q.append([min(y for x,y in row) for row in rows])
front = [(42,63),(45,61),(48,60)]
for v in splits(3,27):
    assert any(ge(prices(3,v),b) for b in front)
```

To see that each bound is attained, write $[A,B,C]$ for the three sections at a node. The depth-two event $e(i,j,k)$ accepts the first $i,j,k$ letters in the respective final sections, in the order $0,1,2$. Use the following blocks; a subscript is always an accepted-word count.

$$
\begin{aligned}
e_0&=e(0,0,0), &e_1&=e(0,0,1),\\
e_4&=e(0,2,2), &e_5&=e(0,2,3),\\
e_6&=e(2,2,2), &e'_6&=e(0,3,3),\\
e_7&=e(2,2,3), &e_8&=e(2,3,3).
\end{aligned}
$$

$$
\begin{aligned}
B_5&=[e_0,e_1,e_4], &B_6&=[e_1,e_1,e_4],\\
B_8&=[e_0,e_4,e_4], &B_{11}&=[e_1,e_4,e_6],\\
B_{15}&=[e_4,e_4,e_7], &B_{16}&=[e_4,e_4,e_8],\\
B'_{11}&=[e_0,e_5,e'_6].
\end{aligned}
$$

Direct substitution into $P,Q$ yields:

| Name | Sections | $P$ | $Q$ |
|:---|:---|---:|---:|
| $L$ | $[B_8,B_8,B_{11}]$ | 42 | 63 |
| $M$ | $[B_6,B_6,B_{15}]$ | 45 | 61 |
| $R$ | $[B_5,B_6,B_{16}]$ | 48 | 60 |
| $L'$ | $[B_8,B_8,B'_{11}]$ | 42 | 64 |

Thus the first three rows form the entire lower Pareto frontier. In particular even at $u=1$ the one-pre and one-post minima cannot be attained together. The last row is dominated for this comparison but will distinguish two pre from one post.

**A public lottery.** Suppose a designer randomizes the event publicly. For each mode define regret as the controlled value minus the separate minimum. In units of $u/81$ the regret vector is at least one of $(0,3),(3,1),(6,0)$, with equality attainable in each case. If the mode selector sees the realized event first, the least possible expected maximum is $3$. If the selector knows only the lottery before fixing the mode, every pair $(x,y)$ obeys $2x+3y\ge9$, whence $\max(\mathbb E x,\mathbb E y)\ge9/5$. Choosing $L$ with probability $2/5$ and $M$ otherwise attains this lower bound. In probability units the prices are $u/27$ and $u/45$. In both cases the controller knows the realized event before playing.

### 2.2. Two pre attempts: a certificate valid at every strength

Write

$$
H(a,b,c)=(1-u)^2a+(1-u)u b+u^2 c .
$$

There is no factor of two in the middle term. All basis functions are nonnegative. For each mass $m$ at depth $t$ we will lower-bound the two-pre total by $H(m,\beta_t(m),\gamma_t(m))$.

At depth two the budget saturates. A child of size $j$ has total $(1-u)j+u d(j)$ with $d(j)=3\mathbf 1_{\{j>0\}}$. Directing to a largest child gives the coefficient pair $(S_v d+3h,3d(h))$. For each subsequent layer, two legal routes give the pairs

$$
\begin{aligned}
I_t(v)&=(S_v\beta_t,S_v\gamma_t),\\
J_t(v)&=(S_v p_t+3h,3p_t(h)).
\end{aligned}
$$

The first route waits; the second spends one pre on a largest-size child and saves one pre for the continuation. The second expression follows by expanding the one-attempt interpolation at each child. A lower certificate may choose a different route for each split, but must use both coefficients from the same route.

The following continuation of the preceding calculation gives all necessary inequalities. Rows are indexed from zero.

```python
d = [0,3,3,3]
b2 = [0,6,9,12,12,15,15,18,18,18]
c2 = [0]+[9]*9
b3 = [0,6,12,15,18,21,24,24,24,30,33,36,36,39,
      39,42,42,45,45,48,48,51,51,54,54,54,54,54]
c3 = [0,9]+[18]*7+[27]*19
def direct(f,v):
    return S(f,v)+3*max(v), 3*f[max(v)]
def wait(b,c,v):
    return S(b,v),S(c,v)

for v in product(range(4),repeat=3):
    m = sum(v)
    assert ge(direct(d,v),(b2[m],c2[m]))
for v in product(range(10),repeat=3):
    m = sum(v)
    target = b3[m],c3[m]
    assert ge(wait(b2,c2,v),target) or ge(direct(p[2],v),target)
for v in splits(3,27):
    J = direct(p[3],v)
    assert ge(wait(b3,c3,v),(84,63)) or ge(J,(84,63))
    if prices(3,v)[1] <= 60:
        assert ge(J,(93,72))
```

The result is a lower bound $H(27,84,63)=27+30u+6u^2$. Any one-post minimizer for $u>0$ must have $Q=60$, so the last test applies and improves its lower bound to $H(27,93,72)=27+39u+6u^2$. This certificate is stronger by $9u$ in total units. It is enough to prove disjointness once the first bound is attained.

For attainment, the following table compares the two exact Bellman alternatives, where directing uses a largest one-pre continuation. The larger entry in the last two columns is the optimal two-pre total.

| Block | One pre | Wait | Direct |
|:---|:---|:---|:---|
| $B_8$ | $8+4u$ | $8+8u+2u^2$ | $8+8u+2u^2$ |
| $B_{11}$ | $11+7u$ | $11+11u+5u^2$ | $11+14u+2u^2$ |
| $B'_{11}$ | $11+7u$ | $11+8u-u^2$ | $11+14u+2u^2$ |

At both $L$ and $L'$ waiting gives $27+30u+6u^2$, and directing gives $27+21u+6u^2$. These events therefore attain the minimum. The two pre prices at budgets one and two agree on $L,L'$, yet the post prices differ. In particular those pre summaries do not determine the reactive value.

Subtracting on $L'$ and using the conditional lower bound on $R$ gives

$$
\begin{aligned}
v_{0,1}(L')-v_{2,0}(L')&=u(7-6u)>0,\\
v_{2,0}(R)-v_{0,1}(R)&\ge6u(1+u)>0.
\end{aligned}
$$

The exact nonminimal entry for $R$ in Theorem 1 is a rational evaluation of the Bellman recursion. The strict inequalities require neither this entry nor a grid of strength values. Dividing the two separate minima by 81 proves Theorem 1. $\square$

### 2.3. Where simultaneous optimality first fails

**Theorem 2 (first obstruction).** At ternary fair mass $1/3$ and positive strength, the first depth with no event minimizing every budget is three if $u<1/4$ and four if $u\ge1/4$.

**Proof.** A singleton works at depth one. At depth two, $e(0,1,2)$ attains both one-opportunity lower bounds and the saturated lower bound $H(3,12,9)=3+6u$. At depth four Section 2.1 already rules out simultaneous optimality.

At depth three let $C=[e_1,e_4,e_4]$ and $A=[e_0,e_4,e_5]$, both of size nine. Put

$$
\begin{aligned}
D&=9+12u+6u^2, & X&=9+15u,\\
Y&=9+14u+4u^2, & Z&=9+15u+2u^2,\\
F&=9+15u+6u^2-3u^3.
\end{aligned}
$$

The entries below are separate minima:

| Budget | $27W_3(r,s)$ |
|:---|:---|
| $(0,0)$ | $9$ |
| $(1,0)$ | $9+6u$ |
| $(0,1)$ | $9+12u$ |
| $(2,0)$ | $D$ |
| $(1,1)$ | $\max\{D,\min\{X,Y\}\}$ |
| $(0,2)$ | $\max\{D,Z\}$ |
| $r+s\ge3$ | $F$ |

Here are the lower-bound details. Every two-attempt split can wait and saturate the children, or direct to a largest child while leaving at least the strength of one pre. A post can always imitate a pre by spending regardless of the proposal. Thus the pair for $D$ is covered by one of the two routes in Section 2.2. With one of each, spending the pre first leaves a post, so the direct route now uses $q_2$ in place of $p_2$. With two post, each proposal $i$ can be kept for pair $(\beta_2(v_i),\gamma_2(v_i))$ or redirected for pair $(q_2(v_i)+h,q_2(h))$. Select the greater first coefficient, breaking ties towards keeping. The second coefficient must come from the selected route. At saturation direct to a largest child and expand in $(1-u)^{3-j}u^j$, $0\le j\le3$. The last three coefficients are computed in the final assertion below. There are just 55 splits.

```python
for v in splits(2,9):
    h = max(v)
    I,P,Q = wait(b2,c2,v),direct(p[2],v),direct(q[2],v)
    assert ge(I,(30,27)) or ge(P,(30,27))
    assert ge(Q,(33,24)) or ge(Q,(32,27))
    if prices(2,v)[1] <= 21:
        assert ge(Q,(33,24))
    routes = [(q[2][j]+h,q[2][h]) if q[2][j]+h > b2[j]
              else (b2[j],c2[j]) for j in v]
    assert ge(tuple(map(sum,zip(*routes))),(33,26))
    assert ge((I[0]+3*h,I[1]+3*b2[h],3*c2[h]),(42,63,27))
```

For the uppers, the one-pre, one-post and saturated totals of the nonempty depth-two blocks are respectively

$$
\begin{aligned}
e_1 &: (1+2u,\ 1+4u,\ 1+4u+4u^2),\\
e_4 &: (4+2u,\ 4+4u,\ 4+4u+u^2),\\
e_5 &: (5+4u,\ 5+4u,\ 5+5u-u^2).
\end{aligned}
$$

Substitution shows that $C$ gives all the stated entries except that its mixed value is $\max(D,X)$. For $A$ the mixed value is $Y$: directing to $e_5$ before the proposal gives $Y$, as does inspecting and redirecting only the empty section towards $e_5$. Since $Y-X=u(4u-1)$ and $Y-D=2u(1-u)$, $C$ suffices for all budgets exactly from $1/4$ onward. Below $1/4$, any one-post minimizer has $Q(A_{\mathrm{min}})=21$, so the conditional test in the code forces its mixed total to be at least $X>Y$. This excludes all common minimizers, not just $C$. At zero strength all events tie. $\square$

The depth-three result should not be extrapolated in depth. At full supply a redundant first position before $C$ gives the same normalized optimum at depth four, as proved by the [four-level saturation certificate](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/TRANSITION.md). At half strength the successive saturated minima are $47/72$ at depths three and four but $211/324$ at depth five. The last value is an exact finite computation, not a formalized theorem. The earlier [internal forecast](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/FORECAST.md) predicted a common extremizer at full strength at depth four. Its failure motivated the comparison of separate and jointly attainable values.

## 3. Why binary full strength is different

We now take $q=2$. At full strength one family is simultaneously hardest at every budget pair. A numerical isoperimetric recursion gives both this positive result and a different operational interpretation in Section 4.

**Theorem 3 (binary composition at $\lambda=1$).** Let $Q_d(m)$ denote the least cardinality of a closed one-step Hamming neighbourhood among $m$ vertices of the $d$-cube. For $d\ge0$ define

$$
H_d(m)=\max\{j:j+Q_d(j)\le m\},\qquad L_d(m)=m-H_d(m).
$$

For feasible parent counts the maximum may be restricted to $0\le j\le2^d$. Let $d=\max(n-r,0)$. Starting at $m$, apply $L_{n-1},L_{n-2},\ldots,L_d$ in that order to obtain $m_d$ (do nothing if $d=n$). Then

$$
W_{2,n}(r,s;m)=2^{-d}Q_d^{\,s}(m_d),
$$

where $Q_d^{\,s}$ denotes composition. A common minimizing event is obtained by recursively taking child counts $(L_{t-1}(m),H_{t-1}(m))$ at height $t$. In particular, $L_{d}Q_{d+1}=Q_{d}L_{d}$ as maps of counts. The commutation takes place at extremal sizes, not on every fixed event.

### 3.1. Stable sections and inversion

**Proof.** Provisionally define $Q$ on all nonnegative integer arguments by the numerical recursion

$$
\begin{aligned}
Q_0(m)&=m,\\
Q_{t+1}(m)&=\min_{i+j=m}\{\max(Q_t(i),j)+\max(Q_t(j),i)\}.
\end{aligned}
$$

It is nondecreasing by shrinking splits, dominates the identity and fixes $0,2^t$ at dimension $t$. Thus $L_t,H_t$ are nondecreasing, $Q_t(H_t(m))\le L_t(m)$, and both sections fit a $t$-cube when $m\le2^{t+1}$.

We claim, for $x=L_t(m),y=H_t(m)$,

$$
Q_{t+1}(m)=Q_t(x)+x,\qquad (L_t,H_t)(Q_{t+1}(m))=(Q_t(x),x).
$$

The split $(x,y)$ has the claimed cost. For any competing $X\ge Y$ with $Q_t(Y)\le X$, one has $X\ge x$, and monotonicity suffices. This covers $t=0$. Otherwise $Y\le X\le Q_t(Y)$. For $t\ge1$ put $B=Q_{t-1}$ and write the canonical child splits $X=a+b$, $Y=c+e$, with larger sections first. Induction gives $Q_t(X)=B(a)+a$ and $Q_t(Y)=B(c)+c$. We have $B(b)\le a$, $B(e)\le c$, $c\le a$. Also $b\le c$ since otherwise $X>B(c)+c$, and $a\le B(c)$ by applying $L_{t-1}$ to $X\le B(c)+c$. The defining recurrence now gives

$$
Q_t(b+e)\le a+c,\qquad Q_t(a+c)\le B(a)+B(c).
$$

Transposing to $(a+c,b+e)$ therefore produces a split of the first kind at cost no greater than $Q_t(X)+Q_t(Y)$. This proves the first identity, and the second follows from strict increase of $j+Q_t(j)$.

For the inverse calculation introduce

$$
c_0(m)=0,\qquad
c_{t+1}(m)=\min_{i+j=m}\max\{|i-j|,c_t(i)+c_t(j)\}.
$$

For $t\ge1$, $0\le c_t(m)\le m$ and $c_t(m)$ has the parity of $m$ by induction, starting with nearest halving. We show

$$
c_{t+1}(m)+2b\le m\quad\Longleftrightarrow\quad b+Q_t(b)\le m.
$$

At $t=0$ this is $2b\le m$. For the induction step, a split $i+j=m$ must have $i,j\ge b$, and the capacities $(i-c_{t+1}(i))/2,(j-c_{t+1}(j))/2$ must sum to at least $b$. Allocate $b=x+y$ within them. By the induction hypothesis,

$$
i\ge x+\max(Q_t(x),y),\qquad j\ge y+\max(Q_t(y),x).
$$

Spare units may be placed on either side. Minimizing the required total gives $b+Q_{t+1}(b)$, as claimed. Consequently $2L_t(m)=m+c_{t+1}(m)$ and

$$
L_{t+1}(i+j)\le\max\{i,j,L_t(i)+L_t(j)\}.
$$

At the base, $L_0(i+j)\le\max(i,j)$.

### 3.2. Comparison with the two-budget recursion

Write $B(n,r,s,m)$ for the claimed formula and $B(0,r,s,m)=m$. The stable-section identities give

$$
\begin{aligned}
B(n+1,r+1,s,m)&=B(n,r,s,L_n(m)),\\
B(n,r,s+1,m)&=B(n,r,s,Q_n(m)).
\end{aligned}
$$

For depth-$n$ child counts $i,j$, evaluate the Bellman inspection alternative on these candidate child probabilities and call it $E_{r,s}(i,j)$, leaving $n$ implicit. For $s=0$ it is the ordinary average. Put $I=\max(Q_n(i),j)$ and $J=\max(Q_n(j),i)$. Then

$$
\begin{aligned}
E_{r,s+1}(i,j)
&=\tfrac12[B(n,r,s,I)+B(n,r,s,J)]\\
&=E_{r,s}(I,J).
\end{aligned}
$$

The first equality uses monotonicity of $B$ in the count; the second uses $Q_n(I)\ge J$, $Q_n(J)\ge I$. Let $K_{r,s}$ be the maximum of $E_{r,s}$ and, for $r>0$, the two pre alternatives $B(n,r-1,s,i)$ and $B(n,r-1,s,j)$.

For all splits we claim $B(n+1,r,s,i+j)\le K_{r,s}(i,j)$. With $r=0$ this follows by applying the last identity repeatedly and using $Q_{n+1}(i+j)\le I+J$. With $r>0$ and $n=0$ use the base inequality for $L_0$. For $n\ge1$, the bound for $L_n(i+j)$ gives three possibilities. The counts $i,j$ correspond to immediate pre choices. The sum $L_{n-1}(i)+L_{n-1}(j)$ is handled by the claim at child depth $n-1$ and budget $(r-1,s)$ on the projected counts. Its inspection terms equal the original ones by projection, and any remaining pre terms coincide with original pre alternatives. This closes the induction.

For canonical sections $i=L_n(m)$, $j=H_n(m)$, the largest pre alternative, when available, is exactly $B(n+1,r,s,m)$. Inspection does not exceed it. Indeed at $s=0,r=0$ the count average is exact; at $s=0,r>0$ project down one layer and use

$$
L_{n-1}(H_n(m))\le H_{n-1}(L_n(m)).
$$

This follows by applying $H_{n-1}$ to $Q_n(H_n(m))\le L_n(m)$. The two projected counts are thus bounded by the canonical sections of $L_n(m)$, so induction applies, with $n=0$ immediate. For $s>0$, $(I,J)$ are exactly the canonical sections of $Q_{n+1}(m)$ by the stable-section identities, reducing to one fewer post. The Bellman inequality and equality at the canonical split transfer to actual trees by induction.

Finally, closed neighbourhoods have sections $N[A_0]\cup A_1$ and $N[A_1]\cup A_0$. Their sizes obey the lower recurrence for $Q$. The recursively defined canonical families are nested by monotonicity. For them the two unions are nested within each section, giving sizes $Q_n(i),i$ and hence the canonical family at the enlarged size. This proves the geometric meaning of $Q$ without assuming a graph inequality. $\square$

With coordinates read from largest label to smallest, the canonical family is the initial segment in order of increasing weight with ties broken lexicographically on increasing element lists. This identification, proved in the [binary geometry notes](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/HARD.md), is not required for the recursion. At one pre attempt the normalized excess at mass $m/2^n$ is therefore exactly $\lambda c_n(m)/2^n$ for any strength, by interpolation.

## 4. The same integer price in an adaptive audit

The recurrence $c_t$ also describes the deficit when a controller lacks enough private randomness. This is a separate game. Its adversary chooses questions, not replacements; its link to Section 3 is the integer recursion.

**Theorem 4 (uniform private source).** Fix $T\ge1$ and $N\ge1$. A hidden pair $h=(h_0,h_1)\in\{-1,1\}^2$ is fixed before two independent public fair signs $O_0,O_1$ are drawn. A controller has a private seed uniform on $N$ points, independent of everything external. In each round a public evaluator chooses a coordinate $j$ based on public history. The controller gives a sign $a_t$; a hit means $a_t=h_j$. The action and an independent fair raw sign become public, but neither correctness nor the hidden pair is revealed. No additional private randomizer is free. The evaluator can score either every round or one round selected predictably, before the current answer, without announcing the selection.

Let $D$ be the worst expected deficit relative to half the number of scored rounds, maximizing over a fixed hidden pair and a causal evaluator table. The optimal deficits satisfy

$$
D_{\mathrm{audit}}^*(T,N)=D_{\mathrm{total}}^*(T,N)=\frac{c_T(N)}{4N}.
$$

The total is not divided by $T$. The two optimizing policies may differ.

**Proof: lower bound.** At a public prefix let $b_j$ be the conditional mean answer if $j$ is asked. Follow the reference table asking zero, and choose a predictable stop maximizing $\mathbb E|b_0|$. Write $C$ for this maximum, allowing the choice to depend on the public launch. The reference history law is independent of $h$.

For a single audit, ask the worse coordinate at that stop. For real $x,y$,

$$
\frac14\sum_h\max(-h_0x,-h_1y)=\frac12\max(|x|,|y|).
$$

Average over the four fixed worlds before taking their maximum. Since the deficit is half the expected signed loss, $4D_{\mathrm{audit}}\ge C$. This argument never selects a new hidden world at a prefix.

For total loss use two tables that ask zero until this same stop. The first asks zero there exactly when $b_0>0$, the second exactly when $b_0<0$; otherwise they ask one, and both ask one thereafter. Their expected sums of answers on coordinate zero differ by $C$. For each table this sum is the average expected signed score in worlds $(+,+)$ and $(+,-)$; using complementary worlds its absolute value is bounded by $2D_{\mathrm{total}}$. Thus $4D_{\mathrm{total}}\ge C$.

A reached seed fibre is uniform. If its $m$ atoms split into action counts $i,j$, stopping costs $|i-j|$ in units multiplied by $m$; continuing costs at least $c_{t-1}(i)+c_{t-1}(j)$, because the added fair sign has the same seed law on each of its two branches. Taking the larger cost and minimizing over splits gives exactly the recurrence in Section 3. Thus $C\ge c_T(N)/N$.

**Proof: construction.** A private word $X_1,\ldots,X_T$ on the same $N$ seeds suffices. The predictable means $B_t=\mathbb E[X_t\mid X_{<t}]$ will form a nonnegative martingale with $B_1=c_T(N)/N$. Set $b=(N-c_T(N))/2$, $a=N-b$. Inversion gives $a\ge Q_{T-1}(b)$, using the extension of the recurrence to arbitrary counts.

At a node with $d+1$ stages and counts $(a,b)$ satisfying $a\ge Q_d(b)$, give $a$ seeds the positive sign, $b$ the negative. For $d>0$, write $x=L_{d-1}(b)$ and $y=H_{d-1}(b)$. The next sign counts in the positive and negative children are respectively $(a-x,x)$ and $(x,y)$. The inequalities $a\ge Q_{d-1}(x)+x$ and $x\ge Q_{d-1}(y)$ ensure feasibility at the next depth. The sum of the new imbalances is $(a-2x)+(x-y)=a-b$. This proves the martingale identity, including zero-size fibres by omission. Each split is implemented by an actual partition of the remaining seeds.

For the audit return $a_t=O_j X_t$. The public past reveals exactly the preceding symbols together with independent launch and sign information. Conditional on the launch let $d_j=h_jO_j$. At a predictable audit the expected signed score is at least $\min(d_0,d_1)c_T(N)/N$ by nonnegativity and bounded stopping of $B_t$. The orientation average of the minimum is $-1/2$ for every fixed world.

For total loss use $a_t=(-1)^{K_{t-1}(j)}O_jX_t$, where $K_{t-1}(j)$ counts earlier questions about $j$. Each predictable multiplier in the signed score has the same expectation against $X_t$ as against $X_T$ by the martingale identity. Replace the common last symbol by $B_T$ since all multipliers are known before the last answer. Alternation leaves a sum of $d_j$ over the coordinates asked an odd number of times. This sum is at least $\min(d_0,d_1)$ at odd horizons and $\min(0,d_0+d_1)$ at even ones. Both floors have orientation mean $-1/2$, while $\mathbb E[B_T\mid O]=c_T(N)/N$. These two constructions attain the respective lower bounds. $\square$

In particular for $N=2^{T-1}$ the public-launch deficit equals $\binom{2m}{m}/(4\cdot4^m)$ for $T=2m+1,2m+2$. Indeed at odd $T$ the first half of the simplicial order consists of all sets of size at most $m$; subtracting the numbers with and without the largest label leaves the central binomial coefficient. At even $T$ the half cube additionally takes exactly the middle layer containing label 1, so its signed imbalance is twice that at $T-1$. Stirling's formula gives $1/(2\sqrt{2\pi T})$ asymptotically. At $T=3$ the launch price is $1/8$; [without a public launch](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/FINITE.md) the price is $1/4$. A fair observation made after acting cannot always replace the same randomization available before the first question.

## 5. Binary partial strength: rigidity and a uniform scalar approximation

For binary events of fair mass $x$ put $p=(1+\lambda)/2$ and

$$
D_n(r,s,\lambda)=W_{2,n}(r,s;2^{n-1})-\tfrac12,\qquad w=r+2s.
$$

### 5.1. An exact failure of common optimality

**Theorem 5.** Suppose $0<\lambda<1$ and $n\ge3$. No balanced binary event simultaneously minimizes the one-pre value and any fully supplied value.

**Proof.** Call a binary event *three-valued in conditional mass* if every prefix has fair conditional mass in $\{0,1/2,1\}$. At full supply every event has value at least

$$
F(x)=x+\lambda\min(x,1-x).
$$

For a split into $x\pm d$, tilt towards the larger mass. The linear term gains $\lambda d$ and the tent term loses at most that amount by its Lipschitz bound. Equality forces equality in both children because both coefficients are positive. By induction the children are three-valued. For the only pairs producing a parent outside the three allowed masses, $(1/2,0)$ and $(1,1/2)$, the tilted value exceeds the bound by $\lambda(1+\lambda)/4$ and $\lambda(1-\lambda)/4$ respectively. Thus equality requires the entire tree to be three-valued.

Conversely, at a still-balanced node of such a tree either both children are balanced or the next bit determines success. Waiting until the latter node and using one opportunity yields $p$. A backward induction gives the same upper bound for every nonempty budget.

With just one pre, the value is at most $x+\lambda/2$: spending gains at most $\lambda/2$ and waiting preserves this bound by averaging. Equality requires either a deciding split or equality in both children. Induction again requires a balanced three-valued tree. Consequently every other balanced event lies strictly below $p$ with one pre and strictly above $p$ at full supply. A coordinate attains the saturated minimum $p$, whereas majority on three bits, padded if needed, has one-pre value $1/2+\lambda/4$. Their optima cannot be shared. $\square$

The conclusion fails at both strength endpoints. At $n=1,2$ all balanced events are three-valued. Even the two budgets with the same $w=2$ differ at finite $n$: at $n=5,\lambda=1/2$, exact enumeration of balanced response vectors gives $D_5(2,0,1/2)=3/16$ and $D_5(0,1,1/2)=5/32$ [in the binary finite record](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/FINITE.md).

### 5.2. A finite guarantee for every event

**Proposition 6.** For all binary events, all nonnegative integer budgets and $0\le\lambda\le1$,

$$
V_{r,s}(A)\ge x+\lambda\frac{w}{w+\sqrt{n+9}}x(1-x).
$$

**Proof.** Let $m(x)=x(1-x)$, $S=\sqrt{n+9}$ and $F(w,S,x)=x+\lambda w m(x)/(w+S)$. At a split $x\pm d$ tilting to the larger mass gains at least $H=\lambda d S/(w+S)$ at unchanged parameters, since $m$ is 1-Lipschitz. Induct on height, with endpoints and $w=0$ immediate. Put $L=\sqrt{n+8}$, $D=w+S$, $c=(S+L)D$. If $d^2c\le m(x)$, wait: the child average minus the parent bound equals

$$
\frac{\lambda w}{(w+L)D}\big[m(x)(S-L)-d^2D\big]\ge0.
$$

Otherwise, let $j=1$ for a pre or $j=2$ for a post, with $w\ge j$, and $k=D-j\ge3$. Then $c\le2k(k+2)\le4(k^2-1)$. For $y=x\pm d$ put $b=\pm(1-2x)$ with the corresponding sign. Using $4m(x)=1-b^2$,

$$
m(x)^2\le d^2 c\,m(x)\le d^2(1-b^2)(k^2-1)\le d^2(k-b)^2 .
$$

The last gap is $d^2(1-kb)^2$. Hence $m(y)=m(x)+db-d^2\le dk$. Charging $j$ therefore costs at most

$$
F(w,S,y)-F(w-j,L,y)\le\frac{\lambda j S\,m(y)}{D k}\le j H.
$$

If a pre is available, spend it; the charge costs at most $H$. Otherwise use a post only on a low proposal; the cost is at most $2H$ on that half and zero on the other half. The tilt covers either loss under the original pathwise constraint. $\square$

### 5.3. The sharp balanced law

**Theorem 7 (written analytic result).** For $z=w/\sqrt n$, standard normal distribution function $\Phi$ and density $\phi$, define

$$
M_n=\min\{\Phi(\lambda z)-1/2,\lambda/2\}.
$$

Then

$$
\lim_{n\to\infty}
\sup_{\substack{r,s\ge0\ {\mathrm{integers}},\ r+s>0\\0<\lambda\le1}}
\left|\frac{D_n(r,s,\lambda)}{M_n}-1\right|=0 .
$$

The uniformity is relative even when both $z$ and $\lambda$ tend to zero. At zero strength or zero budget the excess itself is zero. Proposition 6 is an unconditional finite bound and is not the sharp asymptotic formula.

**Upper bound.** A coordinate gives the cap $\lambda/2$. Let $m$ be the largest odd integer at most $n$ and $k=(m+1)/2$. For majority on the first $m$ coordinates, an upper bound on success is

$$
\Pr\{B_{m-r',1/2}+B_{r',p}+B_{s,\lambda}\ge k\},\qquad r'=\min(r,m),
$$

with independent binomials. To verify it, induct on $m$ for every threshold. A pre directed to one is exactly a $p$-Bernoulli convolution; a fair step cannot be better. Given a zero proposal the post term uses one of the extra Bernoulli trials, producing precisely the tail bound for keeping that zero with all $s$ trials. Given a one proposal, spending can only lower the bit and remove a trial. The zero-round proxy dominates the terminal indicator. This proves the bound without assuming independence of adaptively selected positions. When $r+s\le k$, spend $r$ pre first and use post attempts only on zeros thereafter. If fewer than $s$ zeros appear, the remaining fair tail already has at least $m-r-s+1\ge k$ ones. Thus the bound is attained in this range.

Fix $A>0$ and $0<z\le A$. For large $n$, $r'=r$ and $r+s\le k$. Differentiate the proxy probability in strength $v\in[0,1]$. Conditioning on each summand gives

$$
\frac r2\Pr\{T_{\mathrm{pre}}=k-1\}+s\Pr\{T_{\mathrm{post}}=k-1\},
$$

where the indicated sum omits one pre or post trial. Terms with zero coefficient are omitted. Each point probability is

$$
\frac{2}{\sqrt n}\big[\phi(vz)+O_A(n^{-1/4})\big].
$$

Indeed, condition on the nonfair summands $Y$. The fair count has $f=m-r=n+O_A(\sqrt n)$ trials and every target $j=k-1-Y$ stays within $O_A(\sqrt f)$ of $f/2$. Stirling's formula in this range yields $2^{-f}\binom fj=2\phi((2j-f)/\sqrt f)(1+O_A(f^{-1}))/\sqrt f$. Replacing $Y$ by its mean costs $O_A(n^{-1/4})$ in expected standardized displacement since its variance is at most $(r+s)/4$. The mean standardized argument is $-vz+O_A(n^{-1/2})$ in either case. Integrating from $v=0$, where the probability equals $1/2$, gives the excess $\Phi(\lambda z)-1/2+O_A(\lambda z n^{-1/4})$. This error is relative because $M_n\ge\lambda z\min(\phi(A),1/(2A))$. For $z>A$, concavity gives $M_n\ge\lambda(\Phi(A)-1/2)$. The coordinate alone is sufficient as $A\to\infty$. The lower bound is proved in Appendix A. $\square$

For fixed $0<\lambda<1$ the two leading expressions cross at $z_*=\Phi^{-1}((1+\lambda)/2)/\lambda$. The [second-order comparison](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/UPPER.md) of these two witnesses depends separately on $r$ and $s$. That comparison does not identify a second-order term for the minimum over all events.

## 6. What a timing comparison can preserve

The game of Section 1 has no implementation cost for sampling an optimal deterministic action. In the audit game the controller must instead conceal its next action from an adaptive evaluator. Three adjacent results clarify the distinction. They are summarized here under their own hypotheses and are not used as premises for Theorems 1–7.

**Private versus already exposed.** In the [two-coordinate no-launch game](https://github.com/20171806011/EM-FloatFormer/blob/1c337a8d0d6e0f32d30af3c96ca720b9946da78a/research/causal-adaptive-freshness/FRESHNESS.md), repeating one private fair sign suffices for fixed questions. Against adaptive questions, exact fairness requires successive conditional bisections, equivalent to $2^T\mid N$ for an unrestricted uniform source. When $k=T-r$ bits are missing, the [approximate version](https://github.com/20171806011/EM-FloatFormer/blob/e8d827bfff7581362844823672cac1fdde1976d5/research/causal-approximate-freshness/README.md) gives cumulative deficit of order $\sqrt{k/T}$ with a hard $r$-bit cap, but asymptotic to $k/(4T)$ for an expected-read cap, uniformly for $1\le r<T$. A different [public-launch experiment](https://github.com/20171806011/EM-FloatFormer/blob/4152843c1f22e19f52029da829df85ca01e603a3/research/causal-public-audit-time/FIXED.md) allows a uniform schedule index as well as two signs. There, at $T=4,r=3$, optimizing the worst fixed audit time gives deficit $1/16$, yet even the best predictable-audit deficit among those optimizers is $11/32$. The timing of the audit is part of the objective.

**Randomness versus evidence.** In a [switched two-read experiment](https://github.com/20171806011/EM-FloatFormer/blob/b948d1241923473f5030db456e4999b208906818/research/causal-binary-exposure/SWITCH.md), $s$ histories share an old name, the second sensor depends on a binary receipt, and arbitrary public prices are allowed. If $U$ is the matched sensor's free squared-loss saving, the optimal all-price regret over randomized policies is $U(1-1/s^2)$. A [fixed finite seed law](https://github.com/20171806011/EM-FloatFormer/blob/d928f3f9eaf130a886f362645b22bd809cc68210/research/causal-tape-budget/TAPE.md) cannot attain that value for all prices, although a price-dependent finite lottery can. A [neutral receipt](https://github.com/20171806011/EM-FloatFormer/blob/f754d9f3a1d3fe62971c7e31e8f972b1cebb2bbe/research/causal-neutral-read/THRESHOLD.md) can then matter without carrying target information. With $K$ uniform seed points and a fair gate, put $M=2K$. For $M+1$ histories, a neutral bit differing from the gate with conditional probability $0<\rho\le1/2$ permits regret strictly below $U$ exactly when its optional price in units of $U$ is below $1/(M-1+1/(\rho(1-\rho)))$. This comparison requires a separate read slot. A duplicate gate has no such benefit.

**A current observation versus a delayed copy.** In the [homogeneous tagged hidden-state model](https://github.com/20171806011/EM-FloatFormer/blob/5b39dfc9f7dd18b6eacc229d279fc1a75d8067c2/research/causal-freshness-depth/CERTIFICATE.md), let $N$ be the number of hidden states and $r+1$ the rank of the queried traits together with the constant. With positive finite-word probabilities from each history, agreement of conditional answers through depth $\binom N2-\binom{r+1}2$ suffices for all future words. The [sharp family](https://github.com/20171806011/EM-FloatFormer/blob/5b39dfc9f7dd18b6eacc229d279fc1a75d8067c2/research/causal-freshness-depth/CONSTRUCTION.md) separates a live read from a delayed copy despite identical one-read marginals. Its benchmark fixes the realized future word; it does not grant the same equivalence for predicting the word or selecting adaptive experiments.

These distinctions suggest how to state a resource comparison precisely. One must specify what is public before the action, which conditional branches incur the charge, and whether the comparison is made before or after minimizing over tasks. In the binary balanced limit those choices give the coefficient two. For two equal-mass ternary events they give the strict reversal in Theorem 1. Neither conclusion assigns an exchange rate to an arbitrary observation, memory bit or unit of energy.

## Appendix A. Proof of the uniform lower bound in Theorem 7

The proof verifies a finite Bellman inequality with a smooth test function. Large mass jumps impose the cap, while small jumps determine the Gaussian scale. We give details because an additive normal approximation would not control the relative error at vanishing strength. This appendix is a written proof, not a Lean theorem.

### A.1. A nonlocal constraint

For real $a$ set $G_a(x)=\Phi(\Phi^{-1}(x)+a)$ with endpoints $0,1$. For $a\ge0$ it is increasing and concave. For $p=(1+\lambda)/2$,

$$
pG_a(x+d)+(1-p)G_a(x-d)\ge G_a(x)
$$

holds for every admissible $x,d$ if and only if $\Phi(a)\le p$. Necessity follows at $x=d=1/2$. For sufficiency the left side is concave in $d$; check zero and the maximal displacement. The function

$$
M(z)=\frac{\Phi(z)}{\phi(z)}=\int_0^\infty e^{zv-v^2/2}\,dv
$$

is log-convex by Hölder's inequality. At $x=\Phi(z)$ the elasticity $xG_a'(x)/G_a(x)=M(z)/M(z+a)$ is nonincreasing in $x$ for $a\ge0$ and nondecreasing for $a\le0$. Therefore $G_a(x)/G_a(2x)$ is nondecreasing for $a\ge0$ on $(0,1/2]$, with the inequality reversed for $a\le0$. For $x\le1/2$ this gives $G_a(x)\le\Phi(a)G_a(2x)$; for $x\ge1/2$, use $1-G_a(x)=G_{-a}(1-x)$ to obtain

$$
1-G_a(x)\ge (1-\Phi(a))(1-G_a(2x-1)).
$$

These are the two maximal-displacement tests.

### A.2. Regularization and a soft cap

Fix $C\ge2$, take small $\delta>0$, and put $\kappa=1-2\delta$, $y=\delta+\kappa x$, $z_0=\Phi^{-1}(y)$, $R=\phi(z_0)$, $g=\phi(z_0+a)$. For $0\le a\le C$ define

$$
F_a(x)=G_a(y)-(1-x)G_a(\delta)+x(1-G_a(1-\delta)).
$$

This fixes both endpoints and $F_0(x)=x$. Write $D=\partial_x F_a$, $E=\partial_a F_a$. Differentiation gives

$$
\begin{aligned}
D&=\kappa g/R+G_a(\delta)+1-G_a(1-\delta),\\
-\partial_{xx}F_a&=a\kappa^2 g/R^2,\\
E&=g-(1-x)\phi(a-L)-x\phi(a+L),\qquad L=-\Phi^{-1}(\delta).
\end{aligned}
$$

For $\Phi(a)\le p$, applying A.1 at $y\pm\kappa d$ and adding the affine adjustment gives

$$
pF_a(x+d)+(1-p)F_a(x-d)-F_a(x)\ge\lambda\delta d.
$$

We need $0<E\le g$ in the interior and a uniform bound $|\partial_a E|\le K E$. To check them, consider $H(y)=\phi(\Phi^{-1}(y)+a)$ on $[\delta,1-\delta]$. Its derivative is $-(z_0+a)e^{-az_0-a^2/2}$; its second derivative has the sign of $a(z_0+a)-1$. Hence the derivative first decreases, then possibly increases. At the left endpoint it is positive for $L>C$, and the chord slope is nonpositive. At the right endpoint its negative magnitude is at least $L e^{-CL-C^2/2}$, larger for large $L$ than the chord magnitude, at most $\phi(L-C)/\kappa$. The graph is therefore strictly above its chord in the interior with nonzero transverse slopes at the ends. Compactness gives $E\asymp x(1-x)$ uniformly. Since $\partial_a E$ vanishes at the endpoints and has bounded spatial derivative, the asserted ratio bound follows.

For $0<\eta<1/4$ let

$$
B=\min\{C,\Phi^{-1}(p)/\lambda\},\qquad
b(z)=(1-\eta)\int_0^z\frac{dv}{1+\exp((v-B)/\eta)}.
$$

Use infinity in the ratio at $\lambda=1$. Then $B\ge\sqrt{\pi/2}$ and $b(\infty)=(1-\eta)(B+\eta\log(1+e^{-B/\eta}))\le B$. The function is increasing and concave, $0<b'\le1-\eta$ and $|(\log b')'|\le1/\eta$. The ratio $b(z)/\min(z,B)$ tends uniformly to one as $\eta\downarrow0$ for $z>0$: its minimum is at $B$ and $b(B)\ge(1-\eta)(B-\eta\log2)$.

### A.3. A uniform finite induction

For fixed $C,\delta,\eta$ we claim there is a finite $S_0\ge2$ such that at every remaining height $t$ the controller can attain at least

$$
F_a(x),\qquad S=t+S_0,\quad z=w/\sqrt S,\quad a=\lambda b(z).
$$

At a leaf or at zero budget this follows from the endpoints. At full supply hold $a$ fixed throughout the subtree: $\Phi(a)\le p$ and the tilted inequality in A.2 applies at every node. Suppose then $1\le r+s<t$, $0<x<1$ and let child masses be $x\pm d$ with $d\ge0$. Write

$$
z_+=w/\sqrt{S-1},\qquad z_{-j}=(w-j)/\sqrt{S-1},
$$

and use subscripts on $a$ for the corresponding arguments, $j=1$ for pre and $2$ for post when available. Since $w\le2(t-1)$,

$$
z_{-j}\le z\le z_+,\qquad
z_+-z=(1+O(1/S))z/(2S),\qquad z-z_{-j}\le j/\sqrt S.
$$

All increments are uniformly $O(S^{-1/2})$. The logarithmic derivative bounds for $b'$ and $E$ allow integration across these intervals at fixed mass, giving

$$
F_{a_+}(x)-F_a(x)=(1+o(1))\lambda b'(z)E\,z/(2S)
$$

and, for every $y\in[0,1]$,

$$
0\le F_a(y)-F_{a_{-j}}(y)
\le(1+o(1))j\lambda b'(z)E_a(y)/\sqrt S,
$$

where $E_a(y)=\partial_a F_a(y)$. The notation without arguments means evaluation at the parent. Both sides of the latter estimate vanish at the endpoints. The errors tend to zero uniformly as $S_0$ increases, with the regularization parameters fixed.

Put $h=1+\eta/3$ and $d_*=h b'(z)E/(D\sqrt S)$. For $d\le d_*$ wait. The curvature loss in averaging the two children at $a_+$ is at most $(1+o(1))a\kappa^2g d_*^2/(2R^2)$ by smoothness on the regularized rectangle and $a_+/a\le z_+/z$. Relative to the gain from shortening the horizon the loss is at most

$$
(1+o(1))h^2\frac{b(z)b'(z)}{z}\frac E g
\left(\frac{\kappa g}{RD}\right)^2
\le (1+o(1))h^2(1-\eta)^2<1.
$$

For $d>d_*$ spend a pre if possible; otherwise inspect and spend only on the lower-mass proposal. The reference value at unchanged parameters is $pF_a(x+d)+(1-p)F_a(x-d)$. Relative to it the pre action charges one on every branch, and the post action charges two on half the proposals. The high proposal retained in the latter case can only improve its guarantee. Since $E_a(x\pm d)\le E+K d$ by bounded spatial derivative, either loss is at most

$$
(1+o(1))\lambda b'(z)E/\sqrt S+O(\lambda d/\sqrt S).
$$

For small $d$ the reference gain is at least $\lambda dD-K'\lambda d^2$ by the curvature identity and $a\le C\lambda$. Choose $d_0>0$ so that for $d\le d_0$ this is at least $(1-\eta/8)\lambda dD$, using $D\ge\delta$. The cost for $d>d_*$ is at most $(1/h+o(1))\lambda dD$ and $(1-\eta/8)h>1$. For $d>d_0$ the reference gain is at least $\lambda\delta d_0$ by A.2 and the cost is $O(\lambda/\sqrt S)$. A single sufficiently large $S_0$ therefore closes the finite induction.

### A.4. Passage to the balanced limit

At $x=1/2$ the regularization subtracts $\tfrac12(G_a(\delta)+G_a(1-\delta)-1)$ from $\Phi(a)-1/2$. This correction vanishes at zero and its derivative is bounded by $\phi(L-C)$, whereas the target gain is at least $a\phi(C)$ on $[0,C]$. Its relative effect thus vanishes with $\delta$ for fixed $C$.

If $B=C$ and truncation matters, the retained gain fraction is at least $2(\Phi(\lambda C)-1/2)/\lambda\ge2(\Phi(C)-1/2)$ by concavity. Otherwise the cap at $\lambda B$ is exactly the required one. The soft cap and the shift $\sqrt t\mapsto\sqrt{t+S_0}$ lose at most their relative argument loss by the same concavity. Choose $C$ large, then $\delta,\eta$ small, then a sufficiently large fixed $S_0$, and finally $t=n$ large. Thus every balanced event attains excess at least $(1-o(1))M_n$ uniformly, proving Theorem 7. $\square$

## Appendix B. Proof status and reproduction

The finite certificates above compress three pinned proof packages. The counts below refer to named declarations, including helper lemmas and reused statements, not to independent research results. The cited release records report successful transitive kernel replay. They do not constitute a fresh rerun of all dependencies during preparation of this manuscript.

**Ternary exchange.** [Model](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/MODEL.md), [one-attempt frontier](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/FRONTIER.md), [two-pre crossing](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/CROSSING.md), [depth and strength threshold](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/TRANSITION.md). The release contains 163 named declarations in 21 modules. The legal decision recurrence, real-strength finite inequalities, explicit witnesses, strict reversal, disjointness, public lottery and Theorem 2 are covered. The [aggregate file](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/Replay.lean) includes the half-strength comparison and the refutation of the full-strength common-extremizer forecast. The exact $65/108$ entry and the depth-five value are rational computations. In addition to the compact integer checks in Section 2, the archived CPU computation compares 62,760 rational entries and finds 88 distinct one-attempt price pairs at the depth-four mass. These comparisons do not establish the continuous strength range; the polynomial certificates do.

[Scope](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/COVERAGE.md) · [Axiom reports](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/LEAN.txt) · [Fresh replay](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/FRESH.txt) · [Exact data](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/EXACT.json) · [Checksums](https://github.com/20171806011/EM-FloatFormer/blob/28a740fa2e5d240a5f8328f5349374f59375e951/research/causal-ternary-exchange/SHA256SUMS)

**Binary budgets.** [Model](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/MODEL.md), [composition](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/HARD.md), [rigidity and finite profile](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/FINITE.md), [Gaussian lower bound](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/LOWER.md), [upper bound and switching layer](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/UPPER.md). The release contains 194 named declarations in 24 modules, including 44 reused scalar lemmas. The numerical composition, legality and attainment in Theorem 3, the rigidity in Theorem 5, Proposition 6, and finite binomial comparisons are covered. The [operational statements](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/Replay.lean) distinguish threshold existence from a formula for an individual event. The identification with the named simplicial order, randomized purification and the analytic parts of Theorem 7 are written mathematics. The second-order witness analysis is also written. The depth-five binary minima are exact computational results.

[Scope](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/COVERAGE.md) · [Axiom reports](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/LEAN.txt) · [Fresh replay](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/FRESH.txt) · [Exact data](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/EXACT.json) · [Checksums](https://github.com/20171806011/EM-FloatFormer/blob/5924dbdb980f4feb01ab2aa87bcfd8298cddc6f4/research/causal-budgeted-influence/SHA256SUMS)

**Uniform-seed stopping game.** [Game and proof](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/GAME.md), [inverse geometry](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/GEOMETRY.md), [one-bit shortage](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/FINITE.md). The release records 213 named statements in 29 proof modules plus an aggregate import, including 75 inherited statements. The [controller and geometric equivalences](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/Decision.lean) cover both optimum deficits in Theorem 4 by direct induction on finite controller trees; the martingale presentation is a written interpretation. The asymptotic constant uses Stirling's formula. The seven companion models in Section 6 have their own source-specific proof boundaries and are not counted among these declarations.

[Scope](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/COVERAGE.md) · [Axiom reports](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/LEAN.txt) · [Fresh replay](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/FRESH.txt) · [Exact data](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/EXACT.json) · [Checksums](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/SHA256SUMS)

**Reproduction.** Each link refers to a fixed commit of the same repository, not to a moving branch. For each package separately, select the linked commit and run the following from its directory. The scripts require Python 3.10 or newer and Bash; the second command also requires the prebuilt Lean 4.36.0 and mathlib environment in the corresponding scope note.

```sh
bash verify.sh --cpu
bash verify.sh --fresh
```

The three Python fragments in Section 2 can instead be run consecutively in one standard Python session with assertions enabled. They check only the displayed integer certificates. The full scripts also check their respective manifests and archived outputs. Neither a numerical replay nor a collection of supporting lemmas certifies the complete analytic argument.

## References

1. L. H. Harper (1966). [Optimal numberings and isoperimetric problems on graphs](https://doi.org/10.1016/S0021-9800%2866%2980059-5). *Journal of Combinatorial Theory* 1, 385–393.
2. D. Lichtenstein, N. Linial and M. Saks (1989). [Some extremal problems arising from discrete control processes](https://doi.org/10.1007/BF02125896). *Combinatorica* 9, 269–287.
3. S. Beigi, O. Etesami and A. Gohari. [Deterministic randomness extraction from generalized and distributed Santha–Vazirani sources](https://arxiv.org/abs/1412.6641). arXiv:1412.6641.
4. O. Etesami, J. Gao, S. Mahloujifar and M. Mahmoody (2021). [Polynomial-time targeted attacks on coin tossing for any number of corruptions](https://opencryptology.org/2021/1464). *Theory of Cryptography Conference*, full version in *Cryptology ePrint Archive*, 2021/1464.
