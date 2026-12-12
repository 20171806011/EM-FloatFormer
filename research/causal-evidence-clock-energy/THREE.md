# Three equal-cost reads: tight deadline and an exact algebraic optimum

Use the [model](MODEL.md) with $n=3$, $D=\alpha=H=1$, $f(t)=1-t$, and erasure cap
$$
p_*=\frac{196}{729},\quad p_0=\frac8{27},\quad L_0=\frac{6561}{100}.
$$
The corresponding risk cap at abstention loss $1/3$ is $196/2187$. Both sides can fill the deadline on every path by extending only the last slot. All such paths have holding energy exactly 1. We analyze the remaining switching energy first, then restore this 1.

## 1. Preallocation, including randomized clocks

For $x,y,z>0$, $x+y+z=1$, write $W=1/x+1/y+1/z$, $P=(1-x)(1-y)(1-z)$. Then
$$
W+L_0P\ \ge\ 9+L_0p_0.
$$

Indeed permute the largest entry into $x$. Put $t=y+z\le2/3$, $u=t/2$, $b=yz\le u^2\le1/9$. In these coordinates $W=1/(1-t)+t/b$ and $P=t(1-t+b)$. The charged score at $b$ minus that at $u^2$ is
$$
t(u^2-b)(1/(bu^2)-L_0)\ge0.
$$
At the equal pair the score minus the proposed lower bound is
$$
\frac{(3u-1)^2(9u-2)^2(25-18u)}{50u(1-2u)}\ge0.
$$
Thus equality requires one of the permutations of $(2/9,2/9,5/9)$ or the uniform word. The former has $P=p_*$, $W=54/5$; the latter $P=p_0$, $W=9$. Mixing and taking the supporting inequality in expectation proves the **exact** preallocated total energy
$$
10+L_0(p_0-p)\quad (p_*\le p\le p_0).
$$
In particular it is $59/5$ at $p_*$. Since $W\ge9$, the supporting inequality with the uniform point is also valid for every price in $[0,L_0]$. No per-seed risk cap has been imposed.

**Simple feasible improvement.** Take $(2/9,2/9,5/9)$ as the all-miss word. If the first read succeeds, split the remaining time equally into $7/18,7/18$. Otherwise follow the word. The conditional switching savings on the hit branch, weighted by the hit probability, are
$$
\frac29\left(\frac92+\frac95-\frac{36}7\right)=\frac9{35}.
$$
This gives total $404/35$ with the same failure probability and worst-path charge $59/5$. It is not the optimal continuous policy. It **is** an optimum on the 18-tick grid at this cap, independently checked by the rational dynamic program.

## 2. Causal reduction

Now $x$ is the actual first duration, **not** assumed largest. Along the erasure branch put $t=1-x=y+z$, $b=yz$. The range is $0<t<1$, $0<b\le t^2/4$. The two roots of $X^2-tX+b$ are precisely the possible pair, in either order. Only the first hit leaves a suffix of length two. By the exact compiler, after a first hit choose $(t/2,t/2)$. The switching cost, failure, and priced switching score are
$$
a(t,b)=\frac1{1-t}+\frac{4(1-t)}t+\frac{t^2}b,
\qquad m(t,b)=t(1-t+b),\qquad A_L=a+Lm.
$$
For a pure strategy at a fixed $t$ and cap $p$, choose the largest allowed $b$, namely $\min(t^2/4,p/t-1+t)$ when positive. At a positive price $L$, the best $b$ is instead $\min(t^2/4,\sqrt{t/L})$. The formulas apply after the shared first slot is fixed. They do not let that duration depend on a future hit.

## 3. Global support at the algebraic optimum

Define $Q(v)=v^2-v+p_*$ and
$$
B(v)=v^2 Q(v)^2-4(1-v)^2 Q(v)^2
       +3v^4(1-v)^2Q(v)+v^5(1-v)^2(1-2v).
$$
Use the root $v$ in the closed rational interval
$$
[0.76025767420898,\ 0.76025767420899].
$$
The polynomial is negative at the left endpoint and positive at the right. Put
$$
d=Q(v)/v,\qquad L=v/d^2.
$$
Substitution and rational bounds give
$$
0.76\le v\le0.77,\quad 0.113\le d\le0.115,\quad 0<d<v^2/4,\quad 58<L<59,\quad m(v,d)=p_*.
$$
In particular the root yields a legal schedule. Both first derivatives of $A_L$ vanish there: the $b$ equation is the definition of $L$, and the $t$ equation is
$$
\frac1{(1-v)^2}-\frac4{v^2}+\frac{2v}d+L(1-2v+d)=0.
$$
Multiplication by $v^4(1-v)^2 d^2$ gives $B(v)$. Stationarity alone is not a global certificate.

**Central region $129/200\le t<1$.** Exact subtraction and completion of the square give
$$
A_L(t,b)-A_L(v,d)=
\left(\frac1{(1-v)^2(1-t)}+\frac4{v^2t}+
      \frac{d-b/4}{d^2}-L\right)(t-v)^2
 +\frac{\big[v(b-d)-(d-b/2)(t-v)\big]^2}{d^2b}.
$$
The three positive terms in parentheses are bounded below by $48.9,6.7,3.5$, respectively, using $b\le1/4$ and the rational bounds above. Their sum exceeds 59. Equality is possible only at $(v,d)$.

**Small region $0<t\le129/200$.** Here $Lt^3<16$ so that
$$
A_L(t,b)-A_L(t,t^2/4)=\frac{(t^2/4-b)(4-Ltb)}b\ge0.
$$
An equal pair leaves no feedback benefit, so the preallocation support for $L<L_0$ gives $A_L(t,t^2/4)\ge9+Lp_0$. This is strictly above $A_L(v,d)$: for instance the certified estimate $1+a(v,d)<11.50694661502$ and $L>58$ suffice.

Consequently $A_L(t,b)\ge A_L(v,d)$ globally. Since all candidate centers have the same $m=p_*$, applying their supporting inequalities to each other and using strict equality proves uniqueness of the center and of the specified root. Taking expectations gives the lower bound for any randomized causal clock satisfying the mean cap. Padding covers earlier finishes. The exact total optimum is
$$
\boxed{1+a(v,d)}.
$$
The first duration is $1-v$; after a miss choose the two positive roots of $X^2-vX+d$ in either order, and after a hit use $v/2$ twice. Numerically the miss path is approximately $(0.2397423,0.2052143,0.5550434)$, whereas the hit path is $(0.2397423,0.3801288,0.3801288)$. These decimals are explanatory, not the feasibility certificate.

The Lean enclosure is $(11.50694661500,11.50694661502)$. The independent rational oracle tightens it to $(11.5069466150119,11.5069466150120)$, proving a gap strictly between $0.2930533849880$ and $0.2930533849881$ versus $59/5$. This comparison holds the **deadline** fixed, not the worst-path energy of the continuous optimum. At a simultaneous peak cap of $59/5$, the simple rational policy in section 1 still gives at least $9/35$ expected savings; no claim is made here that it minimizes expectation under that additional cap.

## 4. Positive-noise stress and scope

Change only the hit symbol: independently flip it with probability $\eta=1/1000$, retaining the erasure probabilities and the same fixed truth. Use the simple rational schedule from section 1 and return the first reported sign, abstaining on complete erasure. Its exact risk is
$$
r'=p_*/3+(1-p_*)\eta=197599/2187000.
$$
At this **new** risk cap every preallocated policy, even with an unlimited decoder, must have all-erasure probability at most $3r'$, since an erasure-only record is still uninformative. Therefore the preallocated cost is at least
$$
10+L_0(p_0-3r')=1165609/100000.
$$
The causal witness still costs $404/35$, a strict advantage of at least $79263/700000$. This establishes robustness of a separation, not the noisy optimum, nor the miss-word compiler for arbitrary posterior updates. The noisy grid oracle allows a full vote-count posterior on both sides; the witness itself needs only the first sign and its receipt position.
