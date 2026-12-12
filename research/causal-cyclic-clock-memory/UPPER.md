# A periodic finite chart, with no epoch

Fix the [experiment](MODEL.md) with $p\ge2$ and $P\ge1$ integers, $0\le\eta\le1$ real, $0<\delta<1$. All constants below are static. For inverse ages write $\phi(y)=y^{-1/p}$, $y>0$. Letters $A_a$ will be called neutral and $B_i$ loads. Every record will cover a set of true states and prescribe an upper center $\hat x$. Each transition must work for the **entire** covered set, including states coming from different cycles. Almost all work is in arranging that one-step closure.

## 1. Parameters and what has to be synchronized

Put

$$
r=\frac{\delta}{16p},\qquad
\tau=\frac{5\delta}{6},\qquad N=r^{-p},\qquad K=(\eta/r)^p.
$$

Thus $32r\le\delta$, $\tau+2r\le\delta$ and $8pr\le\tau$. If $\eta=0$, set $\beta=0$ and omit the young lane below. Otherwise take

$$
n=\lceil P/\eta\rceil,\qquad \beta=P/n.
$$

Then $\beta\le\eta\le2\beta$ and $(\eta-\beta)P\le\eta^2\le1$: use $P\le n\eta<P+\eta$ and $\beta\le\eta$. In the young lane, replace the extra speed by $\beta$; in the late lane, omit it entirely. In general one cannot simply use the absolute-date construction modulo $P$. A width dividing an arbitrary nonzero $\eta$ need not divide $P$. Rounding $\eta$ for all time without any error protection would not solve that difficulty.

For $\eta=0$ the construction simplifies: no high grid or young lane is needed on any reachable path. The late lane alone tracks a unit increment exactly on a local dyadic tree with top width $P$. Its capped cells account for the $N/P$ term. No division of $P$ by an irrational increment is needed in either case.

## 2. The local reserve that prevents stale errors from accumulating

For $0<x,u\le1$, $u-x\le T$, $a\ge1$, let $g=(1+a u^p)^{-1/p}$. We have

$$
A_a(u)-A_a(x)\le gT,\qquad
2p(1-g)\ge u^p .
$$

The first inequality follows from the nonincreasing multiplier when $x\le u$ and monotonicity otherwise. The second follows from $p(1-g)\ge1-g^p=a u^p/(1+a u^p)\ge u^p/2$. Thus if $2p\rho\le T$ and $\rho\ge0$,

$$
A_a(u)-A_a(x)+\rho u^p\le T. \tag{1}
$$

For $0<s\le b$, $s\phi(s)\le b\phi(b)$ implies
$s(\phi(s)-\phi(b))\le(b-s)\phi(s)$. Consequently, for modeled advance $0\le a'\le a$,

$$
A_{a'}(u)-A_a(u)\le(a-a')u^{p+1}.
$$

Combining with (1), if $(a-a')u\le r$ and $2pr\le T$,

$$
A_{a'}(u)-A_a(x)\le T. \tag{2}
$$

In (2) the number $u$ will be the *lower nominal endpoint* of a cell, not necessarily the center and not necessarily above the truth. The bound is useful precisely because all admissible truths share the same successor rule. There is no summation of errors over an unknown number of epochs.

## 3. Phase-aligned cells

Use two separate lanes. The young lane has width cap $d=\beta$, modeled extra speed $e=\beta$ and allowance $T=\tau$. The late lane has $d=P$, $e=0$, $T=\tau+r$. In either lane $P/d$ and $e/d$ are integers. Phase $t$ is represented by $0,\ldots,P-1$.

A cell is $[s,s+w)$, with $w=d\,2^{-j}$, $j\ge0$ integral, and $t-s$ an integer multiple of $w$. Safety means

$$
s>0,\qquad w^p\le r^p s^{p+1}. \tag{3}
$$

Use only **maximal** safe cells of the lane. At any point $y>0$ one exists: arbitrarily fine aligned cells containing $y$ have $s\ge y/2$ and satisfy (3). Choose the smallest admissible depth. The grids are nested, hence maximal safe cells in a lane at a fixed phase are disjoint. Any aligned safe cell can be promoted to its maximal safe ancestor, which contains the entire original cell. Promotion decreases or preserves the left endpoint and increases or preserves the right endpoint. The half-open convention resolves boundary ties; closed inequalities below also cover boundary truths.

A retained cell must additionally satisfy

$$
s+w\ge1,\qquad
s\le \begin{cases}K&\text{young},\\N&\text{late},\end{cases}
\qquad
(\eta-e)\phi(s+w)\le r. \tag{4}
$$

The set of truths covered and the center are

$$
0<x\le1,\quad x\le\phi(s),\quad
\phi(s+w)-x\le T,\qquad
\hat x=\phi(\max\{1,s\}).
\tag{5}
$$

In particular this is **not** an assertion that the true inverse age lies in the cell. Let $s'=\max(1,s)$. By (3), $w\phi(s')\le r s'$. The inverse-age inequality from section 2 yields $0\le\hat x-\phi(s+w)\le r$. Therefore $0\le\hat x-x\le T+r\le\delta$. The separate overflow name covers $0<x\le r$ with center $r$.

### Advancement, including the wrap edge

On input $A_1$ use $a'=1$. On $A_{1+\eta}$ use $a'=1+e$. Advance the phase to $t'=(t+1)\bmod P$ and replace the cell by $[s+a',s+w+a')$. It is still aligned:

$$
t'-(s+a')=(t-s)-(a'-1)-kP,\qquad k\in\{0,1\}.
$$

All three terms on the right are multiples of $w$, including on a wrap, by the cap choices. Safety is preserved because the left endpoint increased. The true upper bound follows from $x^{-p}\ge s$ and $a\ge a'$. For the lower bound use (2) with $u=\phi(s+w)$, using the last guard in (4): $\phi(s+w+a')-A_a(x)\le T$. Thus (5) holds for the shifted cell. The guard still holds since the right endpoint only increased. Promote to the maximal safe ancestor at $t'$. Promotion preserves (5) and the guard for the same reasons. Apply the following refresh step.

### Refresh and switching trees

If the promoted $s\ge N$, the true state is at most $r$, so use overflow. Neutral letters keep it there. If the appropriate age cap in (4) holds, keep the cell. Otherwise it is young with $K<s<N$. The current center is at most $r/\eta$ and at most $\tau+r$ above the truth. Use its inverse age $s'=\max(1,s)$ as a **new** anchor, choose the maximal safe **late** cell containing $s'$, and set $T=\tau+r$. Its left endpoint is at most $s'<N$ and its right endpoint exceeds $s'$, so (4) and (5) hold with $e=0$. This costs only the one extra $r$ already allocated to $T$. We never assume that the two trees are nested. A neutral segment switches at most once, using the center, not the true age, the old cell's hidden offset or a birth date.

## 4. Loading, the short autonomous grid and initialization

It remains to show how to enter the aligned cells before the guard is necessarily true. The following restart applies to any **computed** upper anchor $0<z\le1$ satisfying

$$
0<x\le z,\qquad z-x+4r z^p\le\tau. \tag{6}
$$

Here $x$ denotes the new true physical state; it is not inspected.

* If $(\eta-\beta)z\le r$, choose the maximal safe young cell containing $z^{-p}$ (late if $\eta=0$), then refresh. Its right nominal endpoint in $x$ is at most $z$, so the guard holds, as do (5) and $s+w\ge1$ before refresh.
* Otherwise use the autonomous high grid. Write $q=p-1\ge1$ and set
  $$
  k=\left\lfloor\frac{z^{-q}-1}{r}\right\rfloor,\qquad
  u=(1+kr)^{-1/q}.
  $$
  Store just the grid tag and $k$. This name covers all $0<x\le u$ with $u-x\le\tau$ and has center $u$. Indeed $z\le u\le1$ and $0\le z^{-q}-u^{-q}\le r$. The inverse-age inequality of section 2 with exponent $q$ gives $u-z\le r u^p$. Also $(u/z)^q\le2$ since $r<1$ and $u^{-q}\ge1$. As $p\le2q$, $u^p\le4z^p$. This proves the claim by (6). Because $(\eta-\beta)P\le1$, entry here implies $z>rP$. Hence
  $$
  0\le k\le z^{-q}/r\le r^{-p}/P^{p-1}\le N/P.
  $$
  No small real residual is kept.

For a neutral letter at a high-grid name with center $u$, compute $z=A_a(u)$. Monotonicity and (1) with $T=\tau$ and $\rho=4r$ give (6), since $z\le u$ and $8pr\le\tau$. Restart from $z$.

On a load, from **any** old name, compute $z=B_i(\hat x)$. The true new state is below $z$ by at most $2\delta/3$, since $B_i'(v)=(v/B_i(v))^{p-1}/2\le2/3$ on $[0,1]$, using $B_i(v)^p\ge3v^p/4$. The bound also has a derivative-free Lean proof using the factorization of differences of powers. As $2\delta/3+4r\le\tau$, (6) holds. Restart at the new phase without resetting the clock. Initialization uses the same rule at phase zero with $z=x=1$.

These transitions depend only on the old record, phase and letter. Arbitrary changes of speed, reloads and phase wraps are covered by induction; there is no finite-horizon qualification.

## 5. Why the chart really uses finitely many names

For each lane split off its capped cells ($w=d$). Encode such a cell by $\lfloor s/d\rfloor$ and the tag. Distinct such cells at a fixed phase are disjoint and hence receive different indices. The upper bounds on these indices are

$$
L=N/P\quad\text{(late)},\qquad
H=2\eta^{p-1}N\quad\text{(young)}
$$

because $K/\beta\le 2\eta^{p-1}N$ when $\eta>0$. Young is absent at zero. The high-grid indices use the bound $L$.

For an uncapped maximal cell, safety and $s\le N$ imply $w\le s$, so $s\ge1/2$. Moreover

$$
r s^{1+1/p}\le8w. \tag{7}
$$

If $w>s/2$ this follows from $r s^{1/p}\le1$. Otherwise the double-width parent has left endpoint at least $s-w\ge s/2$. It is within the lane's cap but fails safety, proving (7).

There is a **single scalar rank**, not an age bin plus a logarithmic depth field. The difference-of-powers inequality at $u=\phi(s)$ and $v=\phi(s+w)$ gives
$w u\le p(s+w)(u-v)$. By (7), $w u\ge r s/8$, so

$$
\phi(s)-\phi(s+w)\ge \frac{r}{16p}.
$$

For another maximal cell beginning to its right, its nominal value is at most $\phi(s+w)$. Thus within each uncapped lane the code $\lfloor16p\,\phi(s)/r\rfloor$ is injective at each phase. Use the **unclamped** left value, which is at most 2 by $s\ge1/2$. Both uncapped indices are bounded by $S=32p/r$.

A single tagged alphabet suffices: overflow, high grid, capped and uncapped young, capped and uncapped late. Its cardinality is at most

$$
1+(\lfloor L\rfloor+1)
+(\lfloor H\rfloor+1)+(\lfloor S\rfloor+1)
+(\lfloor L\rfloor+1)+(\lfloor S\rfloor+1)
\le 6+2L+H+2S\le U_pF .
$$

The phase and code therefore recover the entire record uniquely. For every admissible record and letter one common successor works for every covered state. A fixed table chooses such a successor, decodes and re-encodes by phase, and uses arbitrary fallbacks off the admissible records. In particular, two histories arriving at **the same phase and code** cannot request different successors even if they are many cycles apart. The analysis variables, proof witnesses, endpoints, and centers are not independently stored. The formal compiler in [Compile.lean](Compile.lean) performs this reduction and proves all-word risk. [Frontier.lean](Frontier.lean) gives the quantified size bound.
