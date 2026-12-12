# From finite residue gaps to the whole lower limit

Work under the exact [experiment](MODEL.md). All ordinary words are legal. A machine must achieve the given excess at each such word. At positive tolerance a finite width always exists, so the least feasible width is attained by well-ordering. We write $M=M_w(\varepsilon)$. None of the lower bounds below needs a cap on the number of post-read names. Three suffice for the upper bounds.

## 1. A change of design is not a new physical measurement

For the same old word the two normalized mode scores $(x,y)$ are **independent of the numerical calibration used to design the controller**. The ordinary input law is identical at every calibration. The reference changes how the normalized scores are combined. For either receipt $r$,
$$
 |h_{w,r}-h_{v,r}|=|w-v|\,|x-y|\le |w-v|.
$$
With fixed report $b$, the unscaled contribution to eight times the excess at threshold $q$ is
$$
  \ell_b(u)=
  \begin{cases}(q-u)_+,& b=1,\\(u-q)_+,& b=0.\end{cases}
$$
This expression is 1-Lipschitz even across equality, where either report has zero excess. Thus for **any one report table** $T$,
$$
 |\Delta_w(z,T)-\Delta_v(z,T)|\le |w-v|/2.
$$

Reuse the same initial name, transition, rewrite and decoder. On a fixed ordinary word and each potential receipt, that unchanged machine defines the same table $T$ for both calculations. The two excesses subtract their **own** full-history optima; the active receipt is fair conditional on the old word in either model. The comparison is not a claim that the raw conditional risks or the latent laws are identical. An $e$-feasible machine designed at $v$ is $(e+|w-v|/2)$-feasible at $w$. In particular no loss allowance is spent on approximate old writes if the machine was exact at $v$.

The [rational constructor](PROOF.md) gives at most $(12d)^2+1$ names whenever $dv$ is integral, reduced or not. Consequently
$$
 v=a/d\in[1/2,1],\quad |w-v|\le 2\varepsilon
 \quad\Longrightarrow\quad
 M_w(\varepsilon)\le (12d)^2+1. \tag{A}
$$
The idealized design can depend on known constants. On the actual stream the finite code encounters only a visible letter, or at stopping a visible reference bit. It neither simulates a new reference at $v$ nor observes an old latent label.

## 2. A finite-scale lower certificate

For integer $K\ge2$ define
$$
 S_w(K)=K\min_{1\le h<K}\|hw\|.
$$
Use $S_w(1)=+\infty$ by convention. For any $0<c\le K/32$,
$$
 \boxed{S_w(K)\ge c,\quad 2048K^2\varepsilon<c
 \quad\Longrightarrow\quad M_w(\varepsilon)\ge K^2/256.} \tag{B}
$$
Indeed all the first $K$ fractional parts, starting at zero, are pairwise separated in ordinary distance by at least $c/K$; apply the [actual-machine packing inequality](PROOF.md) with $\rho=c/K$. It uses both even- and odd-length continuations to generate transverse tests and separates any two colliding names by a common legal future. No mere instability of numerical representation is used.

The upper price $\varepsilon M_w(\varepsilon)\le5777$ at every $0<\varepsilon\le1$ follows from the [short-test compiler](PROOF.md). These are not intended as optimized constants.

## 3. Exact classification of a uniform rate

Suppose $d\|dw\|\ge c>0$ for all positive $d$; decrease $c$ if necessary to $1/32$. Then $S_w(K)\ge c$ for every $K$. For a feasible machine of width $m$ take the first $K$ with $K^2>256m$. Since $K\ge2$, we have $K^2\le4(K-1)^2\le1024m$. The forcing condition in (B) must fail, so $\varepsilon m\ge c/2^{21}$.

Conversely suppose the infimum is zero. Given $\eta,b>0$ take $\delta=\min(1/4,\eta,b/145)$ and integers $d>0,a$ with $d|dw-a|<\delta$. Then $v=a/d$ is legal: an integer strictly below $d/2$ lies at least $1/2$ below $dw$, and one above $d$ lies at least one above $dw$. Set $\varepsilon=\delta/(2d^2)$. This is strictly between zero and $\eta$, and $|w-v|<2\varepsilon$. By (A), $\varepsilon M_w(\varepsilon)\le145\delta/2<b$. This includes rational $w$ without ever requiring a zero tolerance in the limiting argument.

Together these prove the exact uniform-rate criterion and its failure by arbitrarily small normalized prices. If desired, an asymptotic positive lower bound is equivalent here to one on $(0,1]$, since every width is at least one.

## 4. Every irrational has arbitrarily small scales of positive price

For every $\tau>0$ some positive integer $d$ has $|dw-a|<\tau$ for an integer $a$: choose $N>1/\tau$, bin the first $N+1$ fractional parts into $N$ equal bins, and subtract a pair in one bin. If $w$ is irrational, the minimum distance for any finite initial set of positive denominators is strictly positive. Choosing $\tau$ below this minimum gives a first successful denominator $d$ beyond any prescribed length.

For $1\le h<d$ and any integer $b$,
$$
 |dw-a|<\tau\le |hw-b|.
$$
The integer $ha-db$ is not zero: if it were zero, the shorter residual would be $h/d$ times the longer one. Hence
$$
 1\le |ha-db|
 \le d|hw-b|+h|dw-a|
 < 2d|hw-b|.
$$
Thus $S_w(d)\ge1/2$. Apply (B) with $c=1/32$ and
$\varepsilon=1/(131072d^2)$. This forces $\varepsilon M_w(\varepsilon)\ge2^{-25}$ at arbitrarily small tolerances. For rational $w$ a bounded exact width works at all positive tolerances, so the product instead tends to zero.

## 5. Absolute comparison of the two lower limits

Write $D=\liminf_{d\to\infty}d\|dw\|$ and $V=\liminf_{\varepsilon\downarrow0}\varepsilon M_w(\varepsilon)$. Two strict recurring-cut implications give the constants.

**Upper.** Suppose $d|dw-a|<c$ at arbitrarily large positive denominators, for some $c>0$. Choose such $d$ larger than $\max(1,2c,c/\eta)$. As in Section 3, $a/d$ is a legal design, and $\varepsilon=c/(2d^2)\in(0,\eta)$. By (A),
$$
 \varepsilon M_w(\varepsilon)<145c/2
$$
because $d>1$. Taking the infimum over recurrent $c$ yields $V\le145D/2$.

**Lower.** Suppose some $c>0$ is **not** a recurrent strict upper cut of $d\|dw\|$. Beyond some $n$, every $h>n$ has $h\|hw\|\ge c$. This excludes rational $w$. The finitely many positive $h\le n$ have a strictly positive minimum distance. Thus for every sufficiently large $K$,
$$S_w(K)\ge c,\qquad K\ge32c.$$
Choose $N\ge1$ so both statements hold for all $K\ge N$. Given any
$0<\varepsilon<c/(16384N^2)$ put $\delta=16384\varepsilon/c$. The least $K\ge1$ satisfying $\delta K^2\ge1$ has $\delta K^2\le4$ and $K\ge N$. Consequently
$$
 \frac{c}{16384}\le K^2\varepsilon\le\frac{c}{4096}.
$$
By (B), $\varepsilon M_w(\varepsilon)\ge c/2^{22}$. Thus if prices strictly below $c/2^{22}$ recur at arbitrarily small tolerances, errors $d\|dw\|<c$ must recur at arbitrarily large denominators. Taking infima gives $D\le2^{22}V$.

**Why strict recurring cuts are lower limits.** A real number is in the arithmetic cut set if every final tail of denominators contains a value strictly smaller, and similarly in the price cut set for every interval $0<\varepsilon<\eta$. The infimum of each cut set is the supremum of the corresponding tail infima: a cut is at least every tail infimum, while any number strictly greater than their supremum belongs to the cut set. It does not matter whether equality recurs at the endpoint. These sets are nonempty and bounded below by zero; the uniform upper price and the preceding lower implication already ensure nonemptiness of both. The formalization works directly with these cuts and their real infima. It quantifies over feasible widths, which gives the same cuts as the least width by attainment.

This comparison describes the lower envelope and recurrent high costs. It does not recover a constant-factor optimum from just the best rational approximation at **each** individual tolerance.
