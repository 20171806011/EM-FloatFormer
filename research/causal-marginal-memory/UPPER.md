# Two online encoders and their costs

Fix an integer $p\ge2$, real $0\le\eta\le1$, and $0<\delta<1$. Both constructions maintain a finite name determining a center $\widehat x$ with $|\widehat x-x|\le\delta$. They use the [same stopping plan](MODEL.md): command $V(\widehat x)$ and write only the sign, answering $z\gamma q_j$. All computations that define the next name are transient. Neither controller can read the true state.

## 1. No clock: spend resolution near the slow endpoint

Let $\tau=2^{-J}$ be the largest dyadic scale at most $\delta$, so $\delta/2<\tau\le\delta$. Cover $[\tau,1]$ by the shells $[a,2a]$, $a=2^{-j-1}$ for $0\le j<J$. Subdivide each into

$$
n_j=\frac{2p}{\tau a^{p-1}}
$$

equal pieces. The integer endpoints in the *indexing* table represent dyadic or rational positions. Include both endpoints, sharing adjacent boundaries. Round any $z\in[0,1]$ upward to its least grid point $Q(z)$. If the result is not $\tau$, then

$$
0\le Q(z)-z\le \tau z^p/(2p)
$$

by the shell mesh. Initialize at 1 and use the single transition $u'=Q(F(u))$ on input map $F$. The claimed invariant is $0\le u-x\le\tau$ with $u=\widehat x$.

All maps are increasing, so $F(x)\le Q(F(u))$. At the smallest point the upper error is automatic. On an $A_a$ write put $g=(1+a u^p)^{-1/p}$. As in the diameter proof, $A_a(u)-A_a(x)\le g(u-x)$. Further,

$$
p(1-g)\ge 1-g^p=\frac{a u^p}{1+a u^p}
 \ge \frac{u^p}{1+u^p}\ge u^p/2 .
$$

Thus $g\tau+\tau A_a(u)^p/(2p)\le\tau$. This local loss of initial discrepancy pays for the rounding error **each time**, however many $A$ letters arrive. On a $B_i$ write, the pre-rounding difference is at most $2\tau/3$ and the added error at most $\tau/(2p)$. This proves the invariant for all words.

The number of names is

$$
1+\sum_{j=0}^{J-1} n_j \le 1+4p\tau^{-p}=O_p(\delta^{-p}),
$$

since $p\ge2$ and each successive shell size at least doubles. The command and all four transitions can be precompiled per grid index. The proof uses a graded grid because ordinary uniform rounding has no constant fraction of the error allowance left over at the neutral endpoint.

## 2. Public dates: store an interval, not a real timestamp

The central idea is to remove the known unit advance by using the external date. Small additional advances must be exact only when recent enough to matter. Set

$$
r=\delta/8,\qquad N=r^{-p},\qquad K=(\eta/r)^p,\qquad \nu=1+1/p .
$$

We describe an exact auxiliary trajectory solely for the proof. At the initial date put its anchor at 1. On a loading letter at date $t_0$ use the anchor $x_* = B_i(\widehat x_{\rm previous})$ computed from the actual **stored** center. Set $\beta=t_0-x_*^{-p}$. During subsequent neutral letters the modeled inverse age is $y=t-\beta\ge1$. Retain the effect of the extra increment by replacing $\beta$ by $\beta-\eta$ on a faster letter while in the young mode. In late mode hold $\beta$ fixed even on such letters. The incoming letter is always observed; the omission is deliberate. Neither $\beta$ nor $t_0$ is stored. The real variable $\beta$ will be contained in the cell carried by the name.

### Aligned cells

Use all right-closed intervals

$$
I=((k-1)w,kw],\qquad w=d\,2^j,\quad j,k\in\mathbb Z,
$$

where $d=\eta$ for $\eta>0$ and $d=1$ otherwise. These form a nested dyadic family. At date $t$ put $s=t-\sup I$, the least modeled inverse age in the cell. A cell is *safe* if

$$
s>0,\qquad w\le r s^\nu .
$$

In young mode impose the additional width cap $w\le\eta$. In late mode impose no cap. For every relevant $\beta$ there is a largest safe cell containing it in the chosen mode: sufficiently small cells work, and $w\le r(t-\beta)^\nu$ bounds the possible widths. Going to a parent doubles width and never increases $s$, so it suffices to promote until the next parent fails. Distinct maximal cells of a mode at one date are disjoint.

Represent a nonoverflow cell by $\widehat x=(\max(1,s))^{-1/p}$. The following rules are causal.

1. On initialization or a new loading letter take the largest safe cell for the computed anchor timestamp. Start young only if $\eta>r$; otherwise start late.
2. On a subsequent neutral letter translate the old cell by $-\eta$ if young and faster, otherwise leave it unchanged. Increase the public date by one. The shifted cell is aligned because each capped width divides $\eta$ exactly, including for nonrational $\eta$ (the quotient is an integer power of two). Its $s$ increases by 1 or $1+\eta$, so it stays safe. Promote to the largest allowed ancestor. This uses only the old cell, not the position of $\beta$ inside it.
3. At any young step, including birth, if the resulting $s\ge K$, switch to late mode and promote again with the cap removed. No future additional increments are applied until the next loading letter. Even if the larger cell reduces its own $s$, the frozen **modeled age** at the switch is at least $K$ and subsequently increases.
4. If the final $s\ge N$, replace the cell by a single overflow name with estimate $r$. It stays there through all neutral letters; a load restarts step 1. Since $K\le N$, a surviving young cell has $s<K$.

At each date order the currently possible maximal cells in each mode by their right endpoints and use a rank plus the mode as the physical name. One can rank all cells satisfying the bounds below, whether actually reached or not. Given a name and the public date, the two endpoints follow without a stored birth date. For example enumerate the possible widths and the integer endpoints with $1/2\le s<N$, retaining only maximal safe cells of that mode. Both endpoints and widths are bounded for that date, with a positive lower width proved below. Re-encode after the next transition using its date. A controller with a finite set of labels thus exists even when the public schedule is not periodic. Only time, **never the input history**, is supplied externally.

### Uniform tracking

Induct over segments between loading letters. The estimate is an upper estimate. If it was at most $\delta$ too high before a load, the anchor is between the new true point and that point plus $2\delta/3$. For the first segment the anchor is exact. Applying the real sequence of neutral maps to the anchor (with all increments) cannot enlarge that difference. Compare this latter trajectory with the auxiliary one.

* Before switching, the modeled inverse age includes every increment exactly. After switching, let $l$ be the number of subsequent neutral steps. The omitted extra inverse age is at most $\eta l\le\eta y$. At switching $y\ge K$; for a late birth when $\eta\le r$ use $y\ge1\ge K$. Thus the induced spatial error is at most $\eta y^{-1/p}\le r$. To see the first bound, for $0<s\le t$, $u=s^{-1/p}$ and $v=t^{-1/p}$, one has $s u\le t v$ and hence $s(u-v)\le(t-s)u$.
* For a nonoverflow cell, $s\le y<s+w$. Replacing $y$ by $s'=\max(1,s)$ increases the spatial coordinate by at most $w(s')^{-1-1/p}\le r$, by the same inequality. This proves the asserted one-sided estimate. If $s\ge N$ the true point is at most $y^{-1/p}\le r$ and remains so under neutral letters. The overflow estimate is safe.
* The total error is at most $2\delta/3+2r<\delta$. Every load can therefore start a new segment. Errors are never charged once per elapsed step.

### Counting at one date

A surviving maximal cell satisfies $s<N$, so $w\le r s^\nu\le s$. Since $y\ge1$ and $y<s+w$, one has $s\ge1/2$. Unless a young cell is at its cap $w=\eta$, it also satisfies

$$
w\ge r s^\nu/8.
$$

Indeed this follows at once if $w>s/2$. Otherwise the parent has $s'\ge s-w\ge s/2>0$. Its failure implies $2w>r(s/2)^\nu$, sufficient since $\nu\le2$. For a capped width below $\eta$ the double-width parent is also within the cap, so the same argument applies.

In a band $2^j\le s<2^{j+1}$, $j\ge-1$, right endpoints in a given mode lie in an interval of length $2^j$. Disjoint cells force successive endpoints to be separated by at least the minimum width in the band. The number of late cells there is at most $1+8r^{-1}2^{-j/p}$. For young cells add at most $2^j/\eta$ to this bound. Sum the geometric terms: the first contribution over all bands is $O_p(r^{-1})$, including the $O(\log N)$ unit terms. The extra term occurs only for $\eta>r$ and $2^j<K$, and then sums to $O(K/\eta)$. Together with overflow, the number of names is

$$
O_p\!\left(r^{-1}+\eta^{p-1}r^{-p}\right)
=O_p\!\left(\delta^{-1}+\eta^{p-1}\delta^{-p}\right).
$$

There is no hidden singularity at $\eta=0$: young mode is omitted altogether when $\eta\le r$. This construction does not use a history-dependent clock, an input-dependent stopping time known in advance, or free access to the count of faster letters.
