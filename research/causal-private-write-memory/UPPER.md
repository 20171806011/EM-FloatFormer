# A common all-word random encoder

Fix the [experiment](MODEL.md) with $p\ge2$, $\eta=0$, $0<\delta<1$. Let

$$
a=\delta^{2/(p+2)},\quad N_*=a^{-p},\quad r=\delta/16,\quad
n=\lceil64N_*\rceil,\qquad h=a/n .
$$

We have $\delta\le a\le1$, $a^p\le\delta$, $h a\le\delta^2/64$ and $h\le r$. The high part of the state space is represented by a **deterministic** aligned interval. Only the low part uses private randomization. No phase or count is supplied to either.

Each name $i$ specifies a center $u_i\in[0,1]$. We assign a nonnegative potential $\Phi_i(x)$ dominating $(u_i-x)^2$. This potential is for verification only. The machine cannot evaluate it because it does not know $x$. The invariant will be $\mathbb E\Phi_{I_w}(x_w)\le\delta^2$ at *each* fixed word $w$.

## 1. Low names: use the drop in the stored value once

Use the $n+1$ grid values $u=jh$, $0\le j\le n$, covering $[0,a]$. Define

$$
\Phi_u(x)=(u-x)^2+h u .
$$

On either neutral input let $v=A(u)$. If $v=u$, keep $u$ (this includes 0). Otherwise use a fresh random draw to round $v$ to adjacent grid values $g,g+h$ with probabilities $1-\theta,\theta$ where $\theta=(v-g)/h$. They can be chosen with $g+h\le u$, since $u$ is a grid point above $v$. Then

$$
\mathbb E U'=v,\qquad
\operatorname{Var}(U')=(v-g)(g+h-v)\le h(u-v).
$$

As $A$ is 1-Lipschitz, for **every** physical $x$,

$$
\mathbb E\Phi_{U'}(A(x))
=(v-A(x))^2+\operatorname{Var}(U')+hv
\le (u-x)^2+hu=\Phi_u(x).
\tag{1}
$$

The additive term $hu$ pays for all the accumulated variance. There is no independent error charge once per elapsed step. It is the *stored* value $u$ that is small, not necessarily the true $x$. Assuming the truth had entered the same regime would be invalid after random updates.

## 2. High names: deterministic age cells

Write $\phi(y)=y^{-1/p}$ for $y>0$. A high record is a maximal safe interval $[s,s+w)$ with $w=2^{-j}$, integer $j\ge0$, and $s$ a multiple of $w$. Its safety condition and retention limits are

$$
s>0,\quad w\le r s^{1+1/p},\qquad s+w\ge1,\quad s\le N_*.
$$

Maximality concerns safety and alignment, not the retention cut. Maximal cells containing a positive point exist by taking the coarsest safe level. Cells are nested or disjoint. The top width 1 is chosen so that a neutral letter translates **every** cell exactly by 1 before any coarsening. These facts are checked in the earlier [alignment proof](Alignment.lean), here specialized to the one-phase case.

Write

$$
u(s)=\phi(\max(1,s)),\qquad
D(s,w,x)=\max\{0,\phi(s+w)-x,\ x-\phi(s)\},\qquad
H(d)=(d+2r)^2+ha .
$$

Use center $u(s)$ and potential $\Phi_{s,w}(x)=H(D(s,w,x))$. For any safe cell with $s+w\ge1$, even beyond the retention cut,

$$
|u(s)-x|\le D(s,w,x)+r. \tag{2}
$$

Indeed for $0<b\le c$, $b(\phi(b)-\phi(c))\le(c-b)\phi(b)$, since $b\phi(b)\le c\phi(c)$. Take $b=\max(1,s)$, $c=s+w$ and use $w\phi(b)\le rb$. This also handles the clamp at 1. The term $D$ measures the distance to the nominal interval, **not** a requirement that all reachable truths lie in it.

**Install.** For any maximal safe cell with $s+w\ge1$ retain the high name if $s\le N_*$. Otherwise $u(s)\le a$; take the low grid point below $u(s)$ within distance $h$. By (2) and $h\le r$, its potential is at most $H(D(s,w,x))$ for every true $x$.

**Neutral update.** Shift the high interval by 1 and promote to its maximal safe ancestor. Safety persists and the entire shifted cell is contained in that ancestor. Since $A(\phi(y))=\phi(y+1)$, monotonicity and nonexpansion make the new physical distance $D'$ no larger than the old $D$. In the case $s<1$ the upper constraint is vacuous until the shift; equivalently apply monotonicity to the unclamped upper endpoint. Then install. Equation (2) has already reserved the cost of crossing to the low grid. This high update is deterministic and never increases potential.

## 3. Loads from any name, and initialization

To start at a computed anchor $0<z\le1$, find the maximal safe cell containing $z^{-p}$ and install it. Since $D(s,w,x)\le|z-x|$ for that cell, the resulting potential is at most $H(|z-x|)$, uniformly for all $0<x\le1$. Initialization uses $z=x=1$ and therefore costs at most $4r^2+ha\le\delta^2$.

For a loading letter, compute the anchor $z=B_i(u)$ from the old **stored center**, not the true state. For $0\le u,x\le1$, $|B_i(u)-B_i(x)|\le(2/3)|u-x|$. For example $B_i'(x)=(x/B_i(x))^{p-1}/2$ and $B_i(x)^p\ge3x^p/4$; the Lean proof uses algebra and includes a zero stored center. The new potential is bounded by

$$
H((2/3)|u-x|)
\le \tfrac23(u-x)^2 + 12r^2+ha
\le \tfrac23\Phi_u(x)+\delta^2/3,
\tag{3}
$$

where $\Phi_u$ here denotes the potential of the old record, of either kind. This uses $(b+c)^2\le3b^2/2+3c^2$.

Combining (1), the deterministic high transition, and (3) yields the desired induction for each fixed word. There is no conditioning on a stopping rule or exchange of a maximum with an expectation. At stopping, use command $V(u_i)$ and write the observed sign alone. The normalized physical excess is bounded by squared center error, hence by the expected potential after averaging the private writes.

## 4. Counting a single alphabet

The low grid uses at most $64N_*+2$ names. The high-cell proof gives at most

$$
(\lfloor N_*\rfloor+1)+(\lfloor32p/r\rfloor+1).
$$

Here are the details behind that bound. Since $r^p s\le1$, safety gives $w\le s$, so $s\ge1/2$. Width-1 cells are indexed by $s$ itself. For every finer cell, failure of the double-width parent gives $r s^{1+1/p}\le8w$: this is immediate if $w>s/2$, and otherwise the parent begins at least at $s/2$. The finite difference of powers yields
$w\phi(s)\le p(s+w)(\phi(s)-\phi(s+w))$. Thus distinct finer cells have left $\phi$-values separated by $r/(16p)$ and at most 2. The scalar rank $\lfloor16p\,\phi(s)/r\rfloor$ suffices; no separate scale field is required. The tagged total is at most $(69+512p)N_*$ since $1/\delta\le N_*$.

All record choices, including deterministic anchors and probability rows, are static functions of old name and input. In the formalization [Bands.lean](Bands.lean) constructs the finite type, [Segments.lean](Segments.lean) checks installation, [Neutral.lean](Neutral.lean) verifies every neutral transition, and [Reload.lean](Reload.lean) compiles one kernel family for all words and proves the risk and cardinality bounds. The order includes $p=2$, without an extra logarithm from repeated fine rounding in the high region.
