# Two independent obstructions

Take the [model](MODEL.md), integer $P\ge1$, integer $p\ge2$, real $0\le\eta\le1$ and $0<\delta<1$. Write $m$ for the number of pre-read names of **any** successful deterministic cyclic controller. Its two report vectors may be arbitrary.

## Product lift and public relaxation

Run the cyclic machine autonomously with name $(t,u)$, initialized with $t=0$. On a letter $i$, move to $((t+1)\bmod P,f(t,u,i))$. The stopping plan is exactly the original plan at $(t,u)$. Induction over each actual word identifies both the name and plan. This costs at most $Pm$ names. In the opposite direction, a controller with public dates may compute $n\bmod P$ for free, keeping just the $m$ private names.

These simulations work for any all-word task with the indicated memory and clock interfaces, not just this scalar plant. They imply $m\ge\max\{M_1/P,M_\infty\}$ if the same post-read rights are used throughout. Below we use stronger lower bounds that even allow unrestricted post-read tables. There is no converse from either simulation alone.

## Repeats on a neutral path

In the product machine feed only $A_1$ letters. After $j$ letters, $x_j=(1+j)^{-1/p}$. If a name repeats at $j$ and $j+d$, with $d\ge1$, the same plan must serve $j+kd$ for every integer $k\ge0$. This contradicts the common-plan bound $|x_j-x_{j+kd}|\le3\delta$ if $x_j>4\delta$: take one finite $k$ large enough that $x_{j+kd}<\delta$.

If $Pm(4\delta)^p<1$, among the first $Pm+1$ names there would be such a repeat with $1+j\le Pm$. Hence

$$
\frac{\delta^{-p}}P\le 4^p m.
$$

The contradiction uses the all-stop contract at distinct dates, after the phase has been made part of the name. The next argument, by contrast, only compares names on the **same date**.

## Why the speed term survives every period

For self-containment here is the same-date argument of [the earlier result](https://github.com/20171806011/EM-FloatFormer/blob/2c85e822d3a56c36265c9af18972fe38d59b597d/research/causal-marginal-memory/LOWER.md), with its hypotheses explicit. Even give the machine the exact date. Write $y=x^{-p}$ for analysis, not as a machine register. Neutral letters add $1$ or $1+\eta$ to $y$; loading letters act by $4y/(2+y)$ or $2y/(1+y)$.

**Common-date offsets.** Given any integer $n\ge1$ and spacing $h>0$, choose targets $1+2hi$ up to $n+1$. They can all be approximated within $h/4$ by actual inverse ages in $[1,n+1]$ at one common date $T$. For a target in $[k+1,k+2]$ with $0\le k<n$, use $T-k$ loading letters followed by $k$ unit neutral letters. The loading grid in $1/y$ has mesh at most $2^{-(T-k)}$ on $[1/2,1]$; inversion increases distances by at most four there. Choose $T$ large enough for all $k$. This gives strictly more than $n/(2h)$ true offsets separated by at least $h$.

If two words have equal names on one date, let their inverse ages be $u=x^{-p}\le U$ and $v=z^{-p}\le B^p$. Then

$$
u-v \le B p(3\delta)U .
$$

Only $u>v$ needs checking. Use $u-v=u(1-(x/z)^p)\le up(z-x)/z$, the common-plan bound and $1/z\le B$. Taking $n=1$, $h=16p\delta$, $U=B=2$ forces all names in that pack to be distinct. Thus $1/\delta<32pm$.

**Adaptive marking.** Suppose $\eta>0$ and choose integer $n\ge1$ with $4n\le (\eta/(48p\delta))^p$. Use $h=\eta$ in the pack. At date $T+j$, $0\le j\le n$, subtract $j$ from inverse age to obtain the offset. It changes by zero or $\eta$. Each start $u_i$ follows its own true word while maintaining another attainable offset at most $u_i$ in the current name at the same date. Initially this witness can be the true path itself.

1. If there is such a witness at most $u_i-\eta$, feed the faster letter. Both paths update into the same next name, with a witness still at most $u_i$.
2. Otherwise mark the present (date, name) pair and feed the unit letter. The existing witness works.

Witnesses can be taken from the continuations of the common-date family. They may change from one step to another; they are not extra signals supplied to the controller. All final inverse ages are at most $3n+1\le4n$. The common-name inequality with $U=4n$ and $B=\eta/(48p\delta)$ bounds the final discrepancy by $n\eta/4$. The true offset is $u_i$ plus $\eta$ times its number of fast steps, so at least $3n/4$ dates are marked. Two starts cannot mark the same pair: the lower start's witness would permit the higher one to advance fast. Counting the $nm$ available pairs yields $3n<8\eta m$. This applies to a fixed machine and selects actual input words. The full-support all-word guarantee covers even the selected rare paths.

**Uniformity.** Let $b=\eta/(48p\delta)$ and $n=\lfloor b^p/4\rfloor$. Including $n=0$, the argument yields $b^p<4+(32/3)\eta m$ for $\eta>0$. If $\eta>\delta$, multiply by $(48p)^p/\eta$ and use $1/\eta\le1/\delta<32pm$. If $0\le\eta\le\delta$, the speed term is at most $1/\delta$. Together,

$$
\delta^{-1}+\eta^{p-1}\delta^{-p}
\le [64p+(48p)^p(128p+32/3)]m .
$$

Adding the product-lift inequality proves $F\le L_pm$, including $\eta=0$. The exact all-word controller statement is `Marginal.cyclic_obstruction` in [Cycle.lean](Cycle.lean).
