# Partial strength: rigidity and a certified finite lower bound

Use the [model](MODEL.md) with $p=(1+\lambda)/2$. Throughout, the controller maximizes the probability of an event. A **harder** event has a **smaller** controlled value at the same fair mass.

## 1. Full and single-opportunity optima cannot generally be shared

Call an event *conditionally ternary* when the fair conditional probability after **every** prefix, including the empty one, lies in $\{0,1/2,1\}$. This is not a restriction on the alphabet. It means that on a still-balanced branch either both children are again balanced or the next bit decides the event.

For $0<\lambda<1$, every balanced event falls into exactly one class:

* Conditionally ternary: $V_{r,s}=p$ for **every** $r+s>0$.
* Not conditionally ternary: $V_{1,0}<p$ and $V_{r,s}>p$ whenever $r+s\ge n$.

Here are the two equality cases that give the result.

**Full availability.** Let $F(x)=x+\lambda\min(x,1-x)$ be the tent bound. Equality at a node implies equality in both child bounds: tilt toward the larger fair mass, and both coefficients $p,1-p$ are strictly positive. Induct from the leaves. If child masses lie in $\{0,1/2,1\}$ but the parent does not, the sorted pair must be $(1/2,0)$ or $(1,1/2)$. The tilted interpolation of $F$ exceeds $F$ at the mean by $\lambda(1+\lambda)/4$ or $\lambda(1-\lambda)/4$ respectively. Thus equality implies the whole subtree is conditionally ternary. At the balanced root the bound is $p$.

**One pre.** For any mass $x$, $V_{1,0}\le x+\lambda/2$. A spend gains at most $\lambda/2$ because the two child masses differ by at most one. Waiting has the same bound by averaging. For equality, a spend requires the two masses to be zero and one; a wait requires equality in both children, which inductively must then be balanced and conditionally ternary. Equality cannot hold at a leaf. In either case the parent is balanced and conditionally ternary.

Conversely, in a conditionally ternary balanced tree, wait until the next bit decides the event and use one available opportunity then. Such a node is predictable and must be encountered before reaching a leaf. This gives $p$. At any earlier balanced split both child continuation values are bounded by $p$, and at the deciding split the best value is $p$. Backward induction proves equality for all nonempty budgets. The proofs are [Rigid](Rigid.lean), [One](One.lean) and [Dichotomy](Dichotomy.lean). Neither endpoint $\lambda=0,1$ is covered by the strict dichotomy.

For $n\ge3$ majority on three bits followed by unused positions has one-pre value $1/2+\lambda/4<p$. A coordinate has full-budget value $p$. The two equality cases imply that **no balanced event is simultaneously hardest for $(1,0)$ and any fixed $(r,s)$ with $r+s\ge n$**. This differs from the full-control common extremizer. At $n=1,2$ all balanced events are conditionally ternary.

## 2. Explicit bound for every tree, with no limiting argument

For all $n\ge0$, $r,s\ge0$, $0\le\lambda\le1$, and any event of fair mass $x$, define $w=r+2s$. Then
$$
 \boxed{\quad V_{r,s}(A)\ \ge\
 x+\lambda\,\frac{w}{w+\sqrt{n+9}}\,x(1-x).\quad}
$$
This is [finite_all](Finite.lean) and the legal-strategy version [operational_floor](Replay.lean), including the numerical shift $9$. It is a coarser, fully formal result, separate from the [sharp asymptotic](LOWER.md).

For the elementary proof put $m(x)=x(1-x)$, $S=\sqrt{n+9}$ and $F(w,S,x)=x+\lambda w m(x)/(w+S)$. At a split $x\pm d$ tilt toward the higher mass. Since $m$ is 1-Lipschitz on $[0,1]$, the gain at unchanged parameters is at least
$$
 H=\lambda d\, S/(w+S).
$$
This also proves stability at full availability. Induct on height, using endpoints at leaves and $F(0,S,x)=x$ at zero budget. Suppose the remaining height is $n\ge1$, write $L=\sqrt{n-1+9}$, $D=w+S$, $c=(S+L)D$. For $d^2 c\le m(x)$, wait. The difference between the average of $F(w,L,x\pm d)$ and $F(w,S,x)$ is
$$
 \frac{\lambda w}{(w+L)D}\left[m(x)(S-L)-d^2D\right]\ge0
$$
because $(S-L)(S+L)=1$.

Otherwise, for a charge $j\in\{1,2\}$ with $j\le w$ set $k=D-j\ge S\ge3$. Then $c\le2k(k+2)\le4(k^2-1)$. For either child $y=x\pm d$ select $b=\pm(1-2x)$ with the same sign as the displacement. Using $4m(x)=1-b^2$,
$$
 m(x)^2\le d^2 c\,m(x)\le d^2(1-b^2)(k^2-1)\le d^2(k-b)^2,
$$
where the last gap is $d^2(1-kb)^2$. Thus $m(y)=m(x)+db-d^2\le dk$. This controls the loss of a charge:
$$
 F(w,S,y)-F(w-j,L,y)\ \le\
 F(w,S,y)-F(w-j,S,y)
 =\frac{\lambda jS\,m(y)}{D k}\le jH .
$$
A pre move costs $j=1$ in both children. A post trial only on the low proposal costs $j=2$ in either outcome of that trial but the proposal has probability $1/2$; the high proposal is kept with no loss. Their average costs are thus bounded by the same $H$; the expenditure constraint itself is still pathwise. The same-parameter tilt pays for the change of parameters. This completes the induction.

## 3. Searches for finite counterexamples

At $n=5,\lambda=1/2$ the exact minima of the **excess over the row's fair mass** are:

| Successful leaves out of 32 | $(1,0)$ | $(0,1)$ | $(2,0)$ | $(1,1)$ |
|---:|---:|---:|---:|---:|
| 15 | $7/64$ | $11/64$ | $27/128$ | $33/128$ |
| 16 | $3/32$ | $5/32$ | $3/16$ | $15/64$ |
| 17 | $7/64$ | $11/64$ | $29/128$ | $31/128$ |

The two central budget columns have equal $w$ but different values. The neighboring unbalanced rows need not agree even after subtracting their respective baselines. This is a one-sided objective. In particular $w$ is not an exact finite substitute for the resource pair.

The same check at $n=7,\lambda=1/2$, now by dominance-preserving minimization, gives:

| Successful leaves out of 128 | $(1,0)$ | $(0,1)$ | $(2,0)$ | $(1,1)$ |
|---:|---:|---:|---:|---:|
| 63 | $21/256$ | $9/64$ | $83/512$ | $27/128$ |
| 64 | $5/64$ | $35/256$ | $5/32$ | $105/512$ |
| 65 | $21/256$ | $37/256$ | $85/512$ | $109/512$ |

[EXACT.json](EXACT.json) gives multiplicities and example masks through five, and coordinatewise minima, not multiplicities, for seven. See [COVERAGE.md](COVERAGE.md) for the reduction and independent checks. These finite tables are not extrapolated to prove the asymptotic theorem.
