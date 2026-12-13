# A first-hit obstruction without mixing assumptions

The key fact is about **any** finite homogeneous Markov chain. It does not assume an unbiased counter, monotone paths, finite expected exit time, eventual absorption or an initial stationary distribution.

## Window theorem

Let $T$ be the first exit from a set of at most $m$ live states, counting an initial outside state as $T=0$ and nonexit as $T=\infty$. Fix integers $L>m$, $W\ge1$, and real $0\le e<1$ with $6W\le e(L-m)$. Then

$$
\Pr\{T\in[L,L+W]\}\ \le\ 1-(1-e^2)^m/16 .
\tag{1}
$$

First prove this for each initial state; averaging gives any initial law. Everything below is truncated at $U=L+W$; no measure or infinite series is needed. The Lean endpoint is [window_obstruction](FirstHit.lean).

## 1. A finite loop operator

A return row has nonnegative weights $b_\ell$ for lengths $\ell=1,\ldots,U+1$, with total $B\le1$. All time profiles vanish after $U$. For a reward profile $f$, let $F$ be defined backwards by

$$
F(t)=(1-B)f(t)+\sum_\ell b_\ell F(t+\ell).
$$

This is a geometric sequence of return loops, including a possible row $B=1$. Together with $f$ keep two companion profiles $s,r$. Their updated versions are

$$
\begin{aligned}
S(t)&=(1-B)s(t)+\sum_{\ell\le W} b_\ell S(t+\ell),\\
(1-eB)R(t)&=(1-B)r(t)+(1-e)\sum_\ell b_\ell R(t+\ell).
\end{aligned}
$$

$S$ keeps only small loops and $R$ thins whole loops independently with deletion probability $e$. Algebraically the second row is $R(t)=(1-B)r(t)+\sum b_\ell[e R(t)+(1-e)R(t+\ell)]$. The profiles are proof devices; there is no modified physical transition matrix supplied to the agent.

Start with $f=s=r$ the indicator of $[L,U]$. After $d$ row operations we claim the following, with $c=(1-e^2)^d$:

* The profiles lie in $[0,1]$. For $v>t+W$, $f(t)+f(v)\le1$.
* $2f(t)\le1+s(t)$.
* For $u\le t$, $s(t)+r(u)\le1+D(t,u)$, where

$$
D(t,u)=
\begin{cases}
0, & t-u>W,\\
\displaystyle\frac{4W-2(t-u)}{2W+e(L-t)_+}, & 0\le t-u\le W .
\end{cases}
$$

* $c(1-r(t))^2\le1-f(t)$.

These are immediate at $d=0$: in particular two simultaneous hits require $t\ge L$ and $t-u\le W$, hence $D\ge1$. For the induction step, work backwards in $t$ in each row.

**Large loops.** Bounds and disjointness are preserved by the first recursion, using the same future shifts for both arguments. If $2F(t)>1$, each $\ell>W$ has $2F(t+\ell)\le2-2F(t)<1$. For short loops use $2F(t+\ell)\le1+S(t+\ell)$. Summing with the terminal term gives $2F(t)\le1+S(t)$. If $2F(t)\le1$ this already holds.

**Small loops.** For $u\le t$ and $1\le\ell\le W$,

$$
eD(t+\ell,u)+(1-e)D(t+\ell,u+\ell)\le D(t,u).
$$

Indeed if $t-u>W$ every term vanishes. Otherwise let $a=4W-2(t-u)$ and $b=2W+e(L-t)_+$. The new numerator after a deletion is at most $a-2\ell\ge0$, including when the new gap is too large. The common new denominator $b'$ is at least $b-e\ell$. Thus the left side is at most $(a-2e\ell)/b'\le a/b$ since $a\le2b$. Substitute this into the two recursions for $S$ and $R$ using the deletion form. Long loops contribute no $S$ and at most 1 in the $R$ term, proving the pair bound. See [Envelope.lean](Envelope.lean).

**Quadratic transfer.** Use the equivalent family of inequalities
$c[2z(1-r)-z^2]\le1-f$ for all real $z$. Write $d_0=1-e^2$. For the terminal term use the old inequality with test $z d_0$ and coefficient $c$. For each return term use the backward induction inequality with test $z(1-e)$ and coefficient $c d_0$. Weighted addition yields the new inequality with coefficient $c d_0$ and test $z(1-eB)$: the linear part follows from the recursion for $1-R$, and the quadratic cost is covered because

$$
(1-eB)^2-\big[(1-B)(1-e^2)+B(1-e)^2\big]=e^2(1-B)^2\ge0 .
$$

Since $1-eB>0$, these tests exhaust the reals. See [Dual.lean](Dual.lean). This step avoids any assumption that the chain itself has a particular parametric waiting-time law.

For $t,d\le m$ the window condition gives $D(t,t)\le1/2$. If $f(t)>7/8$, then $s(t)>3/4$, so $r(t)\le3/4$ and $1-f(t)\ge (1-e^2)^m/16$. Otherwise the same conclusion holds trivially. This is [payoff_cap](Window.lean).

## 2. Why this controls an arbitrary kernel

Here is the elimination argument behind [Taboo.lean](Taboo.lean) and [Elimination.lean](Elimination.lean). It only uses finite path sums. Let $A$ be the live set and $K$ the transition matrix. Use a nonnegative terminal weight $h$ satisfying $Kh\le h$ on $A$; initially $h=1$. Denote by $P_j(f,t)$ the expected reward $h(X_T)f(t+T)$ for exit from $A$ starting at $j$, zero if exit occurs too late. This is at most $h_j$ by finite induction.

For a live starting state $i$, taboo it by replacing $A$ with $A'=A\setminus\{i\}$. Let $q_j$ be the probability that the first exit from $A'$ is at $i$ within $U$ steps starting at $j$, including time zero. Use the new terminal weight $h'_j=h_j-h_iq_j$. It is nonnegative by the preceding finite bound, equals $h$ at old outside states, and vanishes at $i$. It is superharmonic on $A'$ since $q_j\le(Kq)_j$ there (the right side allows one additional step). Write $P'$ for the new score.

Take $b_\ell$ to be the first-return probability at time $\ell$ from $i$ before exiting $A$, truncated at $U+1$. Then $B=(Kq)_i$ and $(Kh')_i\le(1-B)h_i$. Splitting a path at its first return or its exit gives

$$
P_i(f,t)=\sum_jK_{ij}P'_j(f,t+1)+\sum_\ell b_\ell P_i(f,t+\ell).
$$

If $B=1$ the first term is zero and the whole score vanishes by backward induction. Otherwise, with $F$ the loop transform of $f$,

$$
(1-B)P_i(f,t)=\sum_j K_{ij} P'_j(F,t+1).
$$

Indeed the right side satisfies the same finite recursion as the left, by linearity and commutation of time shifts. There is no normalization by a zero mass.

Induct on remaining live states, increasing both $t$ and the number of transforms by one upon each elimination. At an outside start use the profile bound from section 1 times $h_j$. At a live start apply induction to $P'_j(F,t+1)$ and use $(Kh')_i\le(1-B)h_i$. Throughout, $t,d\le m$. Starting with $h=1$ and $t=d=0$ proves (1). The terminal weight is an analytical upper bound, not an observable state of the writer.

## 3. Turning all-prefix physical success into a first hit

Fix a [writer](MODEL.md) with at most $m\ge1$ names. Use one particular neutral symbol $A$. After a $B_1$ load, condition on the previous word and the resulting name. For an idle stretch of length $U=L+W$ suppose, with $\phi(s)=s^{-1/p}$,

$$
\phi(L+1)-\phi(L+W+1)>3\delta .
$$

Take the live set to be names whose conditional stop plan **fails at the end** of this stretch. Each prefix before $L$ has $x\ge\phi(L+1)$ since the post-load inverse age is at most 2. The final state satisfies $x\le\phi(L+W+1)$. By the physical two-state obstruction, a name passing before $L$ must belong to the live set. A passing final name is outside. Thus survival at all these stops implies first exit in $[L,L+W]$, even if the name could later reenter. The set is chosen for the proof, not exposed to the writer.

The bound is uniform after every load, so on $n$ repetitions of the predetermined block $B_1 A^U$ survival is at most $[1-(1-e^2)^m/16]^n$, by conditioning, not independence of blocks. Including the empty prefix only decreases survival. [Testing.lean](Testing.lean) and [Survival.lean](Survival.lean) implement this comparison between the two recursions for probabilities.

## 4. Explicit window

Set $D=64m$, $q=p\delta/\phi(D)$. Suppose $q\le1/256$. Take

$$
L=D-1,\qquad W=\lceil 8qD\rceil,\qquad e=64q+8/D .
$$

Then $1\le W\le D$, $e\le1/2$, $6W\le e(L-m)$ and each block has length $D+W\le128m$. By the factorization of a difference of $p$th powers,

$$
W\phi(D)\le p(D+W)(\phi(D)-\phi(D+W)).
$$

Since $W\phi(D)\ge8p\delta D$, the required strict gap exceeds $3\delta$. [Scaled.lean](Scaled.lean) treats the ceiling and the strict inequality. This is not an argument about waiting for an exceptionally unlikely run of modal transitions; it yields the finite reliability exponent in [the matched law](INVERSION.md).
