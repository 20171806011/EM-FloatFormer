# A compact marginal system with a one-test distance

## Theorem

For **every fixed integer $p\ge2$, every real $0\le\eta\le1$ and $0<\delta<1$**, the following single-read experiment has the bounds below, with comparison constants depending only on $p$. Set the excess-risk allowance to $\varepsilon=\delta^2/32$.

The physical state starts at $x=1$. The following four input letters can be appended at **every** prefix:

$$
A_a(x)=\frac{x}{(1+a x^p)^{1/p}},\quad a=1,\ 1+\eta;
\qquad
B_i(x)=\left(\frac{x^p}{2}+\frac{1+i}{4}\right)^{1/p},\quad i=0,1.
$$

The two $A$ letters remain distinct input symbols at $\eta=0$. The real parameter $\eta$ is a known calibration, not random noise, a new side channel, or a hidden variable. Inputs are external and full support; for example, independent uniform letters work. Every finite word, including very rare ones, is tested. The device discloses the letter but not $x$. It may be stopped after **any** finite word, including the empty word. On stopping it must run the same one-read task described below. There is no pre-announced horizon or last-write indication.

* The reachable closure is $[0,1]$. Both the current-task spectral distance $D_0$ and the distance $D$ allowing **all common suffixes** are the same, independent of $p,\eta$. Each has covering number $\Theta(\delta^{-1})$ at radius any fixed positive constant times $\delta$.
* With two or more post-read names, the minimum number of **pre-read** names satisfies

$$
M_{\rm aut}(\delta,\eta)\asymp_p\delta^{-p},\qquad
M_{\rm pub}(\delta,\eta)\asymp_p
  \delta^{-1}+\eta^{p-1}\delta^{-p}.
$$

The lower bounds permit arbitrary post-read memory. Two post-read names suffice for the upper bounds and one cannot meet the allowance. For one terminal compression or one handoff followed by unrestricted memory, $\Theta(\delta^{-1})$ pre-read names suffice and are necessary.
* In particular the excess over the logarithm of the covering number, in **bits**, is
  $(p-1)\log_2(1/\delta)+O_p(1)$ without a clock and
  $\log_2(1+(\eta/\delta)^{p-1})+O_p(1)$ with public dates. Public dates recover the covering law up to bounded bits exactly along families with $\eta=O(\delta)$. For fixed positive $\eta$, both leading bit coefficients against $\log_2(1/\varepsilon)$ are $p/2$, whereas the covering coefficient is $1/2$. No constants are asserted uniform in $p$.

The [lower](LOWER.md) and [upper](UPPER.md) arguments give the bounds. These are matched **orders**, not exact finite integer optima.

### What memory is being counted?

An autonomous deterministic controller has a fixed initial name, a single update table $(m,i)\mapsto m'$ and a single stopping plan per name. The update consumes the current letter and discards it. There is **no free time**, no retained input, public random tape, precision accumulator or unrecorded mutable workspace. Names can be reused; the union of all physical names is charged. A public-date comparator sees only the integer date $t$ (number of letters processed) for free. Accordingly, its transition can be $f_t(m,i)$ and its entire stopping plan may depend on $t$. The date is the same for all histories of that length and cannot be written by the controller. The charge is the maximum number of names at a date, since the same labels can be renamed between layers. We even allow date-dependent answer tables in the public lower bound. Neither construction needs a date for the final answer after the read. This strong comparator is not a claim that a physical clock costs nothing.

Both models allow arbitrarily chosen static constants, program tables and transient exact arithmetic. They measure persistent finite names, not computation time or the size of a program implementing real comparisons. A public date can be used for arithmetic but no function of past letters, such as the last loading date or the count of faster letters, is supplied by it. The constructions are a fixed lookup table in the autonomous case and a uniform calendar rule for public updates. There is no side store for an age or interval endpoint.

### One noisy read, fixed late loss

Let $T=(T_1,T_2)$ be independent fair signs, drawn before the probe, independent of the inputs. Set

$$
V(x)=\left(\frac{4-x^2}{4+x^2},\frac{4x}{4+x^2}\right),\qquad
q=(3/5,4/5),\quad\gamma=1/4,\quad\lambda=\gamma^2/2=1/32.
$$

At stopping choose one real unit vector $a$ from the current name, and receive exactly one sign $Z$ with

$$
\Pr(Z=z\mid x,T,a)=\tfrac12[1+z\gamma\langle a,V(x)\rangle\langle q,T\rangle].
$$

The absolute bias is at most $7/20$. The sign is marginally fair at every state. Write a post-read name from $(m,Z)$ and erase the old state, command and sign. Only then is the independent uniform question $J\in\{1,2\}$ disclosed. The final report incurs $(r-T_J)^2$. We compare the conditional expectation at each word with the optimum holding the entire word, **under the same probe and timing rights**. The requirement is a uniform upper bound on this excess, not an average over the input law.

For arbitrary answers let $u_+,u_-$ denote their two-dimensional vectors divided by $\gamma$, and put

$$
c=\tfrac12\langle q,u_+-u_-\rangle,\qquad
b=\tfrac12(\|u_+\|^2+\|u_-\|^2).
$$

Marginalizing the two signs and questions, using $\mathbb E[ZT_j]=\gamma\langle a,V(x)\rangle q_j$, gives

$$
32(R-31/32)=1+b-2c\langle a,V(x)\rangle
\ \ge\ \|V(x)-ca\|^2
$$

since $b\ge c^2$. Choosing $a=V(x)$ and $u_z=zq$ gives equality and benchmark $31/32$. One post-read name forces $u_+=u_-$, so its least risk is 1. Two names can simply store the sign, with the **same** report table $z\gamma q_j$ at all words. For a representative $\widehat x$ this gives normalized excess exactly $\|V(x)-V(\widehat x)\|^2$.

Now

$$
\|V(x)-V(y)\|^2=\frac{16(x-y)^2}{(4+x^2)(4+y^2)},\qquad
\tfrac45 |x-y|\le\|V(x)-V(y)\|\le |x-y|.
$$

Thus a common name and stopping plan in a valid machine imply $|x-y|\le (5/2)\delta\le3\delta$, by comparison with the same vector $ca$. Conversely $|x-\widehat x|\le\delta$ suffices. **No assumption that a lower-bound controller estimates $x$ is needed.**

## Dynamics and exact suffix geometry

Write $z=x^p$. Then $B_i$ updates $z$ to $z/2+(1+i)/4$, and $A_a$ updates $z$ to $z/(1+a z)$. From the starting point, $k$ loading letters reach all $2^k$ right endpoints of the equal subdivision of $[1/2,1]$ in the $z$ coordinate. Following by $j$ unit-speed letters maps this interval to $[1/(j+2),1/(j+1)]$. These cover $(0,1]$, with zero in the closure. The physical coordinate $x$ therefore has reachable closure $[0,1]$. The coordinate $y=1/z=x^{-p}$ is a convenient *analysis* variable on finite words; it does not enlarge the compact plant or supply a register.

All functions are real analytic on a neighborhood of the invariant interval. Radicands used for fractional powers are strictly positive there. The derivative of $A_a$ is $(1+a x^p)^{-1-1/p}$, equal to 1 at 0. The derivative of $B_i$ is $(x/B_i(x))^{p-1}/2\le 2/3$ since $B_i(x)^p\ge 3x^p/4$. Every map strictly decreases the distance of any two distinct points. But no common finite block has derivative norm bounded below 1 in the sense of a uniform strict contraction: the all-$A_1$ block has derivative 1 at 0 at every length.

In fact initial conditions are uniformly forgotten. For $x\ge y$, write $g=(1+a x^p)^{-1/p}$. Since the multiplier is nonincreasing,

$$
0\le A_a(x)-A_a(y)\le g(x-y)
 \le \frac{x-y}{(1+(x-y)^p)^{1/p}}.
$$

The last modulus also bounds the $B_i$ differences, because $2/3\le2^{-1/p}$. It is increasing; its $n$-fold iterate at 1 is $(1+n)^{-1/p}$. This diameter bound is attained on $[0,1]$ by $n$ repeated $A_1$ letters. Thus the obstruction survives uniform forgetting, not merely a neutral rotation.

In the one-read spectral notation the weighted matrix and its leading component coincide, $G(x)=\sqrt{\lambda}V(x)q^\top$. The spectral rank is one throughout and the two signed optimal answer vectors are constant. Let $D_0=\|G(x)-G(y)\|_F$ and $D=\sup_s D_0(F_s x,F_s y)$. Each $B_i$ is nonexpanding for the chord by its $2/3$ Lipschitz bound and the factor $4/5$ above. For $A_a$ and $x\ge y$ the numerator of the chord shrinks by at least the factor $g$ in the sense $|A_a(x)-A_a(y)|\le g|x-y|$, while the squared denominator is at least

$$
(4+g^2x^2)(4+g^2y^2)\ \ge\ g^2(4+x^2)(4+y^2)
$$

since the difference is $(1-g^2)(16-g^2x^2y^2)\ge0$. Therefore $D=D_0$ exactly. A finite test is not just sufficient to identify the geometry: **the empty suffix alone is exact**. What fails is a uniform factor of relative contraction; take one point at zero and the other tending to zero under any fixed all-$A_1$ word.

An ordinary $\delta$-net suffices if compression is needed once: a chosen representative can subsequently be pushed through the actual suffix exactly with unrestricted memory. Euclidean nonexpansion prevents any increase. The same-name bound and the loading grids supply the reverse estimate, even at one common date. Requantizing after **each** update is a different requirement.
