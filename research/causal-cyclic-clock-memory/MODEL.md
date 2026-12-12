# Cyclic time in a marginal analytic family

## Experiment and result

**For all integers $p\ge2$, $P\ge1$, all real $0\le\eta\le1$ and $0<\delta<1$**, let $\varepsilon=\delta^2/32$. A scalar physical state starts at $x=1$ and stays in $[0,1]$. The four external letters act by

$$
A_a(x)=x(1+a x^p)^{-1/p},\qquad a=1,\ 1+\eta;
\qquad
B_i(x)=\left(\frac{x^p}{2}+\frac{1+i}{4}\right)^{1/p},\qquad i=0,1 .
$$

All finite words are legal, including the empty word. An independent uniform input law is one example with full support. The input letter, not the state, is shown. Two different symbols are offered even if $\eta=0$ makes the corresponding maps equal. The speed gap $\eta$ is known to the controller; it is not measurement noise. Stopping is allowed after **every** finite word. No horizon or last-write flag is given.

At date $n$ the device sees phase $t=n\bmod P$. It cannot write the phase, which starts at 0 and advances by 1 modulo $P$ per input. It does not reset on a $B$ letter. At phase $t$ the old name $m$ and next input $i$ determine the next name by one fixed table $f(t,m,i)$. The stopping plan is a single fixed function of $(t,m)$. The phase at the stop is constant during the one-read task. In particular:

* Two histories of different lengths but the **same phase and name** get the same plan and the same update on every common letter. There is no free epoch, load date, clock offset, past action, retained input, random tape or additional mutable workspace.
* Charge the number of pre-read names in the alphabet $M$, not the number $P|M|$ of table rows. Reusing names across phases is legal. Arbitrary static real constants, table sizes and transient arithmetic are not charged. Everything needed between writes besides the phase must fit in the name.
* Absolute dates, considered only as a comparator, allow a separate table at every $n$, shared across all histories of that length. Autonomous means no external phase ($P=1$).

The read task below requires excess expected loss at most $\varepsilon$ at **each** word. Let $M_P$ be the minimum pre-read alphabet size with two post-read names. Write

$$
F=\delta^{-1}+\eta^{p-1}\delta^{-p}+\frac{\delta^{-p}}P,\qquad
L_p=64p+(48p)^p(128p+32/3)+4^p,\qquad
U_p=6+1024p^2+2(16p)^p .
$$

Then

$$
\boxed{\qquad F/L_p\ \le\ M_P\ \le\ U_pF .\qquad}
$$

The [lower bound](LOWER.md) even grants arbitrary post-read memory. The [upper bound](UPPER.md) uses the same two terminal answer vectors for all names and phases. One post-read name is impossible. Constants are uniform in period, accuracy and real speed gap, **not** in $p$. These are matched orders, not exact integer minima. Both inequalities are checked for the entire family in Lean, as described in [COVERAGE.md](COVERAGE.md).

## The one noisy sign and the late question

Before the probe, nature has two independent fair signs $T=(T_1,T_2)$, independent of the inputs. Set

$$
q=(3/5,4/5),\quad \gamma=1/4,\qquad
V(x)=\frac{(4-x^2,\ 4x)}{4+x^2}.
$$

Select a real unit vector $a$ and receive one sign $Z$ with

$$
\Pr(Z=z\mid T,x,a)=\frac{1+z\gamma\langle a,V(x)\rangle\langle q,T\rangle}{2}.
$$

The absolute bias is at most $7/20$. Write the post-read name from the old name, phase and sign; discard the old name, sign and action. Only then is an independent uniform $J\in\{1,2\}$ disclosed. The final report $r_J$ incurs $(r_J-T_J)^2$. The benchmark knows the word but has exactly the same sensor and timing rights. No truthful state or hidden task bit is free.

For each sign combine the post-read writer and the final answers into a vector $\gamma u_z$ of the two possible reports. The lower bound grants arbitrary $u_+,u_-$, even if they could not all be realized by one small post-read table. Let $b=(\|u_+\|^2+\|u_-\|^2)/2$ and $c=\langle q,u_+-u_-\rangle/2$. Direct averaging gives

$$
32(R-31/32)=1+b-2c\langle a,V(x)\rangle\ \ge\ \|V(x)-ca\|^2.
$$

Here $b\ge c^2$. The benchmark $31/32$ is attained by $a=V(x)$ and $u_z=zq$. One post-read name makes $u_+=u_-$, with minimum loss 1. To use a center $\hat x\in[0,1]$, probe along $V(\hat x)$, retain the sign alone and answer $z\gamma q_J$. The normalized excess is exactly

$$
\|V(x)-V(\hat x)\|^2
=\frac{16(x-\hat x)^2}{(4+x^2)(4+\hat x^2)}.
$$

A center within $\delta$ therefore suffices. Conversely, the chord is at least $4|x-x'|/5$, so a common valid plan implies $|x-x'|\le 5\delta/2\le3\delta$ by comparison with its common $ca$. The lower bound does **not** require the machine to estimate $x$.

## Geometric baseline

These are exactly the physical dynamics and task of [the marginal-memory model](https://github.com/20171806011/EM-FloatFormer/blob/2c85e822d3a56c36265c9af18972fe38d59b597d/research/causal-marginal-memory/MODEL.md). For clarity, $z=x^p$ is bisected and translated by the two loading maps. From 1 the $j$-letter loading words produce the right endpoints of an equal $2^j$-part division of $[1/2,1]$ in $z$. Appending $k$ unit neutral letters maps this interval onto $[1/(k+2),1/(k+1)]$. The reachable closure in $x$ is all of $[0,1]$. These maps are analytic on a neighborhood of the interval. Each is nonexpanding; $A_a'(0)=1$ while $B_i'\le2/3$. Distinct initial states approach each other under every input sequence, with worst diameter $(1+n)^{-1/p}$ after $n$ letters: for $x\ge y$ and $g=(1+a x^p)^{-1/p}$,

$$
A_a(x)-A_a(y)\le g(x-y)\le (x-y)(1+(x-y)^p)^{-1/p}.
$$

The last modulus also bounds each loading difference and is attained at 0 and 1 under repeated $A_1$.

In the rank-one spectral notation $G(x)=V(x)q^\top/\sqrt{32}$, the distance $\sup_s\|G(F_s x)-G(F_s y)\|_F$ over all common suffixes equals the empty-suffix chord scaled by $1/\sqrt{32}$. The $B$ letters cannot increase it by $2/3<4/5$; for $A$ the squared chord numerator shrinks at least as much as the denominator, since
$(4+g^2 x^2)(4+g^2 y^2)-g^2(4+x^2)(4+y^2)=(1-g^2)(16-g^2x^2y^2)\ge0$.
Consequently the covering count at scale proportional to $\delta$ is $\Theta(\delta^{-1})$. An isolated compression followed by exact propagation with unrestricted storage costs this order too. The gap concerns **online** finite updates, not a missed suffix in the metric.

## Exact thresholds up to bounded bits

Fix $p$ and allow $P,\eta$ to vary with $\delta\downarrow0$. With absolute dates the order is $M_\infty\asymp_p \delta^{-1}+\eta^{p-1}\delta^{-p}$. This follows from the [same-date lower bound](LOWER.md) and the present upper bound with $P=\lceil\delta^{1-p}\rceil$, computed from the absolute date. Also $M_1\asymp_p\delta^{-p}$. Thus

$$
M_P\asymp_p M_\infty+M_1/P.
$$

The lower inequality follows from two general simulations, whereas the reverse uses this family's specific construction. Written in bits,

$$
\lceil\log_2 M_P\rceil
=\log_2(1/\delta)+\log_2\!\left(
1+(\eta/\delta)^{p-1}+\frac{1}{P\delta^{p-1}}\right)+O_p(1).
$$

* The period pays for the absolute-date rate, up to bounded extra bits, **iff** $P(\delta^{p-1}+\eta^{p-1})=\Omega(1)$.
* The online machine reaches the geometric covering rate, up to bounded extra bits, **iff both** $\eta=O(\delta)$ and $P=\Omega(\delta^{1-p})$. At $\eta=0$ this is a strict threshold on the period even though tracking the all-unit path alone would take order $\delta^{-p}$ autonomous names.
* In particular, with $\eta=0$ and $P\asymp\delta^{-a}$ for $a\ge0$, the coefficient of $\log_2(1/\varepsilon)$ is $\max\{1,p-a\}/2$. The reduction does not require the period to divide a horizon or to be dyadic.
* Charging a dedicated clock as well gives $P M_P\asymp_p M_1+P M_\infty$ for the product capacity. Thus the private saving does not produce an improvement in the order of total product capacity. This statement charges an independent clock register; it does not compare energy, program length, or an optimally compressed joint graph.
