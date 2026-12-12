# A private stochastic writer with no clock

## Two contracts

**For every integer $p\ge2$ and every real $0<\delta<1$, with speed gap $\eta=0$ throughout,** set $\varepsilon=\delta^2/32$. Use the following compact analytic family, the zero-gap specialization of [the cyclic experiment](https://github.com/20171806011/EM-FloatFormer/blob/2d33f285c9cb381783b36f4a3e80346ea1d7d511/research/causal-cyclic-clock-memory/MODEL.md). From $x=1$, the four external input letters act by

$$
A(x)=x(1+x^p)^{-1/p}\quad\text{(two distinct symbols)},\qquad
B_i(x)=(x^p/2+(1+i)/4)^{1/p},\quad i=0,1 .
$$

Every symbol is legal at every prefix; an independent uniform input law is one example with full support. The letter but not the physical state is observed. A stop may be requested at any finite word, including the empty word. Neutral words satisfy $x_n=(1+n)^{-1/p}$ after $n$ repeated copies of the **first** $A$ symbol. The letter $B_i$ loads the actual previous state through the indicated map; it is not a reset to a known point.

A finite writer has $m$ persistent pre-read names, an arbitrary initial distribution and one fixed stochastic kernel $K_i$ per input letter. No clock, last input, birth date, seed, transition count, mutable workspace or replay of old outputs is free. It draws the new name conditionally on just the old name and letter, with fresh independent randomness on each write. Equivalently, each write can use a fresh iid uniform real with only the resulting name carried forward. Real-valued transition probabilities, static tables and transient computation are allowed. We count persistent names, not random bits, sampling complexity or hardware energy. A **single fair bit per write** is not being assumed sufficient to implement those probabilities.

For a word $w$ and a realization $\omega$ of the private write coins, including initialization, let $R(w,\omega)$ be the conditional expected physical loss of the deterministic stopping plan at that name. The *physical* experiment is averaged inside this definition, separately from all write coins. Compare the following requirements:

1. **Fixed word in expectation.** For every finite $w$, $\mathbb E_\omega R(w,\omega)\le31/32+\varepsilon$. No averaging over words is used. The same controller must work on all of them. A stopping word chosen by watching the private coins or internal state is not covered by this quantifier.
2. **Simultaneous tape.** With some strictly positive probability over one private tape, $R(w,\omega)\le31/32+\varepsilon$ for **all** finite $w$. For definiteness one can reuse uniform draw number $n$ on all counterfactual input prefixes of length $n$. Our lower bound uses just the marginal law on a single deterministic input ray, so it works for any coupling across counterfactual histories preserving the fresh-write law on that ray. This is not an initial public coin which remains readable by the machine. Nor is it success only in expectation at a separate date for each word.

The second requirement quantifies a positive-probability set of tapes, not one exceptional tape of measure zero. A positive-probability event alone does not imply a fixed-word expectation bound on its complement. The simultaneous rate is unchanged if both tests are required, since a deterministic machine achieves it. No fresh random readout is present in either contract. The stop plan is tested hypothetically at each prefix, not executed repeatedly while updating.

## Sharp orders

Write

$$
a=\delta^{2/(p+2)},\qquad N_*=a^{-p}=\delta^{-2p/(p+2)} .
$$

Let $m_{\rm mean}$ and $m_{\rm tape}$ denote the respective minimum pre-read alphabet sizes. Define $U_p=6+1024p^2+2(16p)^p$. The following bounds hold with the **same two-label post-read interface**. Both lower bounds even allow arbitrary sign-indexed answer tables at each pre-read name.

$$
\frac{N_*}{64(600p^2+4)}
\le m_{\rm mean}\le (69+512p)N_*,
\qquad
\frac{\delta^{-p}}{2\cdot4^p}
\le m_{\rm tape}\le 2U_p\delta^{-p}.
$$

The constants are uniform over $\delta$ for fixed $p$, not optimized. [The first lower bound](LOWER.md) already holds with just the unary neutral symbol and no loads. [The constructive upper bound](UPPER.md) handles arbitrary words over all four symbols by a common local quadratic invariant. [The tape lower bound](TAPES.md) uses repeated loads and should not be transferred to the unary-only problem.

In bits the leading coefficients against $\log_2(1/\varepsilon)$ are $p/(p+2)$ and $p/2$, respectively, with additive $O_p(1)$ terms. At $p=2$, private random writing reaches the order of the geometric covering number $\delta^{-1}$; for $p>2$ a polynomial name gap above that covering number remains. The comparison is with online persistent memory, not the size of a terminal readout. [A finite example](TAPES.md#an-exact-two-versus-three-example) at $p=2,\delta=3/10$ has exact minima 2 versus 3 names.

## Same noisy observation and loss

The question must not be revealed before the single observation. Independent fair truth signs $T=(T_1,T_2)$ are independent of the input and private tape. At the chosen stop, select a real unit command $b$ from the current name and read one sign $Z$ with

$$
\Pr(Z=z\mid x,T,b)=\tfrac12(1+z\gamma\langle b,V(x)\rangle\langle q_0,T\rangle),
\quad
\gamma=\tfrac14,\quad q_0=(3/5,4/5),\quad
V(x)=\frac{(4-x^2,4x)}{4+x^2}.
$$

The bias is at most $7/20$ in absolute value. Write a post-read name from the old name and sign. Discard the old name, command and sign. Then disclose a uniform independent question $J\in\{1,2\}$. A report $r_J$ incurs $(r_J-T_J)^2$. The full-word benchmark has the same command, read and question timing.

At a fixed pre-read name compose the post-read writer and final table into vectors $\gamma u_z$ of possible reports. Let $c=\langle q_0,u_+-u_-\rangle/2$ and $h=(\|u_+\|^2+\|u_-\|^2)/2$. Direct averaging gives the normalized excess

$$
E(x)=32(R-31/32)=1+h-2c\langle b,V(x)\rangle
\ \ge\ \|V(x)-cb\|^2 .
$$

Here $h\ge c^2$. The benchmark is attained at $b=V(x)$, $u_z=zq_0$. One post-read name forces $u_+=u_-$ and minimum loss 1. The constructions use just the sign as post-read name, answering $z\gamma q_{0,J}$ with no dependence on old names. With command $V(u)$ the normalized excess equals

$$
\|V(x)-V(u)\|^2
=\frac{16(x-u)^2}{(4+x^2)(4+u^2)}\le(x-u)^2.
$$

In the other direction any common plan with normalized excess at most $\delta^2$ at both states requires chord at most $2\delta$ and spatial difference at most $5\delta/2\le3\delta$. The expected-risk lower bound will not assume the controller estimates $x$ at every random outcome.

For orientation, the reachable closure is $[0,1]$: load words generate the dyadic right endpoints of $[1/2,1]$ in the coordinate $x^p$; after $k$ neutral inputs their closure spans $[1/(2+k),1/(1+k)]$ in that coordinate. The maps are nonexpanding and the current chord lies between $4|x-u|/5$ and $|x-u|$. Thus the present and all-common-suffix chord metrics each have covering counts of order $\delta^{-1}$. No horizon, unknown calibration parameter, compound noise ambiguity or adaptive second read is involved.
