# Model and finite theorem

Fix an **integer $p\ge2$, real $0<\delta<1$, and speed gap $\eta=0$**. The raw excess-risk tolerance is $\varepsilon=\delta^2/32$. The theorem below uses an **integer horizon $H\ge\delta^{-1}$** and **failure tolerance $0<\alpha\le1/2$**. The more detailed window and scale inequalities have their own ranges.

## Stream, writer, read

Use the [same experiment as the private-write result](https://github.com/20171806011/EM-FloatFormer/blob/69cfe568c12b8a07a64a4dfca526207d8a9cb24a/research/causal-private-write-memory/MODEL.md). The physical state starts at $x=1$ and remains in $(0,1]$. All words are legal. Two distinct neutral input letters have the same action $A$; the other letters are $B_0,B_1$:

$$
A(x)=x(1+x^p)^{-1/p},\qquad B_i(x)=(x^p/2+(1+i)/4)^{1/p}.
$$

A neutral letter increases $x^{-p}$ by 1. Each load depends on the old physical state; it is **not** a reset to a known value. Loads put the inverse age in $[1,4]$, and $B_1$ in $[1,2]$. All maps are nonexpanding. On $[0,1]$ the loads have Lipschitz constant at most $2/3$ since $B_i'(x)=(x/B_i(x))^{p-1}/2$ and $B_i(x)^p\ge3x^p/4$.

The writer sees the input letter, not $x$. It has $m$ persistent names, an arbitrary initial law, and one fixed stochastic matrix per letter. Writes use fresh independent private randomness; no seed, clock, date, phase, last letter, extra register or previous report is readable. Matrices may depend on the design parameters, including $H$ and $\alpha$, but each row depends at run time only on the current name and incoming letter. A fresh iid uniform draw per write suffices for the mathematical model. Sampling complexity and real table precision are not charged. Names are charged, not the number of table entries.

At a requested stop choose a real unit command $b$ using the current name. The truth $T=(T_1,T_2)$ consists of independent fair signs independent of inputs and write coins. A single physical sign $Z$ obeys

$$
\Pr(Z=z\mid x,T,b)=\tfrac12(1+z\gamma\langle b,V(x)\rangle\langle q,T\rangle),\qquad
\gamma=\tfrac14,\quad q=(3/5,4/5),\quad
V(x)=\frac{(4-x^2,4x)}{4+x^2}.
$$

The bias is at most $7/20$ in magnitude. A post-read name is written, the pre-read name, command and sign discarded, then a uniform independent question $J=1,2$ is disclosed. The loss is $(r_J-T_J)^2$. All terminal maps are deterministic; no extra stop coins. The constructions require only two post-read names, the sign, with common report $z\gamma q_J$. Lower bounds allow arbitrary sign-indexed answer vectors at each name, hence arbitrary post-read table size.

For a fixed name $i$ the resulting conditional physical risk $R_i(x)$ averages over $T,Z,J$. Write its answer vectors as $\gamma u_z$. With $c=\langle q,u_+-u_-\rangle/2$, direct averaging and Cauchy's inequality give

$$
E_i(x):=32(R_i(x)-31/32)
=1+\tfrac12(\|u_+\|^2+\|u_-\|^2)-2c\langle b,V(x)\rangle
\ge\|V(x)-cb\|^2.
$$

The full-word loss benchmark $31/32$ is attained with command $V(x)$ and the common sign report. Using command $V(u)$ instead yields exactly

$$
E_i(x)=\|V(x)-V(u)\|^2=\frac{16(x-u)^2}{(4+x^2)(4+u^2)}
\in [16(x-u)^2/25,\,(x-u)^2]\quad (0\le x,u\le1).
$$

Thus an error in stored center at most $\delta$ suffices. A common plan passing at two states must have their spatial distance at most $5\delta/2\le3\delta$. The actual physical identity and these bounds are in [Physical.lean](Physical.lean) and [Signal.lean](Signal.lean).

## Which event is tested?

For each *predetermined* chronological word $w$ let $I_j$ be the name after its first $j$ letters on **one** private-write trajectory, with $I_0$ the initial name. Let $x_j$ be the corresponding physical state. Define

$$
F_C(w)=\Pr_{\rm writes}\{\exists\,0\le j\le |w|:\ E_{I_j}(x_j)>\delta^2\},\qquad
F_C(H)=\sup_{|w|\le H} F_C(w).
$$

The cap is on **conditional risk**, not a realized squared loss. It checks every hypothetical stop without actually taking observations during the writes. On the fixed word an auditor may inspect the write outcomes when locating a failing prefix. The stream is not chosen by watching those outcomes. The event is stronger than controlling a separate stop fixed in advance. It is not a claim that conditional risk is bounded almost surely at each state, nor a bound on the expected loss of a selected stop on the failure event.

**The supremum is outside the probability.** One controller works on every word, but no simultaneous success event across different words is required. A common-tape counterfactual event would put the existential quantifier over words *inside* the probability. No independence across prefixes is used.

## Matched law

Write $b_p=p/(p+2)$, $S=\delta^{-2b_p}$ and use the natural logarithm. For the parameter range at the top, the minimum number of pre-read names with $F_C(H)\le\alpha$ is

$$
\boxed{\displaystyle
m^*(H,\alpha)=\Theta_p\!\left(
 \min\left\{H,\ \delta^{-p},\ S\left[\ln\frac{2+H/S}{\alpha}\right]^{b_p}\right\}
 \right).}
$$

The constants depend only on $p$. This is an order law, not an exact integer optimizer. See [the finite-scale inequalities and inversion](INVERSION.md), [the lower proof](FIRST-HIT.md) and [the upper construction](ENCODER.md). The direct comparison is to deterministic memory in this same family, not to an estimator with a date or a free random seed.

For $p=2$ and fixed $\alpha$, $H$ on the scale $S=\delta^{-1}$ costs order $\delta^{-1}$; at $H=\delta^{-2}$ it costs order $\delta^{-1}\sqrt{\ln(1/\delta)}$. If $H$ instead grows as $\exp(\delta^{-\beta})$ with $\beta>0$, the order is $\delta^{-\min(2,1+\beta/2)}$. At every $p$, deterministic-scale memory returns when the log reliability/horizon term reaches order $\delta^{-p}$ and the short-horizon cap does not bind. No positive-gap or general analytic-systems conclusion is implied.
