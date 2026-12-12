# Lower bounds at arbitrary stopping times

Fix an integer $p\ge2$, real $0\le\eta\le1$, and $0<\delta<1$. The [model](MODEL.md) shows that two words with a common plan must satisfy $|x-x'|\le3\delta$. This follows from the actual noisy probe and the two possible answer vectors, even granting arbitrary post-read memory. A public controller needs a common plan **only at the same date**. We respect that throughout the public proof.

## 1. A stationary label cannot recur too early

Use the all-$A_1$ input. At date $i$ the state is $x_i=(1+i)^{-1/p}$. If the same name occurs at $i$ and $i+d$ with $d>0$, stationarity forces its recurrence at every $i+kd$. The same stopping plan must serve the whole progression. As $k$ grows the physical state tends to zero; hence $x_i\le3\delta$. In the formal argument it suffices to take one large finite $k$ with $x_{i+kd}<\delta$, ruling out $x_i>4\delta$.

If $M(4\delta)^p<1$, among the first $M+1$ names there is a repeat whose earlier index $i$ satisfies $1+i\le M$. This forces $x_i>4\delta$, impossible. Thus

$$
M_{\rm aut}\ \ge\ 4^{-p}\delta^{-p}.
$$

The ability to stop at every word and the absence of a clock are both used. At the public interface a single unary path requires no internal count; the next proof instead varies the actual letters while keeping dates aligned.

## 2. An offset pack at one common date

Use inverse age $y=x^{-p}$ on finite words. An $A$ letter adds 1 or $1+\eta$. After $j$ loading letters $B_0,B_1$ the reachable values of $1/y$ give a $2^{-j}$-net of $[1/2,1]$. Taking reciprocals on this interval enlarges errors by at most four. Therefore, for any positive integer $n$ and precision $r>0$, there is one date $T$ at which every target in $[1,n+1]$ can be approximated to within $r/4$ by an inverse age still in that interval.

Indeed take $T=n+L$, with $4\cdot 2^{-L}\le r/4$. For a target in $[k+1,k+2]$, $0\le k<n$, use $T-k$ loading letters to approximate its fractional offset in $[1,2]$, then $k$ unit-speed letters. All these words have exactly length $T$. In particular, taking targets $1+2ri$ for $i=0,\ldots,\lfloor n/(2r)\rfloor$ gives actual offsets $u_i$ separated by at least $r$. There are strictly more than $n/(2r)$ of them. These are genuine finite input words, not arbitrary selectable real initial conditions.

A useful conversion at a common name is

$$
u-v\ \le\ Bp(3\delta)U
\quad\text{if}\quad u=x^{-p}\le U,\quad v=z^{-p}\le B^p,\quad B>0.
\tag{1}
$$

If $u\le v$ this is automatic. Otherwise $x<z$, $Bz\ge1$, and
$u-v=u(1-(x/z)^p)\le up(z-x)/z$. The last inequality is the finite geometric sum bound. For a baseline take $n=1$, $r=16p\delta$. In (1) use $U=B=2$. Then the maximum positive difference is $12p\delta$, strictly below $r$. All names in this single-date pack are distinct. Consequently

$$
1<32p\delta M_{\rm pub}.
\tag{2}
$$

## 3. The lower bound that survives a public clock

Now $\eta>0$. Choose any positive integer $n$ satisfying

$$
4n \le \left(\frac{\eta}{48p\delta}\right)^p.
\tag{3}
$$

Use the above pack with $r=\eta$. Continue each selected word for $n$ further letters, using only the two $A$ letters. At the common absolute date $T+j$, subtract the deterministic $j$ from the inverse age and call the result the *offset*. Offsets start in $[1,n+1]$ and change by 0 or $\eta$. In particular all final inverse ages are at most $3n+1\le4n$. If final names coincide, (1) with $U=4n$ and $B=\eta/(48p\delta)$ shows that final offsets differ by at most $n\eta/4$.

The following counting argument turns this final tolerance into a width bound without ever assigning the same meaning to a name on different dates.

For every starting offset $u_i$ follow one true continuation, maintaining the condition that its current name is also attainable at the same date with **some** offset at most $u_i$. The original path itself supplies the first witness. At the current date:

* If that name can be reached with some offset $y$ satisfying $y+\eta\le u_i$, feed the faster letter. The witness also advances into the new name, still at offset at most $u_i$.
* Otherwise mark the pair (current date, current name) and feed the slower letter. The existing witness still works.

All alternatives used as witnesses are from the common-date comparison family, or equivalently the larger reachable offset bands $1\le y\le n+1+j\eta$ at age $j$. The witness can change at each step. Determinism of the update for a **fixed date, name and letter** is enough. The adversarial description selects actual finite strings for a fixed machine; it does not reveal a hidden control channel to the algorithm.

If the true path uses the faster letter $b_i$ times, it finishes at offset $u_i+b_i\eta$, with a same-name witness of offset at most $u_i$. Thus $b_i\le n/4$ and at least $3n/4$ dates are marked. Two starts cannot mark the same pair: if $u_i+\eta\le u_k$, the witness for $i$ would permit a faster step for $k$, contrary to its mark. Summing over the $n$ dates gives

$$
nM_{\rm pub}\ \ge\ \frac{3n}{4}
 \left(1+\left\lfloor\frac{n}{2\eta}\right\rfloor\right),
\qquad 3n<8\eta M_{\rm pub}.
\tag{4}
$$

The $1/\eta$ multiplier matters. Packing only offsets arising from a single initial inverse age and a fixed number of past variable-speed writes would miss it. The extra choices are supplied by the loading suffixes of different lengths, synchronized at $T$.

## 4. No hidden constant depending on the speed gap

Let $M=M_{\rm pub}$ and $b=\eta/(48p\delta)$. Take $n=\lfloor b^p/4\rfloor$. If $n>0$ apply (4); if $n=0$ use $b^p<4$. In either case, for $\eta>0$,

$$
b^p<4+\frac{32}{3}\eta M .
$$

For $\eta>\delta$ multiply by $(48p)^p/\eta$ and use $1/\eta\le1/\delta<32pM$ from (2). For $0\le\eta\le\delta$, the term $\eta^{p-1}\delta^{-p}$ is at most $1/\delta$; there is no division by a vanishing speed. An explicit common bound is

$$
\delta^{-1}+\eta^{p-1}\delta^{-p}
\ \le\
\left[64p+(48p)^p(128p+32/3)\right]M_{\rm pub}.
$$

The constant is conservative, not tuned to finite examples. The proof covers every deterministic machine and an arbitrary time-indexed stopping rule meeting the all-word risk contract. See `public_obstruction` and `autonomous_obstruction` in [Physical.lean](Physical.lean).
