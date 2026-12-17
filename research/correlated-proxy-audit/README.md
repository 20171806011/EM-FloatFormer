# A correlated proxy changes the worst passing reader

**Q11/Q12 · synthetic monotone audit.** At the critical width, a proxy that
flips each physical bit with probability $q$ leaves the exact limiting worst error

$$
\boxed{\ \frac{\arccos(1-2q)}{2\pi}\ }\quad
\text{when }w=nq/2+o(\sqrt n).
$$

For $q=1/4$ this is **one in six**. Across the whole critical window the
answer is a bounded one-variable optimization. Below the center, a shifted
proxy threshold can be strictly worse than either majority or any decision
constant on the unresolved center. The finite theorem reduces the search
over **all** monotone readers to $n+2$ candidates, without requiring the
reader to treat positions symmetrically.

This closes the correlated-window question left in the
[preceding independent-stress analysis](https://github.com/20171806011/EM-FloatFormer/blob/6c9b8a47bd51f1c873fbf8be02a9786404f6bb9d/research/evidence-proxy-audit/README.md).
It is a calculation on a declared binary interface, not evidence that a
particular neural reader uses a proxy or that a waveform fixture permits the
required interventions.

## 1. Finite result

Let $n=2t-1$. The physical vector $X$ is uniform, and $Y$ copies $X$ with
independent flips of probability $0<q\le1/2$. Write $p=1-q$. Let $a,b,c,d$
count the aligned pairs $11,10,01,00$, respectively. Put $x=a+b$, $j=a+c$,
and $k=t-1-w$. The answer is $1\{x\ge t\}$. A fixed Boolean reader must be
nondecreasing in all $2n$ bits and agree on **every** input with $b+c\le w$.
The loss is disagreement under the paired law, not conditional on being
outside the audit. It concerns input-output behavior, not internal wiring.

For $w\ge t$ the risk is zero by the exact-width result. Otherwise use this table:

| condition | output of candidate $G_r$ |
|---|---|
| $a>k,\ d>k$ | physical majority |
| $a>k,\ d\le k$ | 1 |
| $a\le k,\ d>k$ | 0 |
| $R=\{a\le k,\ d\le k\}$ | $1\{j\ge r\}$ |

Here $r=0,\ldots,n+1$. Only the last row changes with the threshold. In
particular, **do not** change the threshold in a clipped formula without
checking the two one-sided rows. A simple lower or upper envelope need not
take all available errors there.

**Theorem.** Put $P_j^+=\Pr(R,|Y|=j,x\ge t)$ and
$P_j^-=\Pr(R,|Y|=j,x<t)$. Let $B$ be the error probability contributed by
the two one-sided rows. Then the exact maximum risk over passing readers is

$$
B+\max_{0\le r\le n+1}
\left(\sum_{j<r}P_j^+ + \sum_{j\ge r}P_j^-\right).
$$

To compute it, loop over $j,a,d$ with $0\le a\le j$ and $0\le d\le n-j$.
The mass is
$2^{-n}\binom nj\binom ja\binom{n-j}d p^{a+d}q^{n-a-d}$,
and $x=n-j+a-d$. One threshold step adds $P_r^+-P_r^-$.
This takes $O(n^3)$ count cells, then a linear scan; this is not a claim
about bit complexity.

**Proof, step 1: feasibility and the two wings.** A positive is forced
whenever $a>k$ and $x\ge t$: a positive subpacket can retain the common
ones and take at most $w$ unshared ones. Complementation forces a zero
when $d>k$ and $x<t$. Thus outside $R$ the table is pointwise worst. Each
candidate is monotone: its predicate is
$(a>k\land(d\le k\lor x\ge t))\lor(d\le k\land j\ge r)$.
On an audited packet a positive implies $a\ge t-w$ and a negative implies
$d\ge t-w$, proving agreement.

**Step 2: conditional means must cross in order.** For any passing reader,
write $f_j$ and $g_j$ for its conditional probability of output 1 inside
$R$ at proxy count $j$, on negative and positive physical labels respectively.
Set a missing negative mean to 0 and a missing positive mean to 1. We claim

$$
f_j\le g_\ell\quad\text{whenever }j\le\ell.
$$

Here are the order and probability arguments behind this claim.

1. **Packet order.** For two types, a coupling of uniform packets of those
   types ordered bit by bit exists when $a\le a'$, $d\ge d'$, $x\le x'$
   and $j\le j'$. To construct it, keep every 11. Keep as many 10 and 01
   as possible in their categories, promoting their respective surpluses
   to 11. The required $(b-b')_++(c-c')_+$ promotions fit in $a'-a$:
   the $x,j$ comparisons suffice for a single surplus and $d\ge d'$ for
   two. Fill the remaining places from 00. A shared uniform permutation
   gives the two uniform marginals. The mean output therefore respects
   this order even for a nonsymmetric reader.
2. **Likelihood-ratio comparison.** For probability rows $u,v$ on ordered
   indices write $u\preceq v$ if $u_j v_i\le u_i v_j$ for $i\le j$.
   If scores $F_i\le G_j$ whenever $i\le j$ with $u_i v_j>0$, then
   $\sum u_i F_i\le\sum v_j G_j$. To see it, pair the $(i,j)$ and
   $(j,i)$ terms of $\sum u_i v_j(G_j-F_i)$. For $i\le j$, the larger
   weight multiplies a nonnegative difference. If the smaller weight is
   positive, both diagonals are supported and the two differences add to
   $(G_i-F_i)+(G_j-F_j)\ge0$. Diagonal terms themselves are nonnegative.
3. **Apply it twice.** Inside $R$ at fixed $j$, $a,d$ are independent
   binomials with trial counts $j,n-j$ and success probability $p$, each
   restricted to at most $k$. As $j$ rises, the laws of both $a$ and
   $e=k-d$ rise in the order above. For the binomial this follows from
   $\binom mi\binom n h\ge\binom mh\binom ni$ for $m\le n,\ i\le h$,
   by multiplying by $\binom hi$ and using the nested-subset identity.
   Common column factors, positive row normalization and common truncation
   preserve the inequality. Reversing both the row and column orders
   handles $e$.

   Compare the negative population at $j$ with the positive one at
   $\ell\ge j$. Since $x=n-j+a-k+e$, conditioning the first population
   on a negative label tilts its $e$ law by a nonincreasing factor;
   conditioning the second on a positive tilts by a nondecreasing one.
   These tilts preserve the likelihood-ratio comparison by direct
   multiplication. At any supported $e\le e'$ the conditional $a$ laws
   obey the same comparison, now by lower- and upper-tail restrictions.
   For $a\le a'$ the packet argument applies: $d\ge d'$, $j\le\ell$
   and the physical count rises strictly across the two labels.
   Compare the means first over $a$, then over $e$. This proves the claim.

**Step 3: one threshold suffices.** Let $h_j=\max_{i\le j} f_i$. It is
nondecreasing and $f_j\le h_j\le g_j$. Replacing both means at $j$ by $h_j$
can only increase
$P_j^- f_j+P_j^+(1-g_j)$. The replacement is a mixture of deterministic
thresholds: use mass $h_r-h_{r-1}$ for $0\le r\le n$, with $h_{-1}=0$,
and mass $1-h_n$ for $r=n+1$. Some single threshold is at least as bad
as this mixture. Step 1 attains its score. This proves the theorem.

## 2. Full critical-window law

Fix $q$ and let $w=nq/2+s\sqrt n+o(\sqrt n)$ along odd $n$. Define
$C=-2s$, $\sigma=\sqrt{pq}$ and take independent centered normal variables
$L,M,T$ with variances $p,q,pq$, respectively. Set $H=L+M,\ J=L-M$,
$R_*=\{T+|L|\le C\}$. Define

$$
\begin{aligned}
B_* &= 2\Pr(H>0,\ T+L\le C<T-L),\\
K(z)&=\Pr(R_*,H>0,J<z)+\Pr(R_*,H<0,J\ge z).
\end{aligned}
$$

**The limiting worst risk is**

$$
\boxed{B_*+\max_{0\le z\le\max(0,C/q)}K(z).}
$$

The search is over one scalar, not functions. For evaluation, condition on
$L=l$. With $\Phi$ the standard normal CDF, $K(z)$ is the expectation over
$l$ of

$$
\Phi((C-|l|)/\sigma)\left[
\Phi\!\left(\frac{-\max(-l,l-z)}{\sqrt q}\right)+
\Phi\!\left(\frac{\min(-l,l-z)}{\sqrt q}\right)\right].
$$

For $B_*$ use
$2\,1\{l<0\}\Phi(l/\sqrt q)
[\Phi((C-l)/\sigma)-\Phi((C+l)/\sigma)]$.

**Limit argument.** The centered counts
$(a-d,b-c,a+d-np)/\sqrt n$ converge jointly to $(L,M,T)$ by the
multivariate central limit theorem: the single-pair covariance matrix
is diagonal with the displayed variances. Thus the scaled physical and
proxy margins are $H,J$ in the limit. The two central inequalities become
$T\pm L\le C$ because $(2k-np)/\sqrt n\to C$. Complementation makes the
wing errors equal. For any thresholds with $(2r-n)/\sqrt n\to z$ the
finite expression converges to $B_*+K(z)$; all finite boundary planes have
probability zero. The same holds at either infinity by tightness. Every
fixed finite $z$ is approximable by integer thresholds, and any sequence
of maximizing scaled thresholds has a subsequence converging in the extended
line. Applying this to a subsequence realizing the limsup justifies taking
the maximum after the limit. It remains to bound the search.

**Tail comparison.** Symmetry gives $K(z)=K(-z)$. Given $J=z>0$, $L$ has
law $N(pz,\sigma^2)$ and $H=2L-z$. Hence $K'(z)$ is the positive density of
$J$ times the difference of the upper and lower masses about $z/2$ of

$$
l\longmapsto \exp(-(l-pz)^2/(2\sigma^2))\,\Phi((C-|l|)/\sigma)
$$

with the normalizing factor of the conditional Gaussian included. Pair
$l=z/2+v$ and $z/2-v$ for $v>0$. Put $u=z/2+v$, $b=|z/2-v|$. Then
$u^2-b^2=2zv$ and $0<u-b\le2v$. For
$h(x)=\log\Phi((C-x)/\sigma)$ we have
$\sigma^2 h'(x)< C-x$. This follows from
$\phi(t)>-t\Phi(t)$, obtained by integrating $-u\phi(u)$ up to $t$ for
the standard normal density $\phi$. Consequently the log upper/lower
density ratio times $\sigma^2$ is

$$
(1-2q)zv+\sigma^2(h(u)-h(b))
< -2qzv+C(u-b)\le 0
\quad\text{if } C\le qz.
$$

So $K'(z)<0$ for every $z>0$ with $z\ge C/q$. This proves the bounded
search and in particular gives a unique optimal scaled threshold zero
for $s\ge0$. Uniqueness here is within the limiting threshold objective,
not a claim that the reader itself is unique.

**At the center.** For zero shift, the table follows proxy majority on
unforced disagreements. Equivalently its limiting error is
$2\Pr(H>0,J<0,T+L\le C)$. At $C=0$, reflecting $(L,T)$ to $(-L,-T)$
preserves this quadrant and exchanges the sides of the last inequality.
Thus the result is $\Pr(H>0,J<0)=\arccos(1-2q)/(2\pi)$: the standardized
pair $H,J$ has correlation $1-2q$, and its two projection directions on a
rotationally symmetric normal plane enclose angle $\arccos(1-2q)$.

**A regime where neither obvious rule is optimal.** Take $q=1/4,s=-1$.
Then $C=2$. Without the restriction $R_*$, constant minus majority risk is
$1/2-\arccos(1/2)/\pi=1/6$. The difference only involves $J\ge0$.
Putting $R_*$ back loses at most
$\Pr(R_*^c,J\ge0)=\Pr(R_*^c)/2
\le\Phi(-2/\sqrt{15/16})<1/6$,
by the union bound on $T\pm L$ and $\Phi(-2)<\phi(2)/2$.
So $K(+\infty)>K(0)$. But $K$ decreases strictly from $z=8$ onward,
and the derivative is already negative at 8. The best nonnegative shift
is therefore strictly between **0 and 8** and beats both center constants
and the zero shift. No global uniqueness beyond the stated regime is needed.

## 3. Independent exact controls

| $n,w,q$ | best center thresholds | worst risk | proxy majority | constant center |
|---|---|---:|---:|---:|
| 25, 1, 1/4 | 10, 16 | 0.32210400 | 0.31999437 | 0.32016103 |
| 25, 4, 1/4 | 13 | 0.09836929 | 0.09836929 | 0.08336371 |
| 63, 1, 1/10 | 19, 45 | 0.214782524894 | 0.194050293528 | 0.214782524684 |

In the last row the gain over a constant center is about
$2.094\times10^{-10}$, strictly positive under integer arithmetic. Neither
constant center should be confused with the earlier bare lower envelope.
See [EXACT.json](EXACT.json) for all fractions.

The [replay](replay.py) separately solves a minimum cut: source-side output
is one, correctness incurs the packet mass, and monotone bit increments
and required audit labels carry capacity greater than total mass. It checks
the returned assignment against the constraints and flow value. It used
36 full packet graphs and 117 orbit graphs (up to 45,760 vertices). The
latter allow **all** monotone functions of the counts, not just the table.
This compression is exact independently of the theorem: average an optimal
reader over simultaneous permutations, then threshold that fractional
reader at a common uniform level. Expected error is unchanged, all labels
are preserved almost surely and some deterministic level attains the
optimum. These are synthetic controls, not fresh signal captures.

## Verification

Python 3.12.16, standard library. Lean 4.36.0 (611c117), mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use the matching toolchain on
`PATH` and prebuilt mathlib and dependencies on `LEAN_PATH`:

```sh
sha256sum -c SHA256SUMS
python3 replay.py > actual.json && cmp actual.json EXACT.json
lean --trust=0 -DwarningAsError=true -o Correlated.olean Correlated.lean > actual-axioms.txt
cmp actual-axioms.txt LEAN.txt
LEAN_PATH=".:$LEAN_PATH" leanchecker Correlated
```

[Correlated.lean](Correlated.lean) has 16 checked declarations; see
[LEAN.txt](LEAN.txt). These cover count transport, table monotonicity and
feasibility, outside optimality given the envelopes, binomial cross-products,
tilt preservation, two-level ordered comparison and deterministic threshold
rounding over an ordered field. The log-tail lemma checks the algebra **given**
the integrated density bound. Translating actual packet laws to those
hypotheses, the permutation averaging, the limit including the derivative
and Gaussian tail argument, and correctness of the software are not
end-to-end Lean proofs.
