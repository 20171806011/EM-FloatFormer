# One writer for every fixed word

The construction needs no clock or age oracle. It refines the [private mean-risk encoder](https://github.com/20171806011/EM-FloatFormer/blob/69cfe568c12b8a07a64a4dfca526207d8a9cb24a/research/causal-private-write-memory/UPPER.md) by controlling an exponential potential at **every** prefix, rather than just a quadratic error at the final word.

## 1. Scale and alphabet

Use a design tolerance $\tau$ with $0<\tau\le\delta<1$. Put

$$
a=\tau^{2/(p+2)},\qquad N=a^{-p},\qquad r=\tau/16,\qquad
n=\lceil64N\rceil,\qquad h=a/n .
$$

For the random construction assume $N\ge8$ and $\delta\le a$. Then $ha\le\tau^2/64$, $h\le r$, $1/\tau\le N$, and $a^{p+2}=\tau^2$.

**High names** are maximal aligned safe inverse-age cells $[s,s+w)$, with $w=2^{-j}$ for an integer $j\ge0$, $s$ an integer multiple of $w$, and

$$
s>0,\qquad w\le r s^{1+1/p}.
$$

Maximal means not contained in a coarser safe cell. After taking maximal cells retain only those with $s+w\ge1$ and $s\le N$. Any positive age belongs to a maximal safe cell: sufficiently fine cells work, and the widths are capped at 1. Dyadic cells are nested or disjoint. Shifting an aligned safe cell by 1 preserves alignment and safety. Its maximal ancestor contains the whole shifted cell. We use $\phi(y)=y^{-1/p}$.

The count for a general retention cutoff $D$ with $r^pD\le1$ is at most
$\lfloor D\rfloor+1+\lfloor32p/r\rfloor+1$. Indeed safety gives $w\le s$ and $s\ge1/2$. Unit widths need only the integer $s$. For a finer maximal cell its double-width parent fails, giving $r s^{1+1/p}\le8w$: the parent starts at least at $s/2$ when $w\le s/2$, while the other case follows from $r^p s\le1$. By the finite difference of powers,

$$
w\phi(s)\le p(s+w)(\phi(s)-\phi(s+w)).
$$

Consequently left $\phi$-coordinates of distinct finer cells are separated by $r/(16p)$ and are at most 2. Rank by $\lfloor16p\phi(s)/r\rfloor$. This is the [inherited finite indexing proof](Index.lean), specialized to period one.

**Low names** are grid points $0,h,\ldots,nh=a$. Using $D=N$ and tagging high versus low gives at most $(69+512p)N$ persistent names. No continuous coordinate is stored outside the names.

## 2. Deterministic high updates and reloads

A high cell has center $u=\phi(\max(1,s))$. For a physical state $x$ write

$$
d(s,w,x)=\max\{0,\phi(s+w)-x,x-\phi(s)\}.
$$

This is a proof variable; the machine cannot read it. For $x\in[0,1]$, even if the cell is just beyond the cutoff,

$$
|u-x|\le d(s,w,x)+r.
$$

To see this, put $b=\max(1,s)$, $c=s+w$. Then $b(\phi(b)-\phi(c))\le(c-b)\phi(b)$ by monotonicity of $y\phi(y)$. Safety gives $w\phi(b)\le rb$. This also handles $s<1$.

Start at the cell containing age 1. A neutral update moves a high cell by 1 and coarsens to its maximal ancestor. Monotonicity and nonexpansion of $A$, together with $A(\phi(y))=\phi(y+1)$, show that $d$ cannot increase. If the new left endpoint exceeds $N$, its center is at most $a$. Convert once to the grid point below that center within $h$.

On either load, from **any** stored center $u$, take the cell containing $B_i(u)^{-p}$, using the computed anchor, not $B_i(x)$. Its left endpoint is at most 4, and its new $d$ is at most $2|u-x|/3$. Thus a load from a center within $\delta$ of the truth always restores $d\le2\delta/3$. At this value high error is at most $2\delta/3+r<\delta$, and conversion to a low name gives error at most $2\delta/3+r+h\le19\delta/24$. Reloads from the grid include the stored center 0.

## 3. Low updates: an exponential bound without a union over elapsed time

A low center $u$ updates on either neutral letter by setting $v=A(u)$ and rounding to adjacent grid points $g,g+h$ with probabilities $1-\theta,\theta$ and mean $v=g+\theta h$. Choose $g+h\le u$ if $v<u$, and keep $u$ when $v=u$. For the random new value $U'$,

$$
|U'-v|\le h,\qquad
\operatorname{Var}(U')=(v-g)(g+h-v)\le h(u-v).
$$

Let

$$
\lambda=\delta/\tau^2,\qquad c=4h\lambda^2,\qquad
Q(u,x)=e^{cu-\lambda\delta}\big(e^{\lambda(u-x)}+e^{-\lambda(u-x)}\big).
$$

Then $h\lambda\le1/64$, $c\le\lambda/16$, $ca\le\lambda\delta/16$. For either sign $z=c\pm\lambda$, $|z|h\le1$ and $z^2h\le c$. From $e^t\le1+t+t^2$ for $|t|\le1$,

$$
\mathbb E e^{z(U'-v)}
\le 1+z^2\operatorname{Var}(U')
\le e^{c(u-v)} .
$$

Apply this to both terms of $Q$, then use $|v-A(x)|\le|u-x|$ and the monotonicity of $e^t+e^{-t}$ in $|t|$. This yields

$$
\mathbb E Q(U',A(x))\le Q(u,x).
$$

If $Q<1$, then $|u-x|\le\delta$. At entry to the low grid the error bound $19\delta/24$ guarantees

$$
Q\le 2e^{-\lambda\delta/8}=:\beta ,
$$

since $19/24+1/16\le7/8$. This does not require the *true* state to be below $a$. The argument in [ExpRows.lean](ExpRows.lean) and [Charges.lean](Charges.lean) works for all current truths and names, not only a nominal trajectory.

## 4. Accounting for every prefix

Let $\rho=\beta/(N-4)$. Assign the following nonnegative potential $V$:

* Low name: $Q(u,x)$.
* High cell with $d\le2\delta/3$: $\rho\max(0,s-4)$.
* Other high cell: 1.

The initial potential is zero. At any name with $V<1$ the stopping plan passes and every load gives potential zero. A neutral high update has new left endpoint at most $s+1$, costing at most $\rho$ in potential. At demotion $s+1\ge N$, so $V+\rho\ge\beta$, which pays for the low entrance. A neutral low update does not increase conditional expected potential. Hence each fixed row, at every truth with $V<1$, satisfies

$$
\mathbb E[V_{\rm next}\mid\text{current name}]\le V+\rho.
$$

For any prescribed suffix of $j$ writes, the probability of passing now and through the suffix is at least $1-V-j\rho$. Induct on $j$: if $V\ge1$ the bound is trivial; otherwise the current test passes and the expected next bound proves the claim. The tests are hypothetical; no terminal measurement is used when writing. Therefore, for each fixed word $w$,

$$
F_C(w)\le\frac{2|w|}{N-4}e^{-\delta^2/(8\tau^2)} .
$$

This saves a factor of order $N$ compared with simply summing a one-date bound over all dates. [FiniteTape.lean](FiniteTape.lean) constructs homogeneous rows and proves this probability statement, including the empty prefix and both loading letters.

## 5. Deterministic endpoints (written)

For a given horizon $H$, instead take $r=\delta/16$ and retain only high cells with cutoff $D=\min(H+4,r^{-p})$, plus a zero center. If $D=H+4$, no reachable transition by time $H$ can exceed the cutoff: anchors start at most at 4, each neutral shift adds at most 1 and coarsening only reduces the left endpoint. Define arbitrary rows for unused transitions. If $D=r^{-p}$, demote upon crossing to center 0. Then $x\le d+\phi(s)\le 2\delta/3+r<\delta$ at demotion; further neutral writes only decrease $x$. A load from this center uses the same computed anchor rule and restores the high invariant. These deterministic controllers pass everywhere required.

The preceding count gives $O_p(\delta^{-1}+\min\{H,\delta^{-p}\})$, hence $O_p(\min\{H,\delta^{-p}\})$ for $H\ge\delta^{-1}$. No free horizon counter is used. The earlier deterministic all-time construction is also available as [the point-mass special case](Simultaneous.lean). The shorter finite cutoff argument here is a written corollary of the high-cell lemmas, not an additional Lean endpoint.
