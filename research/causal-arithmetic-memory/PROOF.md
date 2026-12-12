# Exact and approximate online memory

All resources and the per-word conditional excess $\Delta$ are as in [MODEL.md](MODEL.md). The writer is deterministic and can be stopped after any observed word. In this document words are chronological: $av$ appends continuation $v$ to history $a$. Lean stores newest letter first, so the same concatenation is `v ++ a`.

## 1. Continuations give an actual quotient

Let $z_a=(x_a,y_a)$ be the normalized state, $F_v$ the update along $v$, and $A(z)$ the canonical two-receipt, two-question response table (ties to one). Define
$$
\operatorname{mark}(a):v\mapsto A(F_v z_a).
$$
Equality of these functions persists after any common next letter. Store the mark, update using any representative word of the mark, and on stopping take the bucket for the selected receipt. This implements every canonical report. Conversely any machine producing the canonical table must separate different marks, since equal names have equal names under every common continuation. The number of reachable marks is the exact canonical width, including when it is infinite.

If $w=a/d$ and $3\nmid d$, no finite word can tie: after $n$ letters each normalized coordinate is an integer divided by $2^{n+1}$, so each $h_r$ has denominator dividing $d\,2^{n+1}$. Neither threshold is attainable. In this case every zero-excess machine is canonical and its minimum width is exactly the number of marks. This sufficient tie-free condition is not asserted necessary. In the presence of ties, canonical width is an upper bound for arbitrary optimal policies. All lower bounds below **allow either tie decision**.

## 2. Dyadic continuation geometry

Write $c_0=w,c_1=1-w$, $y_0=y,y_1=1-y$ and
$$L_{r,s}(z)=c_r x+(1-c_r)y_s.$$
For any $n$-letter continuation $v$ with $D=2^n$ and $s=n\bmod2$,
$$
 F_v z=\left(\frac{x+i}{D},\frac{y_s+j}{D}\right),
 \qquad i,j\in\{0,\ldots,D-1\}.
$$
Every such pair is possible for the given $n$. To append $(A,B)$ replace $(i,j)$ by $(i+AD,D-1-j+BD)$ and flip $s$. Each bit independently selects one half of the new range, and the reversal of $j$ is bijective. At the initial center these states are all grid-cell centers, hence dense in the unit square over finite words.

The receipt-$r$ threshold test at the end of that suffix is a weak affine inequality
$$
 L_{r,s}(z)\ge t,\qquad t=Dq-j-c_r(i-j),\qquad
 3t=m-3c_r k,
$$
where $k=i-j$ is integral with $|k|\le D$ and $m=3Dq-3j$ is integral. Only $0<t<1$ matters, since all reachable projected scores are strictly internal. All four orientations matter to the online machine, even though only $s=0$ is needed at the current stop.

**Counting signs, including ties.** Any $n$ weak affine predicates in the plane give at most $n^2+1$ distinct sign vectors. To add one predicate, give each old pattern one default extension, using the negative side when possible. Each extra pattern has witnesses on both sides (nonnegative and negative). Their segment meets the new zero line with the same old pattern: strictly negative old values stay negative; nonnegative ones remain nonnegative. Restricting the old predicates to that line gives at most $n$ patterns for $n-1$ predicates: the same argument in one dimension adds at most one pattern per point. Constant predicates never split. Summation gives even $1+n(n+1)/2\le n^2+1$. The bound does not require general position or perturbation.

**Rational upper bound.** If $dw$ is integral, then so is $3dt$. Thus all active tests, at every future depth, lie among $4\cdot 3d$ predicates $L_{r,s}\ge b/(3d)$ with $0\le b<3d$. Their joint signs determine the entire mark. The arrangement bound and the quotient constructor prove width $\le(12d)^2+1$. The controller stores a finite index, not an exact real posterior. For an explicit arithmetic construction and minimization see [the oracle](COVERAGE.md).

## 3. A lower bound for any feasible writer

For $k\in\{0,\ldots,K-1\}$ write $f_k=wk-\lfloor wk\rfloor$. Suppose $K\ge1$, $0<\rho\le1/32$, and $|f_k-f_l|\ge\rho$ whenever $k\ne l$. Then

$$
 2048K\varepsilon<\rho \quad\Longrightarrow\quad
 K^2\le256 M. \tag{1}
$$

Here $M$ is the actual pre-read width; arbitrary post-read memory is allowed. The argument has three parts.

**Realizing two transverse tests.** Take the first power $D=4^n\ge4K$, so $D\le16K$, and write $D=3b+1$, $b\ge K$. For $k,l<K$ put $H=\lfloor wk\rfloor-\lfloor wl\rfloor$ and $J=k-l-H$. Each has absolute value at most $K-1$, since both $\lfloor wk\rfloor$ and $k-\lfloor wk\rfloor$ belong to $[0,K-1]$. Use the low question $q=1/3$ and the following two suffixes:

| receipt | scale | digit pair $(i,j)$ | projected score $U$ | cut $T$ |
|---|---:|---|---|---|
| 0 | $D$ | $(b+J,b-H)$ | $wx+(1-w)y$ | $1/3-(f_k-f_l)$ |
| 1 | $2D$ | $(2b+H,2b-J)$ | $(1-w)x+w(1-y)$ | $2/3+(f_k-f_l)$ |

All digits are legal. Substitution gives, with the indicated scale $D'$ and suffix $v$,
$$D'(h_r(F_vz)-1/3)=U_r(z)-T.$$
These are actual common input suffixes. No suffix label, future length or receipt is present during the prefix write.

**Packing the pre-read square.** Split the fractional parts into 16 equal bins and choose one representative index $l$ in each nonempty bin. Use that representative for every $k$ in its bin. Both cuts $T_r(k)$ are within $1/16$ of their central values $1/3,2/3$. Within a bin, distinct indices have cuts at least $\rho$ apart in each orientation.

The map $(x,y)\mapsto (U_0,U_1)$ contains the whole square $[1/4,3/4]^2$ in its image. Around the common center $(1/2,1/2)$ the matrix is
$$
 B=\begin{pmatrix}w&1-w\\1-w&-w\end{pmatrix},
 \qquad B^2=(w^2+(1-w)^2)I.
$$
The denominator is at least $1/2$, and each absolute row sum is one, so the inverse takes that smaller square into the unit square. For every pair $(k,l)$ aim at $(T_0(k)+\rho/4,T_1(l)+\rho/4)$, which is safely in the smaller square. Density gives an actual word whose two projections are each between $\rho/8$ and $3\rho/8$ above the designated cuts, since the projections are 1-Lipschitz.

**Forcing different machine names.** If two pairs agree in both bin labels but differ in one index, use the larger of the two corresponding cuts in that orientation. The two projected prefix values straddle it by at least $\rho/8$. The realized common suffix divides these margins by at most $32K$, leaving both terminal margins strictly larger than $8\varepsilon$ under (1). Each side therefore forces a distinct report for the same receipt and question by the excess identity. Equal old names could not do that. The map from the $K^2$ pairs to (bin, bin, stored name) is injective, proving (1). Bin labels are a proof device, not extra memory given to the controller.

**Exact consequences.** At zero excess any finite set of distinct residues has a positive spacing (truncate to $1/32$). If $d$ is the least positive denominator, take $K=d$: coincident residues would give a smaller denominator. If $w$ is irrational take $K$ arbitrarily large. Thus exact finite-state realization is equivalent to rationality, and for reduced denominator $d$ the minimum width is $\Theta(d^2)$ uniformly. This obstruction is to the **decision table**, not to reproducing an irrational numerical posterior.

**A sharp positive-tolerance obstruction.** At $w=1/\sqrt2$, for indices differing by $h>0$ put $m$ equal to the corresponding nonnegative difference of floors. Both are at most $K$. Since $h^2=2m^2$ has no positive solution by even descent,
$$
 |wh-m|(wh+m)=|h^2-2m^2|/2\ge1/2.
$$
Thus fractional parts are separated by $1/(4K)$ and we may use $\rho=1/(32K)$. Any $K\ge1$ satisfying $65536K^2\varepsilon<1$ forces $K^2\le256M$. Conversely take the first $K$ with $K^2>256M$. Since $M\ge1$, $K^2\le4(K-1)^2\le1024M$; the forcing condition must fail. It follows that $M\varepsilon\ge2^{-26}$.

## 4. Finite online approximation for every accuracy

For any integer $K\ge1$ partition reachable states by:

1. the two coordinate grids of mesh $1/K$, using the $2K$ weak cuts $Kx,Ky\ge b$ for $0\le b<K$;
2. tests sufficient to determine **all** continuation reports with scale $D\le K$.

The second list can use just $12(2K+1)$ predicates. For each $r,s$ and each integer $-K\le k\le K$, an active intercept $3t=m-3c_r k\in(0,3)$ has $m=\lfloor3c_r k\rfloor+j$ for $j=1,2,3$. Use all three, even if one is inactive. The arrangement bound therefore gives at most $(26K+12)^2+1$ names. No arithmetic assumption on $w$ is needed for the existence of this finite table.

Use one representative word for each nonempty cell. Initialize with the cell containing the center. For each next letter update the **representative**, then replace the result by the representative of its new cell. Read the selected bucket of the final representative. This is causal and never recomputes a lost prefix. Within a grid cell the coordinate errors are at most $1/K$; the representative error at the next step is therefore at most $1/K$ plus half its previous value. It is always at most $2/K$.

That bound alone would not prove the desired rate. Instead prove simultaneously for **every history and every exact future suffix** that a mismatch of canonical decisions between its true state and its current representative, after applying that suffix exactly to each, has true score margin at most $2/K^2$:

* If the suffix scale is $D>K$, the contraction through the suffix bounds the score discrepancy by $2/(KD)\le2/K^2$.
* For $D\le K$, the last representative replacement does not alter that suffix's report, by the short-test partition. At initialization the reports agree. Otherwise undo just this replacement and use the induction at the preceding history with the last letter prepended to the suffix. The true state after continuation and hence its margin are unchanged. The induction hypothesis covers this longer suffix whether or not it is short.

Taking the empty suffix and summing four margins divided by eight gives excess at most $1/K^2$. No joint future information is read by the writer; the counterfactual suffixes certify its transition table.

For $0<\varepsilon\le1$ take the least positive $K$ with $\varepsilon K^2\ge1$. Then $\varepsilon K^2\le4$ and
$$
 \varepsilon M\le\varepsilon[(26K+12)^2+1]\le5777.
$$
This matches the $1/\varepsilon$ order at the quadratic irrational above. It is a worst-accuracy upper law, not a prediction of the fine behavior at every irrational. A direct coordinate grid alone at resolution $\varepsilon$ would cost order $1/\varepsilon^2$ names; the short-test constraints save one whole power.
