# Proof: cutoff diagonals, authenticated moments and the live test

The [contract](README.md) uses $m$ lane labels, capture levels $0,\ldots,r-1$ and availability levels $0,\ldots,s-1$. The two coordinates are ordered in the same direction. The full cutoff rectangle is $0\le p<r-1,\ 0\le q<s-1$. The single-lane gate is
$$
 g_{p,q}(c,a)=1\{p<c,\ a\le q\}.
$$
For the inventory $X$ abbreviate $G_i(u)=g_{p,q}(c_i,a_i)$ with $u=(p,q)$. The population unknown is $P$, an arbitrary real probability vector over the finite product of $J$ and $X$. The target for each late $u$ is $\theta_u=E_P G_J(u)$. All histogram and moment queries below are exact. They do not stand for noisy estimates or a fixed number of original observations.

## 1. Which questions are already linearly tied?

**Known diagonal sums.** On diagonal $D_k=\{(p,q):q-p=k\}$, for fixed $(c,a)$, the accepted integer $q$ are exactly
$$
 [\max(k,a),\min(s-1,c+k)).
$$
Indeed $q\ge a\ge0$, $p=q-k\ge0$, and the requirement $q-k<c$ already implies $p<r-1$. Beginning with $[a,c+k)$, remove any lower overhang below $k$ and upper overhang at or above $s-1$. Since $0\le c$, $a\le s-1$ and $k<s-1$, neither correction removes unavailable points and they cannot overlap. Thus, with $x_+=\max(x,0)$,
$$
 \sum_{(p,q)\in D_k} g_{p,q}(c,a)
 = [k-(a-c)]_+ - [c+k-(s-1)]_+ - [k-a]_+ . \tag{1}
$$
The right side needs only separate histograms of $a-c,c,a$. The free tables give these for the selected lane: sum the masses of $J=i$ with the chosen feature of lane $i$ over $i$. Averaging (1) fixes the sum of the $\theta_u$ on every diagonal. For $m=1$ the complete inventory law fixes even the individual rates.

On each diagonal choose a **root** $u_0$ outside the demanded subset, if possible, and any root otherwise. Keep every requested nonroot cutoff there. Denote the union of kept cutoffs by $B$. Its size is
$$
 \rho=|B|=\sum_k\min\{|D_k\cap\mathcal F|,\ |D_k|-1\}.
$$
Knowing $\theta_u$ on $B$ suffices: a requested root is missing only when the entire diagonal was requested, in which case subtract all other values from (1). With all tasks requested, the number of cuts is $(r-1)(s-1)$ and there are $r+s-3$ diagonals. Their difference is $(r-2)(s-2)$.

**No further universally valid restrictions on the independent directions.** Regard the signed table
$$
 H=\begin{pmatrix}-1&1&0\\1&0&-1\\0&-1&1\end{pmatrix}
$$
as supported on three successive capture and release levels; $H_{uv}$ denotes the translate beginning at $(u,v)$. It has zero row, column and $a-c$ diagonal sums. In particular it integrates to zero against *any* function of just one of these three features. A direct quadrant sum gives
$$
 \langle H_{uv},g_{p,q}\rangle
    =1\{(p,q)=(u,v)\}-1\{(p,q)=(u+1,v+1)\}. \tag{2}
$$
The translate fits precisely when both displayed cutoffs belong to the rectangle. Chaining consecutive transfers, with sign reversed if necessary, moves one unit from a diagonal's root to any kept cutoff $h$. Call the resulting signed single-lane table $Z_h$. It has zero total and zero feature histograms, and
$$
 \langle Z_h,g_u\rangle=1\{h=u\},\qquad u,h\in B. \tag{3}
$$
All intermediate cutoffs, including unrequested ones, cancel. This constructs the necessary independent directions directly, without assuming that different lane timings are statistically independent.

As a byproduct, when all cutoffs are used these $(r-2)(s-2)$ degrees of freedom exhaust the kernel of the three histogram maps on one $r\times s$ table. Indeed all gate expectations plus row and column masses determine that table: $P(c\le p,a\le q)=P(a\le q)-E[g_{p,q}]$, and two finite differences invert its cumulative sums. Thus (1) gives the upper bound and (3) gives equality.

## 2. Attaining the two calibration counts

For each $u\in B$, a pointwise telescoping identity is
$$
 G_J(u)=G_m(u)+\sum_{k=1}^{m-1}1\{J\le k\}
       \big(G_k(u)-G_{k+1}(u)\big). \tag{4}
$$
The expectation of $G_m$ is known from the unbound inventory law. Each summand requires one **paired** scalar of the allowed form $E[b(J)h(X)]$. It can use a ternary timing contrast $-1,0,1$; this is one real-valued population statistic, not a single binary latch on an episode. In the **single-lane prefix** contract, take the two expectations separately and subtract. This proves the upper bounds $(m-1)\rho$ and $2(m-1)\rho$. In both cases the measured cross-moments link a certified route marker to actual times in the same episode before averaging. Multiplying marginal estimates does not do this.

## 3. Lower bounds even with adaptive moment choices

For each $i$ and $h\in B$, lift $Z_h$ to a signed inventory table $Z_{i,h}(X)$ supported where all lanes except $i$ are fixed at $(0,0)$. Its response to $G_\ell(u)$ is $1\{i=\ell,h=u\}$ for $u\in B$. If $\ell\ne i$ this uses zero total. Every function of one permitted feature per lane integrates to zero against the lift: all other lanes are constant on its support, reducing it to just a single-feature function at $i$. In particular all lifted tables have zero total.

Use the strictly positive uniform law $P_0$ on all routes and inventories. Run any deterministic calibration algorithm on $P_0$. This freezes the list of scalar moments it requests on that path. Perturbations below preserve the complete free tables and all answers on that list. By induction they preserve subsequent choices and stopping as well. A signed perturbation of zero total gives an admissible alternative $P_0+t\Delta$ for sufficiently small positive $t$ by finiteness and strict positivity. There is no approximation assumption.

### 3.1 Arbitrary separable factors

Suppose the list consists of $d<(m-1)\rho$ moments $E[b_\ell(J)h_\ell(X)]$. In $(m-1)\rho$ unknown coefficients $w_{i,u}$, $i<m$, $u\in B$, solve the $d$ homogeneous equations
$$
 \langle V,h_\ell\rangle=0,\qquad
 V(X)=\sum_{i<m,\ u\in B}w_{i,u}Z_{i,u}(X).
$$
There is a nonzero solution. Select $i,u$ with $w_{i,u}\ne0$. Put
$$
 \Delta(j,X)=(1\{j=i\}-1\{j=m\})V(X).
$$
Summing over $j$ leaves the entire inventory law unchanged. For each route, every free timing projection is unchanged by the lift property above. Each paid scalar changes by a multiple of $(b_\ell(i)-b_\ell(m))\langle V,h_\ell\rangle=0$. But the target $\theta_u$ changes by
$$
 t\langle V,G_i(u)-G_m(u)\rangle=t w_{i,u}\ne0.
$$
The single function $V$ suppresses all the timing factors before the route pair is even chosen. This is why allowing arbitrary real factors does not beat the stated dimension bound. Arbitrary real **laws** matter here: on a finite list of candidate empirical count vectors, unlimited-precision scalar encodings could behave differently.

### 3.2 One lane per prefix statistic

Fix a boundary $k\in\{1,\ldots,m-1\}$ and separately choose $i=k$ or $i=k+1$. Consider just the paid moments that use exactly this boundary and lane $i$. Fewer than $\rho$ such moments leave a nonzero combination $V=\sum_{u\in B}w_u Z_{i,u}$ orthogonal to their timing factors. Set
$$
 \Delta(j,X)=(1\{j=k\}-1\{j=k+1\})V(X).
$$
Every different prefix takes the same value at these two adjacent routes, so its response vanishes. At boundary $k$, statistics of any other single lane are constant on the support of $V$, hence unchanged. The listed moments on lane $i$ vanish by construction. The free tables are unchanged as before. The target for any $u$ with $w_u\ne0$ changes by $t w_u$ or $-t w_u$ according to the chosen side. Consequently at least $\rho$ statistics are necessary in each of the $2(m-1)$ disjoint boundary-lane classes. Equation (4) attains this bound.

These are exact worst-case costs, not costs particular to each possible set of observed tables. For example a route known to be constant can make everything free. Multiplicity of duplicate records does not add a new direction.

## 4. Live eligibility of one token

For one fixed interior task the two physical latches in a lane can have any of their four Boolean patterns. To realize a given freshness bit take $c_i=p$ or $p+1$; to realize readiness take $a_i=q+1$ or $q$. This remains possible independently across lanes, always with positive capture-to-export and export-to-availability delays. Let $F_i,R_i$ denote the latch bits. All $J$ are possible at a common export stamp, and the desired Boolean is $F_J\land R_J$.

**Fixed list.** Omitting any latch loses on two inputs at its lane differing only there, with its partner true. Omitting boundary $k$ loses the distinction between $J=k$ and $J=k+1$ with the identical latch vector giving opposite lane answers. All $2m$ latches and $m-1$ boundaries suffice. Repeated timestamps are constant and cannot repair an omission.

**Adaptive.** Binary-searching the physical lane and reading both of its latches takes $\lceil\log_2 m\rceil+2$ bits. To see why testing some latches first cannot improve this worst case, even grant **arbitrary one-bit functions of the lane** as routing tests. Take a depth-$d$ decision tree, padding shorter paths if necessary. On the all-true latch input prune each latch node to its true child. The remaining tree branches only at route tests. Each reachable leaf handles some set of $b$ possible lanes. Every one of those lanes must have had both its latches tested along the path, since otherwise flipping an untested bit would leave that same answer wrong. So at least $2b$ latch queries occurred on the original path. With $\ell$ route bits on that path we have $\ell+2b\le d$.

A binary tree gives $\sum_{\text{leaves}}2^{-\ell}\le1$ by halving the mass at each route branch. Because $4b\le 2^{2b}$, summing over the disjoint lane sets gives
$$
 4m\le\sum_{\text{leaves}}2^{2b}
     \le 2^d\sum_{\text{leaves}}2^{-\ell}\le 2^d.
$$
This proves the claimed integer lower bound. The same exact live bounds hold with independent coins and a hard worst-case depth: the finite inputs admit a simultaneous correct deterministic tape whenever all must be correct almost surely.

The latches and authentication path are stipulated, not inferred from a time column. With a directly available selected-lane ready bit or an authenticated joint certificate, with a free trial action, or with extra restrictions on the feasible timings, these counts need not apply.
