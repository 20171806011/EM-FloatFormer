# Coupling two height partitions gives a four-query lower exponent of 61/68

Let $r=\sigma^2$, $n=1/\sigma$ and $T^{(4)}_r=\{0,\sigma,1-\sigma,1\}$. There are constants $c>0$ and $C<\infty$ independent of $r$ such that every admissible randomized one-read protocol on this menu satisfies, for small $r$,

$$
 N \ge c\,r^{-2}\sigma^{5/12}[\log(2/\sigma)]^{-C}.
$$

This first estimate gives lower coefficient $43/48$. Iterating the two height cutoffs at the end of the proof gives the stronger finite-scale bound
$$
 N\ge c\, r^{-2}\sigma^{7/17}[\log(2/\sigma)]^{-2/7}.
$$
Thus the lower coefficient is $61/68$, exceeding the three-query floor $17/19$ by $3/1292$. It applies to the worst $m$-point moving menu for every fixed $m\ge4$ by padding. For polynomially growing cardinalities the worst-set floor becomes $\max(61/68,7/8+\kappa/2)$, a strict gain over the grid floor for $0<\kappa<3/68$. The proof uses observations at four distinct queries only in comparisons of conditional risks. A reader still takes one observation.

## Edges at either end of the query interval

Retain the joint state/seed event that the four conditional MSEs are each at most $32r^2$. Markov's inequality gives mass at least $7/8$. Fix a seed and message. Write $i,j,k,l$ for the real sensor-mean bin indices of width $\sigma$ at $0,\sigma,1,1-\sigma$, respectively. Use the two auxiliary height labels

$$
 q=\lfloor z/\sigma\rfloor,\qquad p=\lfloor (z-F(s))/\sigma\rfloor .
$$

At fixed $q$ put one near edge $(i,j)$ for each occupied pair. At fixed $p$ put one far edge $(k,l)$ for each occupied pair. Write $A_q$ and $A'_p$ for the full counts of incident row and column vertices at the two ends. The Gaussian comparisons and bounded derivative argument of the moving-triple converse apply at both ends. At the far end use height $z'=z-F(s)$, near targets $z',z'+\sigma F(s)$ and the distant target $z'+F(s)$. The sign change does not affect any span or absolute mixed difference. The change from $z$ to $z'$ preserves three-dimensional volume. [Moving-triple reduction](MOVING_TRIPLE_LOWER.md)

In particular $\sum_q A_q+\sum_p A'_p\le Cn$. Every edge in either graph carries at most $C\sigma r^2$ retained mass, and every height band has at most $Cn$ edges. We can bound the mass of any subset by counting its edges at either end. For the near graph a fixed $(q,k)$ permits $O(1)$ edges: the far readout at the midpoint of bin $k$ fixes $z-F(s)$ to $O(r)$, while $q$ fixes $z$ to $O(\sigma)$. Consequently $s$ and then both near sensor means are fixed to $O(\sigma)$. All estimates hold for subsets of retained states formed later in the proof.

Let $d=|a_\sigma-a_0|$. At $d\le\sigma$ the full retained message mass is $O(r^2)$ by the primary-row comparison. For $\sigma<d\le n^{-1/12}$, the per-band harmonic estimate
$$
 E_q/A_q\le C\big(n^{1/3}+n^{3/7}d^{1/7}[\log(2n)]^{2/7}\big)
 \le C n^{5/12}[\log(2n)]^{2/7}
$$
already suffices. Here $E_q$ is the full near edge count. In the rest of the proof take $d>n^{-1/12}$. [Harmonic estimate, equation (2)](MOVING_ADVANCES.md)

## Removing small far bands and dense intervals of far heights

Write $L_0=\log(2n)$. The fifth-moment bound in a full far band can be made log-free. Write $E,A$ for its edge and vertex counts and $D=E/A$. For $D\ge1$, split vertices on each side into clones of degree at most $\lceil D\rceil$, retaining every edge once. Each side has at most $2A$ clones. As in the degree refinement, rectangles from a fixed corner with a physical displacement at most $U$ give $O(UD)$ opposite edges, while the others give $O(n/U)$ by the rectangle area and window bounds. These upper bounds use original bin labels; the neighbors of each clone have distinct physical labels and every physical edge has a unique lift. Take $U=\max(1,\lceil\sqrt{n/D}\rceil)$ and use $D\le Cn$. Then $D^4\le CR\le CE\sqrt{nD}$ by the two Cauchy–Schwarz inequalities for the clone graph. Squaring and substituting $E=DA$ gives $E^5\le CnA^7$. If $D<1$ this is immediate. If the far pair's action difference is at most $\sigma$, each $k$ has $O(1)$ choices for $l$ and the same bound follows directly. The union of bands with $A'_p\le n^{13/24}$ thus has at most
$$
 C n^{1/5}(n^{13/24})^{2/5}\sum_p A'_p
 \le C n^{1+5/12}
$$
far edges. Charge their mass at the far end and remove their states. There remain at most $C n^{11/24}$ possible far height labels $p$. [Far-band degree bound](DEGREE_REFINEMENT.md)

Set $U=\lceil n^{1/3}\rceil$ and $B=\lceil U/d\rceil$. Partition the integer $p$-axis into blocks of length $B$. Call a block dense if it contains more than $n^{1/4}$ remaining labels. At most $C n^{5/24}$ blocks are dense. For one such block $J$ and fixed $q$, all its states have $s$ in an interval of length $CB\sigma$: their $z$ and $z-F(s)$ spans are at most $\sigma$ and $B\sigma$, respectively, and $F'\ge2$.

The near pairs of these states lie in a band where $j-i$ ranges over an interval of length $O(1+dB)$, by the sensor-mean identity. Partition the $i$-axis and $j$-axis into blocks of integer length $\lceil1+dB\rceil$. Each horizontal block meets only $O(1)$ vertical blocks through near edges, and conversely. In one occupied block pair let $I_0,J_0$ count its incident labels. Its near edges number at most $I_0J_0$ and at most $CB$. Indeed the primary sensor mean ranges over $O((1+dB)\sigma)$ there, $s$ spans $O(B\sigma)$ and hence the far sensor at time 1 meets $O(B)$ bins $k$. For this fixed $q$ each $k$ permits $O(1)$ edges. Taking the geometric mean of the two bounds gives at most $C\sqrt B(I_0+J_0)$ edges. The bounded number of partner blocks makes the sum at most $C\sqrt B A_q$, for this $q,J$. Since $B\le Cn^{5/12}$, summing over dense $J$ and over $q$ gives
$$
 C n^{5/24} n^{5/24}\sum_q A_q\le Cn^{1+5/12}
$$
near edges counted with possible repetitions. Charge this mass at the near end and remove these states.

## Sparse heights control short sides of near rectangles

Every $p$-interval of length $C_1 B$ now contains at most $C_{C_1}n^{1/4}$ possible labels. Fix $q$ and let the residual simple near graph have $E$ edges, $A$ incident vertices and average ratio $D=E/A$. Empty or $D<1$ cases satisfy the desired bound. Split each vertex into clones of degree at most $\lceil D\rceil$, partitioning its incident edges arbitrarily. Each side has at most $2A$ clones. At each clone all neighbors have distinct original physical labels since the graph was simple. Ordered four-walk count $R$, allowing repetitions, satisfies $D^4\le C R$ by two applications of Cauchy–Schwarz on the clone graph.

Fix a corner $(i,j)$ of a rectangle, using physical labels for distances. If the other row $i'$ is within $U$ of $i$, the edge $(i',j)$ is witnessed at a far height $p'$ within $O(B)$ of the corner's far height. Indeed the nominal horizontal coordinates $(i-j)\sigma/(a_\sigma-a_0)$ and $(i'-j)\sigma/(a_\sigma-a_0)$ differ by at most $U\sigma/d$ and have witness errors at most $\sigma/d$. The two $z$ values lie in the same $q$-bin and $F'$ is bounded on the support. Thus there are $O(n^{1/4})$ choices for $p'$. For fixed $p',q,j$ there are only $O(1)$ possible $i'$: $F(s)=z-(z-F(s))$ ranges over $O(\sigma)$, and knowing the mean at $j$ to accuracy $\sigma$ then fixes the primary mean to $O(\sigma)$. Each such $i'$ has at most one representative at the initial column clone. The other column can be chosen in at most $\lceil D\rceil$ ways. Interchanging the indices gives the same bound for a short column. These bounds count repeated-vertex rectangles as well.

If both displacements exceed $U$, the exponential mixed-difference estimate gives $|i-i'||j-j'|\le Cnd$. Both displacements are therefore at most $Cnd/U$. A square of this radius contains $O(n/U)$ opposite edges by the moving-triple window bound: for a square of side $S\ge1$, the far sensor at time 1 spans $O(S\sigma/d)$ and each $(q,k)$ permits $O(1)$ edges. A physical opposite edge lifts to a unique clone edge. Together these estimates give
$$
 D^4\le CR\le C E(Dn^{1/4}+n/U).
$$
Since $E\le Cn$, either $D^3\le C n^{5/4}$ or $D^4\le Cn^{5/3}$. Both give $D\le Cn^{5/12}$. Summing the residual near edge counts over $q$ costs at most $Cn^{1+5/12}$.

Multiply the three counts by the mass bound $C\sigma r^2$ per counted edge. Together with the harmonic estimate for small action gaps, this gives at most $Cr^2 n^{5/12} L_0^{2/7}$ retained mass per message in all action regimes. Sum over the $N$ messages, integrate over seeds, and use the retained mass $7/8$. Since $\sigma=\varepsilon^{1/4}$, the stated exponent follows. The exact lower and upper exponents for four queries are still separated. This argument distinguishes the three- and four-query lower bounds and supplies the four-query lower bound for all larger menus; it does not give a new increment for each $m>4$.

## Iterating the two height cutoffs gives lower coefficient 61/68

Fix $\gamma=7/17$. All constants below are independent of the number of cutoff iterations.

Put $s_0=3-7\gamma$. If either near action gap (at $0,\sigma$ or at $1,1-\sigma$) is at most $n^{-s_0}$, the harmonic estimate at that end bounds its total edge count by $Cn^{1+\gamma}[\log(2n)]^{2/7}$, with the row-mass estimate covering gaps at most $\sigma$. Assume henceforth that both gaps exceed $n^{-s_0}$. The log-free small-band estimate at either end removes all states with $A_q\le n^{a_0}$ or $A'_p\le n^{a_0}$ at total cost $C n^{1+\gamma}$ counted edges, where $a_0=(5\gamma-1)/2$. This follows from $(1+2a_0)/5=\gamma$. At each removal, charging a counted edge costs at most $C\sigma r^2$ mass.

Suppose that at both ends all remaining bands have full vertex count above $n^a$. There are at most $Cn^{1-a}$ distinct active heights at each end. We may upgrade both cutoffs to $n^{a'}$, where
$$
             a'=(16\gamma-6+2a)/3. \tag{3}
$$
To prove this, first consider the remaining states in near bands with $A_q\le n^{a'}$. Fix
$$
 b=2\gamma-a',\qquad u=1+a'-3\gamma,\qquad
 U=\lceil n^u\rceil,\qquad B=\lceil U/d\rceil.
$$
Here $d$ is the near action gap. Partition the active far heights into blocks of length $B$. Dense blocks with more than $n^b$ active heights number $O(n^{1-a-b})$. Their cost per near band is at most $C n^{1-a-b+(u+s_0)/2} A_q$ by the local strip count already proved. Substituting (3) gives $1-a-b+(u+s_0)/2=\gamma$ exactly.

In the residual graph of such a near band, let $E,D$ have their previous meanings, with $D=E/A_{\rm res}$ for its own active vertex count. Now $E\le D A_q\le D n^{a'}$. The sparse rectangle estimate $D^4\le C E(Dn^b+n^{1-u})$ yields either $D^2\le Cn^{a'+b}$ or $D^3\le Cn^{a'+1-u}$. Since $a'+b=2\gamma$ and $a'+1-u=3\gamma$, the count is $O(n^\gamma A_q)$. The same argument with the two ends exchanged charges the remaining states in far bands with $A'_p\le n^{a'}$. The successive cutoff exponents lie between $9/17$ and $10/17$, so $b\ge4/17$ and $u\ge5/17$. The absolute constants in these bounds use only the original vertex budgets, the Gaussian window counts and the ceiling estimates for positive powers of $n$. Each pass charges at most $C n^{1+\gamma}$ newly removed edges with this same constant.

The fixed point of (3) is $a_*=16\gamma-6=10/17=(9-19\gamma)/2$, with $a_0=9/17$. Its difference from the next iterate is $2/3$ times its difference from the current iterate. After $j$ passes the deficit is $(2/3)^j/17$. Choose the least $j\ge0$ giving deficit at most $1/\log n$. Thus $j=O(1+\log\log n)$ for large $n$ and $n^{a_*-a}\le e$ at the attained cutoff $a$.

For the final count there is no restriction on $A_q$. Set $b=3\gamma-1$, $u=2-4\gamma$ and use the attained cutoff $a$ at the far end. The dense-block exponent is $1-a-b+(u+s_0)/2=\gamma+a_*-a$, which costs at most $e n^\gamma$ per vertex by the stopping condition. In the sparse case use $E\le Cn$: either $D^3\le Cn^{1+b}$ or $D^4\le Cn^{2-u}$. Both give $D\le Cn^\gamma$. The initial removals and final count each cost $C n^{1+\gamma}$ counted edges, and all intervening passes together cost $C j n^{1+\gamma}$. Since $1+\log\log n=O([\log(2n)]^{2/7})$, this fits the logarithmic factor in the small-action-gap branch. Converting the counts to mass and summing over messages proves the finite-scale bound. The resulting coefficient is $1-7/68=61/68$. [Lean power and cutoff calculations](lean/FourMenuPowers.lean)
