# Equal three-track failure statistics can conceal a different forgetting budget

**Summary.** Two co-failure processes can agree on the entire failure distribution seen by *any three tracks*, yet require $\Theta(\log q)$-different amounts of sealed memory for exact recovery. One process is the uniform circle of an inversive plane, the other the uniform subset of the same size. Two families of parity stripes suffice for the geometric process. For the unrestricted process the difference has a **sharp error-dependent order** when sufficiently many genuine surviving bits can be read: it grows without bound precisely when $\log_2(1/\epsilon)/q\to\infty$. This is a digital, single-query minimax theorem, not evidence about RF measurements, neural training, or unrestricted cognition.

## 1. Problem

A finite agent first observes an arbitrary $k$-bit payload. It must seal a message $M$ of width $B$ before learning a set $F$ of exactly $d$ inaccessible tracks. One target arrives together with $F$. A surviving target is available directly; a lost target may use up to $r$ live bit reads from the surviving payload. Reads can be adaptive. The number of internal operations and transient workspace are not being optimised. There is no hidden payload state or free common seed. Any seed carried through sealing counts in $B$. Risk is the maximum marginal error over every input, possible $F$, and target, not average risk under the distributions below. Those distributions compare the available failure statistics. In particular, a rare but supported $F$ still must satisfy the guarantee. The task asks for one late target, not joint success at several queries. Take $q$ to be a prime power throughout; both even and odd characteristic are covered.

## 2. Affine example: equal pair marginals, at most $q-1$ reads

Let $k=q^2$, $d=q$, and identify tracks with $\mathbb F_q^2$. Model A erases a uniform affine line; model U erases a uniform $q$-element subset. There are $q(q+1)$ affine lines, each point lies on $q+1$, and two distinct points lie on exactly one common line. Thus the two distributions have
\[
 \Pr(v\in F)=1/q,\qquad \Pr(v,w\in F)=1/[q(q+1)]\quad(v\ne w).
\]
These numbers determine the complete joint two-track presence/absence law.

Save every row and column parity, omitting one redundant check because the XOR of all row checks equals that of all column checks. On any failed line one of the projections to the two axes is injective. For a queried point, use that projection's parity stripe, which contains exactly one erasure, and read its $q-1$ surviving bits. Thus $q\le B_{\rm A}(0)\le2q-1$; the lower bound holds even with all surviving information by varying the $q$ missing bits on a fixed line. Also $B_{\rm A}(\epsilon)\ge q[1-h_2(\epsilon)]$ by the same fixed-line test and bitwise Fano. At $q=2$, all lines are all pairs; both models have exact width 3, by the complete two-erasure bound. The separation is asymptotic, not a claim of different widths at the smallest field.

The unrestricted model requires $\Omega(q\log q)$ if exact, even with all survivors; with all survivors the matching upper bound follows in Section 4. At $r=q-1$ the $\Omega(q\log q)$ lower still holds but this paper does not prove a matching zero-error upper for model U. At **fixed positive** error and that same $r=q-1$, Section 5 proves $\Theta_\epsilon(q)$ in both models. The intermediate local error phase is open.

## 3. Inversive example: equal up-to-three joint laws

Let $k=q^2+1$, $d=q+1$, and take the point set $\mathbb F_{q^2}\cup\{\infty\}$. Write $\bar x=x^q$ and $N(x)=x\bar x\in\mathbb F_q$. The geometric candidates for $F$ are of either form:
* an affine $\mathbb F_q$-line in $\mathbb F_{q^2}$ together with $\infty$;
* a norm circle $\{x:N(x-a)=c\}$ with centre $a\in\mathbb F_{q^2}$ and $c\in\mathbb F_q^\times$.

Each has $q+1$ points. The norm map onto $\mathbb F_q^\times$ has kernel of size $q+1$, since the multiplicative group of a finite field is cyclic and $N(x)=x^{q+1}$. There are $q(q+1)+q^2(q-1)=q(q^2+1)$ blocks.

### 3.1 Exact triple design

Any triple containing $\infty$ has exactly one possible block, the extension of the line through the other two points. A finite line parameterised $a+tb$, $t\in\mathbb F_q$, $b\ne0$, meets a given norm circle in at most two points, because the coefficient of $t^2$ is $N(b)\ne0$. Hence a finite collinear triple has only the extended-line block.

For three noncollinear finite points $x_1,x_2,x_3$, subtract the first norm equation from the other two. The centre $a$ must solve
\[
 \operatorname{Tr}\big((x_i-x_1)\bar a\big) = N(x_i)-N(x_1),\quad i=2,3,
 \qquad \operatorname{Tr}(u)=u+\bar u.
\]
The trace pairing is nondegenerate: the trace is a nonzero $\mathbb F_q$-linear functional, and multiplication by a nonzero field element and conjugation are bijections. In characteristic two the trace is nonzero, for a point outside $\mathbb F_q$ is not fixed under conjugation; the odd case also follows from $\operatorname{Tr}(1)=2$. Noncollinearity makes the two differences independent over $\mathbb F_q$, so the equations determine a unique $a$. Then $c=N(x_1-a)$ cannot be zero, since that would force all three points to equal $a$. This proves the classical $3$-$(q^2+1,q+1,1)$ design directly.

For a fixed $t$-set $T$ with $t\le3$, the number of circles containing it is $\binom{k-t}{3-t}/\binom{d-t}{3-t}$, by counting all incident triples containing it. Uniform circles therefore satisfy $\Pr(T\subseteq F)=\binom{d}{t}/\binom{k}{t}$, exactly the uniform $d$-subset values. By inclusion-exclusion this also matches presence/absence configurations, not just the all-failed events, on every set of up to three tracks. The distributions are not claimed to have the same entropy or higher-order statistics. At $q=2$ every three-element subset is already a circle. In that case both models require 4 exact bits: a length-5 binary fibre of distance 4 can have at most two words (translate one to zero; any other has weight at least 4, and two such words differ in at most two positions). Pairing opposite words attains the bound.

### 3.2 Two projections suffice with chargeable reads

Choose a generator $g$ of $\mathbb F_{q^2}^\times$. Define two $\mathbb F_q$-linear involutions
\[
 R_1(v)=\bar v,\qquad R_2(v)=(g/\bar g)\bar v.
\]
Their fixed axes are $\mathbb F_q$ and $g\mathbb F_q$. Set $P_j=I+R_j$. Each is an $\mathbb F_q$-linear map of rank 1: its image lies in the corresponding fixed axis and it is not identically zero, since an involution with a proper fixed axis is neither $I$ in characteristic two nor $-I$ in odd characteristic. Each projection has $q$ fibres, or stripes, of $q$ finite points. Their kernels are distinct: in odd characteristic they are the two distinct negative eigenspaces (multiplication by $g$ sends the first to the second), and in characteristic two they are the two distinct fixed axes. Save the stripe parities of both projections with one redundant total parity removed, plus the $\infty$ bit, for **$2q$ counted bits**.

For extended affine lines at least one projection is injective on the finite line since the two kernels differ. One stripe parity and $q-1$ actual surviving bits repair any finite failed point; the infinity bit was stored directly.

For a norm circle centred at $a$, reflect via $x\mapsto a+R_j(x-a)$. Reflections preserve norm, and $P_j(R_j v)=P_j v$ ensures that the points lie in the same stripe. A stripe meets the circle in at most two points (the affine-line calculation). If a point is fixed under a reflection, its stripe is a singleton on this circle: in odd characteristic $P_j$ is injective on the fixed axis, so a second fixed point cannot share it; a second nonfixed point would come with its distinct partner. In characteristic two the fixed axis meets a given nonzero norm circle in **just one** point, because squaring is a permutation of the base field, so the same conclusion holds.

The composition $R_2R_1$ multiplies by $g/\bar g$, which generates the full norm-one subgroup, acting transitively on each norm circle (after subtracting $a$). At least one reflection has a fixed point on that circle. In odd characteristic, on the axis $\mathbb F_q$ the nonzero norms are the squares, and on $g\mathbb F_q$ they are $N(g)$ times the squares, exactly the nonsquares. In even characteristic each axis hits each nonzero norm once. Thus the binary kernel of the retained checks restricted to a failed circle is trivial: any difference supported in $F$ with zero stripe sums must be invariant under both reflections, hence be zero or the full circle; a singleton stripe rules out the full circle.

There is also a direct decoder with a probe guarantee. Draw a bipartite graph whose vertices are the two kinds of stripes meeting the circle and whose edges are its failed points (a point joins the two stripes containing it). Both projections together are injective, so the graph has no repeated edge. It is connected because the two reflection moves are transitive on points, has maximum degree two, and has a degree-one vertex by the preceding anchor argument. Hence it is a single path with $q+1$ edges. To recover the target edge, start at the nearer endpoint and propagate known parities along at most $\lceil(q+1)/2\rceil$ vertices. At each vertex use a saved stripe parity (the missing global check is derivable from the others) and **at most $q-1$ actual surviving bits in that stripe**. Do not read erased bits not yet recovered; previously recovered bits are available from the calculation. Consequently
\[
 r_{\mathrm{inv}}=(q-1)\lceil(q+1)/2\rceil
\]
side reads suffice for every query. This is about half the archive, not a $q-1$ local-read claim for norm circles.

Together with fixed-circle Fano this gives
\[
 (q+1)[1-h_2(\epsilon)]\le B_{\rm inv}(\epsilon;r)\le2q
 \quad\text{if } r\ge r_{\mathrm{inv}},\;0\le\epsilon<1/2 .
\]
A missing rectangle in projection coordinates is a useful negative control: put four points at intersections of two stripes of each kind. Their incidence vector has zero stripe sums. This proves that the code is not universal beyond the geometry; if these points are inside a supported arbitrary erasure set, one cannot recover an arbitrary target in the rectangle from these parities even with all other points given.

## 4. Uniform uncertainty: small-error memory rate

Here “uniform” refers to the support containing *every* $d$-subset; the actual error guarantee is still worst-case. For $2\le d\le k$, full surviving reads, and $0<\epsilon\le\epsilon_0<1/2$,
\[
 B_{\mathrm{all},d}(\epsilon)=
 \Theta_{\epsilon_0}\!\left(
 \min\left\{
   d\log_2(1+k/d),\quad
   d+1+\log_2\log_2 k+\log_2(1/\epsilon)
 \right\}\right).
 \tag{1}
\]
The first branch also gives the zero-error order (take $\log(1/0)=+\infty$). No dependence on $\epsilon$ is hidden in the constants except through the fixed cap $\epsilon_0$.

### 4.1 Lower bounds that still hold for restricted and adaptive reads

1. Fix one $d$-set, grant all other bits, and use iid fair unknown bits. For each of the $d$ missing cells binary Fano bounds its conditional entropy by $h_2(\epsilon)$; chain/subadditivity gives $B\ge d[1-h_2(\epsilon)]$. No joint-success condition was used.
2. Let $L=\sum_{j=0}^{\lfloor d/2\rfloor}\binom{k}{j}$. Every pair of histories in the radius-$\lfloor d/2\rfloor$ binary Hamming ball about zero differs in at most $d$ coordinates. The adversary can put those differing coordinates into a common $F$ and choose one of them as the target. In both histories the entire surviving side data agree. Hence the *unconditional* message laws have TV distance at least $1-2\epsilon$, or total common mass $\sum_m\min(P(m),P'(m))\le2\epsilon$. This is a binary-test consequence and applies even if the original decoder would probe adaptively. Quantise the $Q=2^B$ message weights by $\lfloor T P(m)\rfloor$, $T=\lceil Q/(1-2\epsilon)\rceil$: same tuple means TV at most $(1-2\epsilon)/2$, while at most $\binom{T+Q}{Q}\le[e(2+1/(1-2\epsilon))]^Q$ tuples exist. Thus $B\ge\log_2\log_2 L-O_{\epsilon_0}(1)$, giving a $\log_2\log_2 k$ term since $L\ge k+1$.
3. The **small-overlap bound** is stronger when $\epsilon$ is small. If $Q<1/(2\epsilon)$, a most likely label for each history has probability at least $1/Q>2\epsilon$. Two histories sharing that label would have common mass $>2\epsilon$, which is forbidden. Hence those $L$ histories must have distinct labels, so $Q\ge L$. For every $\epsilon>0$ this implies
\[
 B\ge\min\{\log_2 L,\log_2(1/(2\epsilon))\}.
\]
This argument prices private randomness correctly. Access to a free shared seed would make many unconditional message distributions identical even when the joint seed/message transcript goes the other way, and violates this premise. With $\epsilon=0$ every confused pair plainly must have different labels; equivalently each message fibre is a binary code of distance at least $d+1$.

The simple bounds $\log L=\Theta(d\log(1+k/d))$ follow using $\binom{k}{\lfloor d/2\rfloor}\ge(k/\lfloor d/2\rfloor)^{\lfloor d/2\rfloor}$ for the lower side and binomial entropy (or the usual volume bound) for the upper. Maximising the three lower bounds above yields the left side of (1) up to a fixed factor. For example, if the term $\log_2(1/\epsilon)$ dominates and is larger than $\log L$, the small-overlap bound supplies the first branch outright; the other cases follow since each summand is separately bounded up to the same constants.

### 4.2 Matching upper bounds with a stored seed

At zero error colour the payload-confusion graph: two histories are adjacent when their distance is from 1 to $d$. Its degree is $D=\sum_{j=1}^d\binom{k}{j}$, so $D+1$ colours suffice by greedy colouring. Given a colour and the surviving values, at most one payload agrees, which recovers the target. Thus $B\le\lceil\log_2(D+1)\rceil=O(d\log_2(1+k/d))$. This is an existence result with unrestricted computation, not an efficient decoder.

For positive error choose a random binary $t\times k$ parity-check matrix with independent uniformly random entries, where $t=d+\lceil\log_2(2/\epsilon)\rceil$. For each fixed $F$, the chance that its $d$ columns fail to have full rank is at most $(2^d-1)2^{-t}\le\epsilon/2$: any nonzero linear combination of those independent columns is uniformly distributed in $\mathbb F_2^t$. By independently sampling
\[
 J=\left\lceil \frac{\ln\binom{k}{d}+1}{2\epsilon^2}\right\rceil
\]
matrices, Hoeffding and a union bound give one public fixed roster in which each $F$ has bad-matrix fraction at most $2\epsilon$ (in fact the slack from $p\le\epsilon/2$ is greater than used here). Choose a roster index independently at sealing and retain its $\lceil\log_2 J\rceil$ bits along with the $t$ syndrome bits. After reading survivors, if $F$ has full rank solve exactly; otherwise guess the requested bit fairly. The risk is at most $\epsilon$ for every $F,x$ and late query, without a free seed. If the formula costs more than storing raw data or the zero-error scheme, choose the smaller. The roster term is $O(1+\log d+\log\log k+\log(1/\epsilon))$, proving the second branch. Both upper bounds are self-contained even if coding computations are expensive.

### 4.3 Same order at broad but not complete read budgets

If $r\ge c k$ for a fixed $c>0$, replace the whole archive by at most $\lceil k/(r+1)\rceil=O_c(1)$ fixed blocks of size at most $r+1$. Each block independently uses its full-survivor code with maximum losses $\min(d,\text{block size})$. If fewer losses occur in a block, designate extra live positions unread so the coding proof for its maximum applies; do not charge or use those extra bit values. Only one block is queried, so error does not add across blocks. The upper bounds remain of the same order (directly store small blocks or singleton losses if helpful), and all lower bounds still hold. In particular $r_{\mathrm{inv}}\asymp k/2$ allows (1) to be compared **at the same budget** with the inversive stripe decoder.

With $d=q+O(1),k=q^2+O(1)$, equations (1) and the bounds of Sections 2–3 give the memory ratio
\[
 \Theta_{\epsilon_0}\!\left(1+\min\{\log_2 q,\ \log_2(1/\epsilon)/q\}\right)
\]
for the geometric versus fully supported models, in the direction $B_{\rm all}/B_{\rm geometric}$, at broad read budgets. At a fixed positive error they have the same order; even errors of scale $2^{-Cq}$ with constant $C$ need not reveal an unbounded discrepancy. The ratio tends to infinity iff $\log_2(1/\epsilon)/q\to\infty$, and saturates at $\Theta(\log q)$ including zero error. This is an asymptotic **order**, not an exact finite crossover constant or an assertion for the $q-1$ budget.

## 5. The affine near-local budget, including a reliable finite construction

At $k=q^2,d=q,r=q-1$ take a uniformly random partition into $q$ groups of size $q$. Independently for each track draw a uniform binary column of length $t$. Save one syndrome per group. A target can read every surviving group bit with at most $q-1$ actual reads and may use only its own group. Let $Z$ be the number of **other** erased tracks sharing its group. If the target column is outside the span of the $Z$ other erased columns, then the target value is determined even if the others are not: equivalently, the restriction matrix gains rank when that column is added back. Otherwise use a fair guess.

For a fixed physical failure set and target the hypergeometric $Z$ satisfies
\[
 \mathbb E 2^Z=\sum_{a\ge0}\mathbb E {Z\choose a}\le e^\mu,\qquad
 \mu=\frac{(d-1)(q-1)}{k-1}\le1.
\]
Indeed $\mathbb E {Z\choose a}=\binom{d-1}{a}(q-1)_a/(k-1)_a\le\mu^a/a!$ with falling factorials. Independently, the conditional chance that the target column lies in a span of at most $2^Z$ vectors is at most $2^{Z-t}$. Its average is thus at most $e\,2^{-t}$. Choose $t=\lceil\log_2(2e/\epsilon)\rceil$; Hoeffding compresses the layout/column randomness to a public roster of $O(\epsilon^{-2}(d\log k+\log d))$ fixed choices that works simultaneously for every $(F,\text{target})$. Retain the actual roster index. This gives
\[
 B_{\rm all,q}(\epsilon;r=q-1)
 \le O\big(q[1+\log_2(1/\epsilon)]+\log_2 q\big)
\]
or simply $q^2$ raw bits if smaller. The overlap lower bound from Section 4 still applies. Taking $\epsilon$ fixed proves $\Theta_\epsilon(q)$ at this read budget, matching the affine-line family's order.

A high-reliability **alternative upper bound** uses a deterministic group code for up to $h$ erasures within each group. The hypergeometric moment bound gives $\Pr(Z\ge h)\le(e\mu/h)^h$; pick $h=O(E/\log(2+E))$ until $h=q$, where $E=1+\log_2(1/\epsilon)$. If $h=q$, raw group storage has no error; otherwise the same finite roster argument pays for the random partition. A group confusion colouring then costs $O(h\log_2(1+q/h))$ bits. This can improve over $O(qE)$, but neither upper bound matches the general small-error lower throughout the **small-read** regime. No experiment here purports to settle that interval.

## 6. Verification

The advance plan is **GEOMETRY_PREDICTIONS.md**. Reproduce with standard Python 3.10+ and Lean 4.19.0:

~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 geometry_audit.py > replay.json
cmp geometry_audit.json replay.json
lean -t 0 Geometry.lean
~~~

* The Python field code uses polynomial arithmetic, exhaustively verifies local replay over affine lines for its fixture payloads, and independently checks the two-stripe erasure-syndrome rank. It tests $q=2,3,4,5,7,8,11$; $q=4,8$ are genuine finite-field extensions of characteristic two. Line incidence exactly matches pair marginals for all cases. Every one of the 2,450 tested inversive blocks has full column rank on its $q+1$ erased coordinates. The checker enumerates all triples directly for $q\le8$; for $q=11$ it independently enumerates the one-/two-track counts and all rank restrictions, not three-track coverage in that file. The paper proves arbitrary field orders. It also checks the two odd/even reflection fixed-point patterns and transitivities. For the rectangle negative controls in $q=3,5$, the exact code really loses rank.
* On norm-circle path recovery the checker verifies 21,828 target predictions with an independently generated test payload per circle. At $q=11$ the greatest cost observed is 55 original-bit reads on a lost target, below the worst-case theorem's 60. This is not a measurement of computation or a claim that 55 is optimal.
* The full-survivor positive-error fixture visits all 1,820 four-erasure sets on 16 tracks and each set's rank in 256 seeded matrices. The worst set has 15 bad matrices, versus the advance cap of 32. The labels count both 9 syndrome bits and 8 seed-index bits. This specific tiny finite witness is **not** claimed to compress below the raw 16 bits.
* The local fixture uses 512 distinct-or-sampled validation sets with 11 erasures, 121 tracks, 128 layouts, and 6 syndrome bits per group. The worst target is unidentified in 14/128 layouts (advance cap: strictly below 16/128), hence at most 7/128 error with a fair-guess fallback for that panel. Each layout is identified by 7 counted bits and each costs 66 syndrome bits. The 1,252 tiny linear-system checks compare rank-based criterion and explicit solution enumeration. The held panel does not certify all 11-erasure sets. The analytical roster proof, not empirical sampling, establishes the general order.
* The epsilon-panel rows evaluate certified entropy/TV/packing inequalities and an upper formula with a deliberately conservative roster overhead; they do not materialise huge payloads or search optimal codes. For $q=127$ in the complete affine-size comparison, the analytic bracket changes from 85–151 bits at $\epsilon=2^{-4}$ to 591–1,066 bits at $\epsilon=2^{-889}$. At the latter point the affine exact upper is 253 bits.
* The standalone Lean file proves abstract orbit invariance, a transitive-reflection kernel with an anchor, XOR path decoding, and smallest-label-overlap exclusion via modal labels. All run under the included kernel log without sorry axioms. Finite-field identities, optimality, uncertainty scaling, and statistical testing are not asserted as formalised.

## 7. Prior art and scientific use

The affine and inversive designs are classical. For the latter see [Penttila, *Uniqueness of the inversive plane of order sixty-four*](https://doi.org/10.1007/s10623-022-01014-6) for the incidence parameters and [Rinaldi, *Inversive planes, Minkowski planes and regular sets of points*](https://iris.unimore.it/bitstream/11380/305975/2/InvPlMinkPlRSP2001.pdf) for original finite-geometry work using the Miquelian plane. Connections between Miquelian designs and codeword supports also predate this work; cf. [van Lint, *Generalized Quadratic-Residue Codes*](https://pure.tue.nl/ws/files/4233047/593589.pdf). The ordinary packing and greedy-volume bounds are classical [Hamming](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x) and [Gilbert](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x) tools, and the finite-roster argument is in the spirit of [Newman 1991](https://www.sciencedirect.com/science/article/pii/002001909190157D). The binary stripe graph uses standard parity-check logic. The candidate result is the combination of an explicit same-three-marginal, different-forgetting construction, counted-read/seed model, and a uniformly matched error-dependent memory order. No priority claim that designs or sphere packing have been invented here.

A physical follow-up would have to establish the *support of co-failure events*, the costs and accuracy of genuinely re-reading live tracks, and whether an adversarial or distributional risk metric is wanted. Exact support uncertainty can dominate the required archive buffer at extreme reliability. The same geometry matters less at weaker tolerances in the stated model. Neither conclusion says that arbitrary active experiments, with irreversible state changes or unbounded unknown time, can be reduced to these projections.

