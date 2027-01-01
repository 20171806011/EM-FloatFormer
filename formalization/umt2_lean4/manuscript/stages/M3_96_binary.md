## 19. Exact binary losses by splitting the tag law

The approximate transfer in §7.3 does not prove exact equality. Here we prove an exact result by using an **ensemble of partitions** instead of a single rounding of a tagged posterior. The construction enlarges the alphabets; the timing model and the budget do not change.

**Theorem Y.** Given any finite rational table and rational $d_0>0$, one can make a finite binary-loss table preserving $R_b(D)$ for **every** $b\ge1$ and every rational $d_0\le D\le1$. Consequently it preserves $R_C,R_L,R_J$ there. If the original table has transitive input symmetries by question and per-question action relabelings, so does the new table. For binary losses with growing alphabets all six classifications of §7.1, fixed-absolute-error impossibility, the individual degree spectrum, and c.e.-completeness of strict improvement over a fixed visibility length follow. For the impossibility at constant absolute error, amplify **before** the lift. With binary entries, dimensions, budget and threshold all fixed only a finite domain remains. The finiteness argument fails if either numerical input varies. Indeed a single noncomputable rate supplies an undecidable rational cut by bisection. Also the interval construction in §16.6 gives after one lift a line $A-BD$ on any prescribed nondegenerate closed interior interval with noncomputable $A$ and rational $B>0$. At a rational threshold strictly between the endpoint values, deciding the strict comparison for variable rational budget would locate $(A-r)/B$ by bisection.

### 19.1 A balanced partition coupling

Write $K$ for a common denominator of the **excess** losses, $S\ge1$ for an integer. Let $t=2^{(K+1)(S+2)}$, $L=t^2$, $N=K L$. A balanced map $f:[N]\to\mathbb Z/K$ has all fibers of size $L$. Given any law $p$ on $[N]$, one can draw a uniform balanced map $f$, an independent uniform residue $j$, and a tag $u$ of law $p$ such that
\[
                 \Pr(f(u)\ne j)\le \mathrm{KL}(p\Vert U_N)/S .
 \tag{19.1}
\]
Independence is asserted between $f$ and $j$, **not** between either one and $u$.

Take the bipartite coupling problem with left atoms the tags, right atoms the pairs $(f,j)$ of the prescribed uniform law, and an allowed edge when $f(u)=j$. The least possible mass on forbidden edges equals
\[
 \max_{C\subseteq[N]}
  \left(p(C)-1+\frac{\binom{N-|C|}{L}}{\binom NL}\right).
 \tag{19.2}
\]
Indeed the fraction in the formula is the probability that the uniformly sampled fiber misses $C$. For a direct proof maximize the mass of a partial transport along allowed edges, with both margins bounded by their demands. If unmet, start at unsaturated left atoms and follow all allowed forward edges and positive-flow reverse edges. No unsaturated right atom is reached, else augment along a finite simple path. For the reached left set all its neighbors are saturated, with no flow to them from outside that set. Its excess over the neighbor mass is therefore exactly the untransported mass. Complete the residual margins arbitrarily. Every coupling has at least that discrepancy on forbidden edges by summing over the set. This uses compactness, so also applies to irrational weights.

For a positive discrepancy write $x=|C|/N$, $y=1-x$, so $0<x<1$. The displayed fraction is at most $y^L$ by sampling without replacement. Write $D_p=\mathrm{KL}(p\Vert U_N)$. Grouping into $C$ and its complement gives both $D_p\ge p(C)\log(1/x)-1$ and $D_p\ge2(p(C)-x)^2$ by §4.1.
* If $x<1/t$, then $p(C)>1-y^L\ge Lx/(1+Lx)\ge1/(K+1)$. Thus $D_p>S$ and even a unit discrepancy is covered.
* If $x\ge1/t$, then $y^{L-2}\le2^{1-t}$ since $(1-1/t)^t\le1/2$ and $L-2\ge t(t-1)$. Hence $p(C)-x>y-y^L\ge y/2$ and the discrepancy is at most $y^L\le2^{2-t}D_p\le D_p/S$.

This proves (19.1). The case $K=1$ is also immediate. Any smaller balanced size satisfying (19.1) can replace this deliberately coarse choice.

**Sharp size test.** In fact for positive integers $K,L,S$ the estimate (19.1) holds for all $p$ **if and only if**
\[
                       (N+2^S-1)^K\le 2^S N^K,\qquad N=KL. \tag{19.2a}
\]
This is sharp for this coupling, not for all conceivable lifts. Let $\beta_m$ denote the neighbor mass of a set $C$ of $m$ tags. The supremum over $p$ of $S p(C)-\mathrm{KL}(p\Vert U_N)$ is $\log(1+(2^S-1)m/N)$, by subtracting the divergence to the law proportional to $2^{S1_C}$. Thus by (19.2) this logarithm must be at most $S\beta_m$ for each $m$. At $m=1$, $\beta_1=1/K$ gives (19.2a). This also suffices. Exclude the trivial case $K=1$ and the automatic inequalities for $N-m<L$. With $y=1-m/N$, $c=1-2^{-S}$ the condition is
\[
 \prod_{j=0}^{L-1}\frac{Ny-j}{N-j}\le \frac{-\ln(1-cy)}{S\ln2}.
\]
As a function of $u=\ln y$ on $Ne^u>L-1,\ u\le0$, the logarithm of the left side is concave: each numerator contributes second derivative $-jNe^u/(Ne^u-j)^2$. The logarithm of the right side is convex: with $v=ce^u$, $w=-\ln(1-v)$ its second derivative is $v(w-v)/((1-v)^2 w^2)\ge0$. Their difference (right minus left) is convex and zero at zero. Nonnegativity at $\ln(1-1/N)$ implies it everywhere further left by the secant inequality. This proves the test. One may always use $L=2^S$, since $K\ln(1+(1-2^{-S})/K)\le1-2^{-S}\le S\ln2$.

### 19.2 An upper vector can be pulled back exactly at finite slopes

Write the old normalized prices as $k_{xqa}/K$. The new input is $(x,u)$ with tag $u\in[N]$, a question is $(q,f)$ with a balanced map as above, and an action is $(a,z)$ with shift $z\in\mathbb Z/K$. Use binary price
\[
             [(f(u)+z)\bmod K< k_{xqa}].
\]
This time the map does not even need to depend on $x$. The row minima remain zero. Uniform shifting simulates every old action exactly and ignores the tag. Therefore every base upper vector lifts unchanged to the new alphabet. Symmetries also lift, with arbitrary tag permutations relabeling the maps.

Let $l'(x,u)$ be an upper vector for $b$ new letters, now using $x,u$ for **words**. Fix $0<s\le S$. We claim the vector
\[
         l_s(x)=-s^{-1}\log E_{u\sim U_N^{\,b}}2^{-s l'(x,u)}
 \tag{19.3}
\]
is an old upper vector. Take the kernel $p_x(u)$ proportional, for each $x$, to $2^{-s l'(x,u)}$. By Gibbs equality
\[
        l_s(x)=E_{p_x} l'(x,u)+s^{-1}\mathrm{KL}(p_x\Vert U_N^{\,b}).
\]
It suffices by (1.3) to test any old posterior $\nu$ on $x$. For each coordinate choose an old question $q_i$ attaining $g(\nu_i)$. Generate the following law:

1. Draw $x$ from $\nu$. At step $i$ use the actual conditional distribution of $u_i$ in $p_x$ given $u^{i-1}$, with the **entire** word $x$ fixed. Couple it by (19.1) to $(f_i,j_i)$. Use fresh draws with the conditional kernel chosen for that history.
2. Consequently given $x$ the tags have exactly law $p_x$. Also the whole list $(f_i,j_i)_{i=1}^b$ has the independent uniform product law given $x$, since this is its prescribed stepwise marginal for every history. In particular **given all the maps** the old posterior is still $\nu$, and each $j_i$ is uniform independent of $x$. The expected number of misses, averaged over all maps, is at most $E_\nu\mathrm{KL}(p_x\Vert U_N^{\,b})/S$ by the chain rule. No conditioning on absence of misses is used.

For each list of maps use the distorted posterior on tagged words conditioned on just that list, with question string $(q_i,f_i)_i$. Replacing $f_i(u_i)$ in the binary price by $j_i$ changes its expectation by at most the conditional miss probability **for every action**, regardless of how the action uses the list. After replacement its expectation is exactly the old expected price of $a$, by the independence just proved. Thus the conditional Bayes minimum is at least $g(\nu_i)$ minus that miss probability. Apply (1.3) to $l'$ for every conditional posterior and average. The result is
\[
             \sum_i g(\nu_i)
       \le E_\nu E_{p_x}l'+S^{-1}E_\nu\mathrm{KL}(p_x\Vert U_N^{\,b})
       \le E_\nu l_s .
\]
This proves the claim. Revealing the entire map list in this argument is essential: it permits the joint decoder to see **future** questions, without giving it the auxiliary residues or the original inputs.

For any old minimizing prior in $V_b(s)$ use that prior times independent uniform tags. Equation (19.3) bounds every new moment by the old optimum, so $V'_b(s)\le V_b(s)$. The reverse follows by pushing any new prior to the old one and using lifted old vectors. We have equality on $0\le s\le S$ including the trivial zero slope. At **all** slopes the lifting gives $V'_b(s)\ge V_b(s)$, hence $C'_b(s)\le C_b(s)$. Choose $S\ge (\log |X|)/d_0$ by an integer bit-length bound. The old optimum lies in the equality interval by (8.1); a possibly larger new slope range cannot help. Thus $R'_b(D)=R_b(D)$ throughout the claimed budget interval. This proves Theorem Y via (8.2). No analogous equality of finite label counts has been assumed. $\square$

Two cautions illustrate what is, and is not, preserved.

* In (19.3) it does not suffice to take just **one unsplit posterior** and claim $g'\ge g-\mathrm{KL}/S$. Consider two old inputs, one question charging $1/2$ just on the chosen endpoint, with uniform old law and conditional tag law $(35,31,31,31)/128$ on each input. Here $K=2,N=4,S=3$ passes (19.2a). All balanced cuts give masses $62/128,66/128$, so $g'=31/128$, versus $g=32/128$. Yet $\mathrm{KL}/3<1/128$ by $35^{35}31^{93}<2^3 32^{128}$. This law can even arise as a conditional tilt: $l'(x,u)=1/4+\log(p_0/p_u)/3$ for these tag probabilities dominates the uniform mixed strategy and is in the box.
* The **positive** lower cutoff matters. On that same old two-input table the zero-loss rate is one. In any finite shift lift all $N$ tags at input zero together with a single tag at input one have a common zero strategy: charge input one with a shift missing that tag. The transitive cover then gives rate at most $\log(2N/(N+1))<1$. By (9.1) the old rate tends to one as $D$ decreases to zero. No such fixed finite choice works at all arbitrarily small positive budgets.

### 19.3 A fully expanded finite example

For $K=2,N=8,L=4$ one can take $S=4$ in (19.1). For set sizes 1 through 4 the neighbor masses in (19.2) are $1/2,11/14,13/14,69/70$; each exceeds $|C|/8$ by at least $3/8$. Larger sets have all neighbors. If the positive discrepancy is $z$, the binary divergence estimate with its actual second derivative gives
\[
 D_p\ge(2/\ln 2)(z+3/8)^2\ge (3/\ln 2)z > 4z,
\]
using $\ln2<7/10$. Consider three letters and one pair question per unordered pair. Give both endpoints price one on $01,12$, and price $1/2$ on $02$, with the two alternative actions as in §11.4. Then $D=2/5$ is positive and below $d_*=1/2$. Since $3^5<2^8$, slope four suffices. The lift has 24 inputs and four actions; complementary maps are equivalent by a shift, so just $\binom84/2=35$ maps per pair are needed. The proof can still sample all 70 and translate the action on a removed question. The resulting $24\times105\times4$ binary table is supplied in full. The proof identifies its whole information sequence with the three-letter one; no unknown limiting value is used as certificate.

### 19.4 A sharp action boundary for universal additivity with binary loss

With one or two actions binary losses always give $R_J=R_C$ by §9.1 (one action has zero excess). **Three actions already suffice for strict inequality.** We give a finite construction, not an assertion of undecidability at three actions.

We need a **transitive** graph isomorphic to its complement and having small independent sets. Use the additive space $G=\mathbb F_5^{64}$, $n=5^{64}$, so $2^{148}<n<2^{149}$. Independently for each one-dimensional subspace choose one of its two antipodal pairs of nonzero elements uniformly, and join vertices whose difference is chosen. Translations preserve the graph, and multiplication by two interchanges edges and nonedges.

With positive probability the independence number is less than $2^{26}$. Indeed any set of at least that size contains $r=310$ points with all unordered pair differences in distinct one-dimensional subspaces. Select greedily. After $j<r$ choices exclude those points, the translates through each of them of all previous difference directions (four nonzero multiples each), and every affine line through two chosen points. The last exclusion prevents two new differences being parallel to each other. At most $j+(4j+5)\binom j2<2^{26}$ points are excluded. Each such $r$-tuple is independent with probability $2^{-\binom r2}$, and $n^r<2^{149r}<2^{\binom r2}$. The union bound proves existence. Use the first successful choice in lexicographic order; this is a finite recipe, not an efficient search. Consequently the fractional chromatic number $t$ is greater than $2^{122}$ by uniform vertex weights.

Take $b=114,C=3b,H=8b,L=4b,T=2^C+1$, and mark each vertex with $T$ copies. Use pair questions on each pair of distinct inputs:
* For adjacent groups use one question of prices $(H,H)$.
* For nonadjacent groups and for distinct marks within one group use questions of prices $(H,L)$ in both orientations.

Each of two actions charges just its own endpoint. Normalize by $H$, with budget $D=C/H=3/8$. Two positions require at most $n$ labels: send $i_2-2i_1$ in $G$, ignoring the marks. For any posterior in one fiber, corresponding group masses agree and adjacency flips. Write the sorted masses as $p_1\ge p_2\ge p_3\ge\cdots$. A high-high pair costs at most $Hp_2$. If both coordinate maximizers are high-high, the two group pairs are different, so the sum is bounded by $H(p_2+p_3)\le2H/3<2C$. An asymmetric cross-group question costs at most $\min(Hp_2,Lp_1)$, in particular at most $HL/(H+L)=8b/3<C$. Together with a high-high pair it costs at most $Hp_2+Lp_1\le (H+L)/2=2C$. A within-group question costs at most $(8b/3)p_1$ and the same joint bound follows. Thus $R_J\le(\log n)/2<149/2$ by (1.2).

For the causal lower bound apply the argument of §11.4 with these constants. To spell out the dependence, put $u_i$ equal to the least loss on a mark of group $i$ in a one-letter upper vector, $a_i=(u_i-C)_+$ and $m_*=8b/3$. An edge forces $a_i+a_j\ge2b$. If $u_i=m_*-y<m_*$ then every other mark has loss at least $m_*+2y$ by charging the minimizer $L$. Hence at raw slope one the within-group average of $2^{C-l}$ is at most $2^{b/3}2^{-a_i}$ by $2^y+(T-1)2^{-y}\le T$ for $0\le y\le C$. For $u_i\ge m_*$ the same bound is immediate. By (9.3) on the group graph with uniform weights, the mean of $2^{-a_i}$ is at most $2^{-b}$ because $t-1>2^b$. Consequently $R_C\ge b-b/3=76>149/2$.

The normalized prices are just $0,1/2,1$. Lift them by Theorem Y. A price-one support needs **only one** copy of its action; all shifts are identical there and elsewhere on that column. A price-$1/2$ support needs two shifts. No question has two low endpoints. Thus each question has at most three distinct actions, and may be padded to three by duplication. To duplicate equivariantly on a high-high question, orient the group difference by a fixed representative of its antipodal pair and duplicate the first endpoint action. The rule is invariant under translations. The lifted binary table retains the strict separation and transitivity. Together with Theorem G this is a sharp **number-of-actions** boundary for universal additivity in the binary class. The proof does not say three actions suffice for any of the undecidability reductions.

### 19.5 A direct $100\times30\times3$ binary witness with an exact causal value

There is a much smaller proof of the **action count** assertion independent of the lift. The two examples serve different purposes: §19.4 also restricts the old, pre-lift endpoint prices. Here every question has three distinct columns. Put $D=1/3$ and $X=(\mathbb Z/5)\times(\mathbb Z/20)$ with letters $(i,u)$, and take answers modulo three. For each edge $i,i+1$ there are six questions:

* $E_i$ charges one on group $i$, on group $i+1$, or on their union, respectively for actions $0,1,2$.
* For $r=0,2,4,6,8$ a mark question charges one only for answer $f(u-r)$ on group $i$ or $f(u-r-1)$ on group $i+1$. Here $f=0$ on $0,10$, $f=-1$ on $1,\ldots,9$ and $f=1$ on $11,\ldots,19$. All unspecified charges are zero.

The table is transitive. Translate groups, or translate marks by two with the same shift of $r$ and a sign change of the answer when reducing modulo ten. Reflection $(i,u)\mapsto(-i,1-u)$ takes edge $i$ to $-i-1$, interchanges the two endpoint columns and takes the mark center to $-r$ with answer negation (one more negation if reducing by ten). This uses $f(u+10)=f(-u)=-f(u)$. Reflection interchanges mark parities. Each group sees cuts centered at all residues modulo ten, outgoing even and incoming odd. Any three distinct marks are separated by one cut: for an antipodal pair center at the third, otherwise center at a mark whose two incident cyclic gaps are both below ten. Such a mark exists because at most one of the three gaps can exceed ten.

Write $z=2^{s/3}$ and $S_b(z)=z^b V_b(s)$, so (8.1) maximizes $-(\log S_b)/b$ per symbol. By symmetry the uniform prior minimizes the game. We first compute the one-letter answer. Two attainable upper vectors give lower bounds
\[
 S_1(z)\ge \max(A(z),B(z)),\qquad
 A(z)=(2+3/z)/5,\qquad B(z)=(4z+96/z^2)/100.
\]
Use losses $1/3$ on two nonadjacent groups and $2/3$ elsewhere, mixing edge actions according to the caps and using uniform mark answers. Alternatively protect two marks in each of these two groups for zero, paying at most one elsewhere: every question meets at most one chosen group and a mark answer can avoid two charges. Since $100z^2(B-A)=(z-1)(4z^2-36z-96)$, the lower envelope bound on $S_1$ is minimized at $z_*=(9+\sqrt{177})/2\in(111/10,45/4)$, where $A=B$. Indeed $A$ decreases and $B$ increases from $111/10$ onward.

Here is the matching upper bound at $z=z_*$. Let $u_i$ be the least entry of a clipped upper vector in group $i$. The edge questions force $u_i+u_{i+1}\ge1$, and in each group the three smallest entries sum to at least one by separation. For minimum $v$ the sum in the group of $z^{1-3l}$ is at most $20z^{1-3v}$ if $v\ge1/3$, and otherwise at most
\[
 \max\{2z^{1-3v}+18z^{-2+6v},\ z^{1-3v}+19z^{-1/2+3v/2}\}.
\]
In fact, for second smallest entry $w$, the others are at least $\max(w,1-v-w)$. The resulting bound is convex on $v\le w\le(1-v)/2$ and decreases thereafter. Hence the displayed endpoint bound. It is convex on each side of the breakpoint in $v$.

Split the boxed five-cycle polytope at the five planes $u_i=1/3$. At any vertex of any piece either all entries are halves, or all are from $0,1/3,2/3,1$: along tight edges propagate complements of coordinate bounds. A component without such a bound permits two opposite alternating perturbations unless it is the whole odd cycle. Convexity reduces the maximum to these vertices. All halves give $1/\sqrt z<2/5$. For the four indicated entries the upper sums in order are
\[
                2z+18/z^2,\quad20,\quad20/z,\quad20/z^2 .
\]
At zero the first option wins by $(z^{3/2}-1)(z^{3/2}-18)>0$, and the sums are decreasing since $2z>20$. The groups with minimum $0$ or $1/3$ form an independent set that can be extended to two by lowering more nonadjacent entries to $1/3$. For a bound on the sum put the remaining entries at their least allowed values, one next to a zero and $2/3$ otherwise. Equal cheap entries give $A$ or $B$ after averaging. One of each gives $C=(2z+20+20/z+58/z^2)/100$, with $100(A+B-2C)=20/z-20/z^2>0$. This proves $S_1(z_*)=A(z_*)$; no sufficiency assumption about the triple constraints was used.

Finally average the five exponential-game columns of §8.2 uniformly (equivalently, average the exponentials **after** evaluating each joint strategy's losses, as in §9.1, rather than averaging raw losses before exponentiating), each favoring one fiber $i_2=2i_1+k$. Pull back both pairs of groups to the first coordinate on the fiber. They intersect in at most one group because an edge pulls back to a nonedge for the second pair. Use uniform answers on mark questions. For an edge question put probability $1/3$ on the endpoint action charging the common group if present, $2/3$ on the other; in the disjoint case choose either ordering. The total expected charge is at most $2/3$ on the fiber and at most $4/3$ everywhere. Every word lies on one favored fiber, hence
\[
             S_2(z)\ge \max\{(1+4/z^2)/5,\ B(z)^2\}.
\]
Up to $45/4$ use the decreasing first term, subsequently the increasing second. At $45/4$ the first exceeds $(84/185)^2$ by $2161/13861125$ and $B$ exceeds $84/185$ by $8819/2497500$. Since $A(z_*)<A(111/10)=84/185$,
\[
       R_J\le R_2/2<\log(185/84)<R_C=\log\frac{5z_*}{2z_*+3}.
\]
Counting only five labels and ignoring the off-fiber charges would **not** prove this separation. We do not claim a smallest binary input alphabet or an exact joint limit for this example.

### 19.6 The same one-letter curve with fifty inputs and only two prices

This section sharpens the small-size and positive-control results. It needs no outside theorem, and can be checked without generating a large score. There is a $50\times18\times2$ table with **exactly** the same one-letter information curve as the $100\times30\times3$ table above. It has the same strict separation chain at $D=1/3$ (and across the verified widening interval $17/1000\le D<28/75$ below). Its two positive prices are $1/2$ and $1$. Replacing $1/2$ by $1$ makes it additive with **positive** rate at that very budget, without changing any zero.

Use the five groups of §19.5. In each group the ten marks are the two-element subsets of $\{0,1,2,3,4\}$. Keep the five edge questions, now with just the first two actions. Add thirteen **mark** questions, each specified by a list of one or two incidents $(i,j)$ on distinct groups. In group $i$ charge one on answer zero only if $j$ belongs to the mark; if $j$ does not belong, charge $1/2$ on answer one only. Unlisted groups are free. Use two questions across every edge $i,i+1$, pairing bit $j$ at $i$ with $j+2$ at $i+1$ for $j=0,1$. Pair the remaining bit 4 on groups $0,1$ and on $2,3$ and take it alone on group 4. Thus a question touches at most two adjacent groups. The directed incidences of two different marks separate in **both** directions, since they are different sets of equal size.

The edge inequalities on group minima $v_i$ are unchanged. Within a group, if the minimum is $v$ then any other entry $w$ has $v+2w\ge1$ and $2v+w\ge1$ by testing the two orientations of the charges. Indeed solving the mixing intervals gives $v+w/(1/2)\ge1$ when the minimizing mark is charged one, and the reverse condition for the opposite orientation. Hence for $0\le v\le1/3$ the group sum of $z^{1-3l}$ is at most
\[
                z^{1-3v}+9z^{-2+6v},
\]
and above $1/3$ it is at most $10 z^{1-3v}$. The first bound is convex, even though it need not be decreasing. At $v=0$ it gives $z+9/z^2$.

In fact **for both tables**, throughout $z\ge1$,
\[
                  S_1(z)=\max\{z^{-1/2},A(z),B(z)\}. \tag{19.4}
\]
For the lower bounds use the constant $1/2$ strategy and the two mixtures of §19.5, protecting just **one** mark in each chosen group for the zero-price branch in the new table. At a mark question a chosen mark can be protected because the two chosen groups are nonadjacent. An unprotected mark in the same chosen group pays at most one. For the $A$ branch use probabilities $1/3,2/3$ on the two mark answers; the cost is exactly $1/3$ in each incident group. Choose the nonadjacent pair uniformly, and protected marks uniformly. This equalizes the row bounds, whether or not the table is transitive. In the $B$ calculation the protected fraction is $2/50=4/100$.

For the upper bound use the uniform prior and the same split polytope as in §19.5. Splitting the boxed five-cycle polytope at $u_i=1/3$ produces **92 distinct split vertices** (the all-half vertex $(1/2)^5$ together with 91 vertices in $\{0,1/3,2/3,1\}^5$); in `check_two_prices.py`, enumerating the integral sixths/thirds-grid tuples $a\in\{0,1,2,3\}^5$ with $a_i+a_{i-1}\ge3$ and every compatible nonadjacent cheap-pair extension yields **197 feasible LP grid candidates** (distinct from the 92 polytope vertices). The group sum **divided by group size** at minima $1/3,2/3,1$ is bounded by $1,1/z,1/z^2$ in both cases. At zero the new bound is $b_0=(2z+18/z^2)/20$; in the binary case the other possible bound is $(z+19/\sqrt z)/20$. If this second number exceeds one then $z^{3/2}>18$: on $1\le z\le9$ convexity bounds it by its endpoint maximum one. For $z^{3/2}\ge18$ it is at most $b_0$ by §19.5. Thus $\max(1,b_0)$ works for both. If $b_0<1$, replace all zero minima in the bound by $1/3$, which relaxes the edge inequalities and does not decrease the assigned bound. Otherwise keep the zero option. As before the cheap groups can be extended to an independent pair: a newly cheap group is nonadjacent to the old cheap groups and its other neighbors have minima at least $2/3$. The remaining maxima are the all-half case, the two equal cheap choices, and the mixed choice bounded by $(A+B)/2$. This proves (19.4), hence equality of the whole one-letter curves $R_1(D)$ by (8.1)–(8.2), also in the zero-budget limit. It does **not** assert equality of the two different-dimensional feasible polytopes or of their *joint* limits.

For the two-site upper code in the new table follow the fiber decoder of §19.5. Use $1/3,2/3$ on mark questions. Their supports are subsets of edges, so the same intersection proof applies. Averaging the five exponential-game columns as in §19.5 and applying the same rational comparison at $45/4$ gives the full strict inequality at $D=1/3$. In fact both tables satisfy $R_J\le R_2/2<R_C$ across the verified widening interval $17/1000\le D<28/75$ (a sufficient interval, not a claimed maximal one). Indeed for $z\ge1$ the one-site objective $(1-3D)\log z-\log S_1(z)$ is concave in $\log z$, since each branch of $\log S_1$ is affine or a log-sum-exponential. At $z=11$ the active branch is $A$ and its $\log z$-derivative is $1-3D+3/25>0$ for $D<28/75$; at $u=279/25$ the active branch is $B$ and its $\log z$-derivative is $3(24/(u^3+24)-D)<0$ for $D\ge17/1000$. Thus every maximizer lies in $(11,279/25)$, where $A>z^{-1/2}$, $F>A^2$, and $F>B^2$ (since $F$ decreases and $B$ increases, with $F(u)>B(u)^2$), so $S_2>S_1^2$ at every one-site maximizer while $S_2\ge S_1^2$ everywhere, making the optimized (8.1) comparison strict. For the one-price control the conflict graph has complete groups joined on cycle edges. Its fractional chromatic number is 25: independent sets have size at most two, and uniformly choosing one mark in each of two nonadjacent groups attains coverage $1/25$. The control therefore has $R_J=R_C=\tfrac13\log 24$ by (9.1).

**Restricted minimality.** Here is an exact size statement about the two explicit moment bounds, not a global exclusion of smaller examples. In this five-group construction let $m$ be the number of marks, with one protected mark per chosen group; with the binary version take two. Put $p=1,2$, respectively. The protected branch is $B_{m,p}=(2pz+(5m-2p)/z^2)/(5m)$. The fiber bound $F=(1+4/z^2)/5$ exceeds $A^2$ only for $z>11$ by factoring $(z-1)(z-11)$. At 11, $B_{m,p}<A$ requires $27m>266p$, from
\[
       5m z^2(B_{m,p}-A)=(z-1)(2pz^2+(2p-2m)z+2p-5m).
\]
If $m\le9$ for $p=1$ or $m\le19$ for $p=2$, then $B_{m,p}$ is increasing for $z\ge11$ and $F$ decreases. Thus $F$ never exceeds both $A^2$ and $B_{m,p}^2$. The first possible integer sizes, 10 and 20, actually work. Finally, in the two-price scheme each mark question has one of two orientations on **every** mark of each incident group. To separate all ordered pairs, the ten incidence strings in that group must be pairwise incomparable in coordinate order. Four bits permit at most six: identify strings with subsets, choose a uniformly random ordering of the bits, and count the chance that a given set is an initial segment. For a set of size $d$ this is $1/\binom4d\ge1/6$, and at most one incomparable set can occur per ordering. Shorter strings can be padded. Five bits are therefore necessary per group. At most two groups share a mark question, so the thirteen additional questions are also minimal under these design constraints.
