# Specialist referee report W — one finite test, one c.e. degree

**Objects frozen for this review.** §13, lines 1–100 of the submitted draft, SHA-256 `12B75EC35742815934C0A471D08FE41DFECB1CD060F4FAF5F1D774637A2D2ECD`; §2 of `stages/M2_10_source.md`, SHA-256 `E13874D8932A6501CAEBBB9C52E391521B3FAAD72175FBA5E262D384A38722BE`. The references below are to those snapshots, not a later renumbering. This is an independent audit of W and its immediate corollaries, not of the risk-table embedding or of the proof of the imported compression theorem.

**Verdict.** W survives. The source citation at §13 line 13 must mean **the constant-gap derivation in §2.1 with $\lambda=1/2$**, not merely the displayed variable-gap statement S. This is a dependency clarification supported by the existing §2, not an assumption of gap amplification. In particular the signed reward is not sound merely because every NO test has some positive gap. I find no remaining counterexample. In fact the construction never attains its supremum in any finite model, even for computable $A$. The same degrees, with the same nonattainment bound, occur for Boolean tests on just two unrestricted permutations. These strengthenings are proved below.

## 1. Source, statement and effective uniformity (lines 1–16)

* **1–9.** A model is a nonempty finite set $X$ with the uniform probability $\mu$ and arbitrary permutations. The score is a mean, not a minimum over roots, and the value is a supremum, not an attained maximum. The construction must be a computable map on indices of enumerators, not a procedure with access to $A$. No upper bound on the size of near-optimizing models is required. These distinctions are all respected.
* **§2 lines 3–20.** I checked the interface in [Bowen–Chapman–Vidick, Theorem 2.31](https://arxiv.org/pdf/2501.00173#page=20), [Definitions 2.18–2.21](https://arxiv.org/pdf/2501.00173#page=15) and [Definition 2.27](https://arxiv.org/pdf/2501.00173#page=18). The NO bound there is even strict; YES supplies the commuting-along-edges signed permutation structure, not simply value one in the limit. The bounded random sampler can be expanded over its branching tree and the decision predicate tabulated. The use here is of that external theorem, **not** of an independent proof of it.
* **Check of the constant.** At a passing vertex the vectors of bit choices on an edge, including $J$, act on its orbit by binary translations: rule 1 enforces every basis translation at every displayed point. Two vectors give the same point exactly when their difference belongs to the root stabilizer. A joint sign vector occurs precisely when trivial on this stabilizer (define the corresponding character on the quotient). Antisymmetry demands sign $-1$ at $J$. Thus rule 2 eliminates exactly the losing sign vectors, including on diagonal edges where a variable is shared. Conversely the perfect signed strategy lifts faithfully to permutations of signed pairs: images of signed basis differences determine both endpoints. A losing character on even one orbit in the support would have positive normalized rank and spoil perfection.
* For soundness, let $G_0$ be passing roots and $Y$ the points in two-cycles of $J$. If $G_0$ is nonempty then $G_0\subset Y$. Repair each question on $Y$ once, independently of the sampled edge: retain all its good full question orbits, use identity bits elsewhere and leave $J$ unchanged. Every edge orbit through a passing root lies inside both retained sets. Their union for that edge has at least $|G_0|$ points, and its antisymmetric space has at least $|G_0|/2$ dimensions out of $|Y|/2$. Both endpoint measurements reduce this space and win there. On the complement joint trace probabilities are nonnegative by $\mathrm{Tr}(PQ)=\mathrm{Tr}(PQP)\ge0$. This one repaired strategy therefore scores at least $|G_0|/|Y|\ge|G_0|/|X|$. The empty case is trivial. This justifies exactly the $1/2$ threshold without appealing to independence of repeated trials.
* **13–16.** Generate code for a machine halting on seeing $i$ (loop if the enumerator finishes without it). Generate its test, not its halting answer. A bound $v\le1-\lambda_i$ alone would give normalized signed reward bounded only by $1-2\lambda_i$, which could be positive. The above constant version gives zero or less as needed. The countable conjunction theorem H and the risk-rate classifications are not used.

## 2. The three-letter encoding (lines 18–30)

* **18–23.** Pad to $m=m_i\ge1$. A sufficiently large multiple of the product of earlier periods works for $d=d_i$, and $L_i$ may be one more than the stated lower bound. All cross differences are $d((m+1)(t+1)-j)$, hence at least $2d$ and strictly below $L_i$. Equality forces the same $j$ by reduction modulo $m+1$ and then the same $t$. Consequently there is no extra cyclic collision.
* **23–28.** On any finite triple the substitutions are actual permutations, and inverse letters stand for inverses of the whole products. The original test evaluated on this same domain has exactly the substituted score. This proves the NO implication without any relation among the three letters.
* **30.** With composition rightmost first, $s^{-h_j}bs^{h_j}$ acts at slot $z$ using $b$ at $z+h_j$. Both it and $a$ preserve slots, so their commutator is trivial except at common support, contained in the single slot $p_j$. Write $A=(g,1)$ on the layers there, and $B$ for the layer swap coupled to the reversing involution $\rho$ of $g$. Then $BA^{-1}B^{-1}=(1,\rho g^{-1}\rho^{-1})=(1,g)$; hence $[A,B]=(g,g)$. Negation of the index on each cycle works even for one- and two-cycles. Moving this commutator around the slots covers each point once. The reversal is necessary in general: a bare swap would yield $(g,g^{-1})$.
* On this factor a later offset is $0\bmod L_i$, and an earlier one is in $(0,d_i)$; neither can coincide modulo $L_i$ with a cross difference. Product actions therefore realize each selected test exactly on its own coordinate and trivially on every foreign coordinate, **on every root**. No conditional root distribution is involved. The empty list needs only the singleton. The construction on one factor actually works for arbitrary actions, not just perfect ones.

## 3. Locality, machine and activation (lines 32–53)

* **34–36.** Assign a total default interpretation to any illegal encoding and mark it failed. Thus $p$ is defined everywhere with indegree at most $k$, including on failed roots. Invariance of $c,L,D$ under signed common letters is needed; invariance of work bits is not imposed and could be false. A color at $w x$ is read by conjugating its color permutation by $w$. Equality $u x=v x$ is the fix bit of $v^{-1}u$. The finitely many choices of child and command are disjoint finite case splits; $p$ is not another primitive operation.
* **37–42.** A simulated tape needs two finite-base integer stacks and a finite-control current symbol. Store explicit blanks as positive digits. For a push decrement the source to zero, incrementing scratch by the fixed base per unit, then add the digit and transfer back. Pop by counting decrements modulo the base and incrementing scratch on each full group, retaining the remainder in the state; test emptiness first. These are finite loops of the stated unit updates, with no underflow. Reading an unbounded counter as a *single* fixed-point test would be unreliable without the auxiliary clock; its justification is below. Program control uses only its state and counter zero tests, never computed clause truth or activation. At each fixed $i$, all previous compilations and finite expansions terminate even if none of the waiting machines halt. A simulation thus computes $t_i,j_i,\ell_i$ without querying membership.
* **43–51.** For $w=g_m\cdots g_1$, emit LEFT in the order $g_1,\ldots,g_m$ after RESET. An empty word uses no LEFTs. Initialization at BEGIN and all updates take effect at the successor, while OR and REWARD inspect the current bits. A false constant can use one empty clause (clear then AND), a true constant none. Idle steps hold work values while allowing the counter program to proceed. The in-progress flag enforces $D(x_l)=D(x_{l+1})$ for $t_i\le l<j_i$, including the transition into the reward and excluding the one out. Thus different intervals can choose independently even for $t_{i+1}=j_i+1$. The delay includes the lengths of **all expanded signed walks with multiplicities**. A finite loop adds the required padding.
* **53.** All checks are finite truth tables in fix bits. In witnesses, fresh color letters act by identity for true and flip for false on a single independent spare bit. There is no claim that an arbitrary coloring is realizable on an unchanged finite set. The number of register letters and the penalty are computable from the finished finite program; there is no circular dependence on the value.

## 4. Discounted mass and the transport argument (lines 55–79)

**57–61, decomposition.** Put $q(x)=\sum_u [h_u x\notin L]$. Its mean is $k\mu(L^c)$, and $q=1$ off $B$. Thus
\[
 k\mu(L^c)=1-\beta+\int_B q\,d\mu,\qquad
 |\mu(L)-(1-1/k)|\le\beta .
\]
The positive operator $T$ has norm at most $1/k$ in total variation. Each point receives at most $k$ good arrows, all to nonleaves, so $T\mu\le\mu|_{L^c}$. The nonnegative measure $e=\mu-d_0-T\mu$ has mass $k^{-1}\int_B q\,d\mu\le\beta$. Iteration gives the exact identity
\[
 \mu=\sum_{l\ge0}d_l+\sum_{l\ge0}T^l e,\qquad
 \Big\|\sum_l T^l e\Big\|\le \frac{\beta}{1-1/k}.
\]
This proves domination, not disjointness of path images. Explicitly $d_l$ counts leaves with good sources at times $0,\ldots,l-1$, evaluated at $x_l$, with weight $k^{-l}\mu(x_0)$. The endpoint need not be good. The mass lost to a first bad source at $l$ and a positive extension of length $m$ is at most $k^{-m}d_l(B)$; summing gives $\beta/(k-1)$.

**63–68, all lengths at once.** The exceptional set $B_m$ is a union of preimages $(wR)^{-1}B$, $R$ a register or identity and $w$ of length at most $m$ in eight signed letters. Pad with identity to length $m$, obtaining $\mu(B_m)\le r9^m\beta$. If the first obstruction for length $j$ is at $l$, then every earlier source is good since $B\subseteq B_{j-t}$ for every $t\le j$. For $m=j-l$ its charge is therefore at most $k^{-m}d_l(B_m)$. Summing first over $l$ uses $\sum_l d_l\le\mu$, then over $m$ gives $E_0\beta=r\beta/(1-9/k)$. The path from each leaf is deterministic. Counting $k^l$ possible time words on top of this estimate would destroy the argument. All paths already dropped by $T$ are included here.

**70, full endpoint identity.** Freeze $H_l=h_{c(x_l)}$ along one retained path. Write $z_l=R x_l$ and let $a_l$ denote the actual signed multiplier or identity. Away from RESET, $z_{l+1}=H_l a_l z_l$; at RESET, $z_{l+1}=H_l x_l=x_{l+1}$. At a step $l<u$, moving a future suffix $w=a_{u-1}\cdots a_{l+1}$ across $H_l$ at $a_l z_l$ uses the commutation at each prefix applied to $a_l z_l$. The prefix plus $a_l$ has length at most $u-l$ from $R x_l$. All these points are good by the cone at $x_l$. At the last RESET omit $a_l z_l$ and use $x_l$ instead. Earlier steps just move the accumulated word past $H_l$ at $x_l$, within the same bound. Descending substitution thus gives
\[
 R x_u=H_{u-1}\cdots H_0\,w_u x_0,
\]
where $w_u$ is the word since the last RESET or since initialization. The frozen product is bijective and sends $x_0$ to $x_u$, so $R x_u=x_u$ iff $w_u x_0=x_0$. No step uses global commutation of registers with time letters, injectivity of $p$, or correctness of the instructions before it has been proved.

**Adversarial control.** Simply deleting register images from the cones while retaining this *endpoint identity* would be false. On $\mathbb Z_8\times\mathbb Z_{17}$ let $g$ add one horizontally and $H$ advance time, additionally swapping horizontal coordinates 6 and 7 when departing time 5. Starting at $(0,0)$, the path $x_l=H^l x_0$ sees commutation with $g^{\pm1}$ throughout radius $7-l$ horizontally at each time. Yet $(Hg)^7 x_0=(7,8)$ whereas $H^7g^7 x_0=(7,6)$. The failure of commutation at $(5,5)$ is caught by a register image. This tests the transport lemma alone, not a counterexample to the full verifier.

There is a separate optional simplification **for fixation only**. Starting at $u$ with $w=1$, pull the target $z_{l+1}=w x_{l+1}$ backward: it is equivalent to $z_l=a_l^{-1}w x_l$ because $wH_l x_l=H_l w x_l$. This uses only signed cones based at $x_l$. Stop at initialization or just after the last RESET, where $z_l=x_l$, and transfer the resulting fixation through earlier time steps to the leaf. Word lengths remain at most $u-l$. This alternative, not needed in the draft, permits $r=1$ and $K=10$ if the endpoint identity is replaced by this weaker equivalence.

**72–79, clock and score.** Every $x_u$ for $1\le u\le j$ is a nonleaf by the previous good source. Each is good, including the final endpoint, because $B\subseteq B_m$. Apply the identity first to the unconditional register $V$: $S^u x_0\ne x_0$ for every such $u$. In the true execution every counter at time $u$ belongs to $[0,u]$. Induct in time: the actual history so far gives the corresponding power of $S$, hence its zero test is exact by the preceding no-return property, hence the next instruction and updates agree. This excludes a modular counter overflow masquerading as a zero. Apply the same identity to $U$ to recover all literal bits at the leaf. Hence the reward is the prescribed one with activation at BEGIN.

More explicitly, let $f_j(x)=0$ except $f_{j_i}(x)=D(p^{t_i}x)(2Q_i(x)-1)$. On retained paths $G(p^j x)=f_j(x)$. The expression for $d_j$ inserts the good-prefix indicator into the former. On discarded paths its difference from the latter is bounded by two even if the indicator vanishes. Since $|G|\le1$ and the residual has the mass above,
\[
 \left|\int G\,d\mu-\sum_j k^{-j}\int_L f_j\,d\mu\right|
 \le C\beta,\qquad C=2E_0+\frac1{1-1/k}.
\]
This is stronger than the needed one-sided (13.2). The geometric sums converge absolutely; no exchange of a supremum with a limit is used.

## 5. Selection, bound, finite witnesses and degree (lines 81–100)

**83–87.** Fix a NO index, $t=t_i$ and $W=L\cap\{D(p^t x)=1\}$. For a signed common letter $g$ and $x\in W$, assume $p^l x\notin B$ for $0\le l\le t$. At each such root invariance of $c$ and commutation of the selected $h$ give $p^l(gx)=g p^l x$ by induction. The checks on $L,D$ at times zero and $t$ give $gx\in W$. Goodness along the translated path is **not** assumed. The exceptional set is contained in $\bigcup_{l=0}^t p^{-l}B$, of mass at most $\beta\sum_{l=0}^t k^l\le2k^t\beta$ by the indegree bound.

Restrict each positive generator to its arrows internal to $W$. The numbers of missing sources and missing targets agree, so unused sources can be matched to unused targets. Its inverse on $W$ then also differs on no more than $2k^t\beta$ ambient mass. For each signed walk, the first changed step can be charged using its **repaired prefix**, which permutes $W$ and preserves the restriction of $\mu$. Union over occurrences bounds the changed truth set by $2\ell_i k^t\beta$. In nonempty $W$ the repaired triple has acceptance at most one half. The change in signed reward costs at most twice the changed mass:
\[
 \int_W(2Q_i-1)\,d\mu\le4\ell_i k^t\beta.
\]
This is also valid for $W=\varnothing$ and for $\ell_i=0$. There is no factor $1/\mu(W)$. In particular it never assumes that $D$ is probabilistically independent of the truth.

The danger is genuine: $Q(x)=[ax=x]\land[abx\ne bx]$ accepts at most half of every finite model because $b$ maps its accepting set injectively into the complement of $\mathrm{Fix}(a)$. On four points take $a=(2\,3)$, $b=(0\,2)(1\,3)$; the first two points pass. With unconstrained pointwise $D=Q$ the signed mean becomes $1/2$ instead of zero. The proof avoids this bias by charging leakage at $t_i$, not $j_i$.

**87–94, sharpened upper bound.** Since $\ell k^{-\ell}\le1$ for integer $\ell\ge0$,
\[
 \sum_{i\notin A}4\ell_i k^{t_i-j_i}\beta
 \le 4\beta\sum_{i\ge0}k^{-i-1}=\frac{4\beta}{k-1}.
\]
The YES terms cost at most $\mu(L)\sum_{i\in A}k^{-j_i}\le\tau_A+\beta/(k-1)$, using distinct positive times. With the draft's $K=\lceil C+6\rceil$ this yields
\[
 \tau_A-\int (G-K[B])\,d\mu
 \ \ge\ (K-C-5/(k-1))\beta
 \ \ge\ (6-5/(k-1))\beta .
\]
In a finite nonempty model $\beta$ cannot vanish: otherwise $\mu(L)=1-1/k>0$, all paths from any leaf are retained at every length, and the clock rejects the return at the finite $S$-period of that leaf. Therefore $\beta\ge1/n$ on $n$ vertices.

**94, converse.** At depth $N$ write each tree node as $(j,t)$, $0\le t<k^{N-j}$, where $j$ counts from the leaves. Below the top set the child index to $1+(t\bmod k)$ and designate parent $(j+1,\lfloor t/k\rfloor)$. For each index the designated map is a bijection onto all nonleaves. Complete it from the remaining sources onto the leaves. Thus the index rule holds below the top and fails at the top for any top index.

Take the finite product of this tree, the common model for the YES tests with $j_i\le N$, a clock cycle longer than $N$ and the spare color bit. All time letters act on the tree coordinate only; common and clock letters act on their own factors. At each level the deterministic counters and $V$ act by clock shifts, $U$ by the actual accumulated common word. These are permutations on each level since the commands do not branch on the work bits. Record the true control and work bits, which may vary with common-model points. Each sibling with the same remaining coordinates induces identical successor data. This verifies all register comparisons even at the last transition into the top. Choose $D=1$ on the full intervals $[t_i,j_i]$ for the selected YES tests and zero elsewhere. Every check succeeds below the top, so $B$ is **exactly** the top.

Let $Z_N=\sum_{j=0}^N k^{-j}$. The raw mean in this witness is exactly
\[
 M_N=\frac{\sum_{i\in A,\ j_i\le N} k^{-j_i}-K k^{-N}}{Z_N},
 \qquad 0\le\tau_A-M_N\le (K+1/k) k^{-N}.
\]
For the last inequality use $1/Z_N\ge1-1/k$ and the omitted geometric tail at most $k^{-N-1}$. This proves the supremum statement without an effective bound on the **size** of the YES factors. Selecting those factors for the lower bound is existential; their membership data are not hardwired into the test.

**96–100.** The raw root range is contained in $[-K-1,1]$, so $h$ is a rational score in $[0,1]$. We have proved both
\[
 v(h)=\frac{\tau_A+K+1}{K+2},\qquad
 v(h)-\mathbb E h\ \ge\
 \frac{6-5/(k-1)}{(K+2)n}\quad\text{on every }n\text{-point model}.
\]
The positive gap rules out attainment even if $A$ is computable; it does not furnish an upper convergence modulus in $n$.

Put $q_i=(1-1/k)k^{-j_i}$. Given $A$, compute terms up to any desired cutoff; the tail beyond time $N$ is at most $k^{-N-1}$. Conversely request a rational approximation to $v(h)$ with absolute error at most $q_i/(4(K+2))$. Undo the affine map, subtract previously recovered exact contributions, and divide by $q_i$. The true residual lies in $[0,1/(k-1)]$ or $[1,1+1/(k-1)]$, so threshold $1/2$ separates the two even with error $1/4$. The reduction works for every permissible sequence of oracle replies, without reading an ambiguous digit expansion.

## 6. Corollaries checked independently

**Rational to Boolean.** For a finite rational score $h$ let $d$ be a common denominator. Add a letter $z$ and colors $0,\ldots,d-1$. At the root check $z^d x=x$, distinctness of $x,\ldots,z^{d-1}x$, and on all those sites check legal colors advancing by one modulo $d$ and equality of all scores to $h(x)$. Reject upon any failure; otherwise accept iff the root color is less than $d h(x)$. All operations use finitely many fix bits by conjugation and case splits. On each $z$-cycle either every root fails validation or the cycle contributes exactly the old mean there. In the former case the contribution is zero, at most the old one. Conversely lift any old action to its product with $\mathbb Z_d$ and a spare bit, shift the new cycle and implement its colors by the spare-bit readers. The old score is constant on each new cycle, giving equality of means. This includes $d=1$.

**Two unrestricted letters suffice.** Given a test on $m\ge1$ letters (pad if necessary), use two new letters $z,c$. Set
\[
 p_j=2^{2j},\quad r_j=2^{2j+1},\quad h_j=r_j-p_j,\quad
 L=2^{2m+1},\qquad 0\le j<m.
\]
On the slot, model and layer product, let $z$ advance the slot. At $p_j$ use $c=(g_j,1)$ and at $r_j$ use $c$ equal to the reversing layer swap for $g_j$, identity elsewhere. Among the possible active slots $\{2^a:0\le a<2m\}$ the directed difference $h_j$ occurs once: $2^a-2^b=2^b(2^{a-b}-1)=2^{2j}$ forces $b=2j$, $a=b+1$. Negative differences modulo $L$ are too large to contribute. The commutator argument now applies to
\[
 \prod_{v=0}^{L-1} z^{-v}[c,z^{-h_j}c z^{h_j}]z^v .
\]
It acts by $g_j$ throughout the whole product. This realizes the score of *every* old finite action, not just a perfect one. Conversely any pair substitutes permutations of the same underlying set. The supremum is preserved.

For both conversions, the upper comparison takes place on the **same** $n$ points, so the nonattainment bound above survives their composition. The reverse comparison may enlarge the set, hence does **not** preserve maxima at each fixed size. With one generator, words reduce to integer exponents; on a cycle of length $l$ the corresponding bits test divisibility by $l$. Test the lengths $1,\ldots,1+\max|e|$ (empty maximum zero); larger lengths have the same bits as the last one. Every mean is a convex combination of these cycle scores and the maximum is attained on one such cycle. This proves a sharp one-vs-two generator boundary.

Finally, every finite rational test has an effectively enumerable strict rational lower cut, by enumerating all finite actions and computing their means exactly. Its cut computes the real by bisection. For a fixed irrational value, an arbitrary precision oracle decides that cut by separating the value from each given rational; for a fixed rational value both degrees are zero. This last split is not a uniform equality procedure. Thus the degree spectrum is exactly the c.e. degrees, already for two-letter Boolean tests, not a claim that every left-c.e. real occurs as a value.

## 7. Independent finite controls

The following self-contained block runs under Windows CPython 3.12.7 with `python -IB -X utf8 -` and assertions enabled. It uses no floating-point arithmetic or external files. It checks actual commutator products in both directions between two periods and in the two-letter variant; the endpoint negative control and 2,187 signed/RESET histories; a 1,057-node tree with two extra marked defects for the discount estimate; the NO predicate on every pair of permutations of four points and every selected subset; truncation, normalization and oracle errors for 64 masks; and all three-point wrapper permutations, score numerators and colors at denominator three. The additional marks and finite reward times are synthetic tests of the inequalities, not a run of a full machine-to-game compiler. The infinite argument and the imported theorem are not certified by these finite assertions.

Observed: 5,480 substituted root checks; 2,187 histories; discarded mass $136225/34635776$ through length five; 9,216 selection cases, maximum unchecked signed gain two in counts; 1,728 cutoff cases, $K=30$ for the example $r=8$; 10,368 wrapper cases.

```python
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from math import ceil
import sys
if not __debug__ or sys.flags.optimize or not sys.flags.utf8_mode:
    raise SystemExit("Use python -IB -X utf8, with assertions.")

def inv(f):
    q = {y:x for x,y in f.items()}
    assert len(q) == len(f) and q.keys() == f.keys()
    return q

def compose(*maps):
    q = maps[-1]
    for g in reversed(maps[:-1]):
        q = {x:g[y] for x,y in q.items()}
    return q

# Rightmost-first literal commutators, mixed cycles and foreign factors.
G = ((1,2,3,4,0), (2,3,4,1,0))
J = ((0,4,3,2,1), (0,1,4,3,2))
assert any(G[0][G[1][y]] != G[1][G[0][y]] for y in range(5))
periods = ((1,8), (16,113))
tested = 0
for d,L in (*periods,(0,32)):  # d=0 tags the optional two-letter compression
    I = {x:x for x in product(range(L),range(5),range(2))}
    p = {d*j if d else 4**j:j for j in range(2)}
    r = {3*d*(j+1) if d else 2*4**j:j for j in range(2)}
    def shift(v):
        return {x:((t+v)%L,y,e) for x,(t,y,e) in I.items()}
    a = {x:(t,G[p[t]][y],e) if t in p and not e else x for x,(t,y,e) in I.items()}
    b = {x:(t,J[r[t]][y],1-e) if t in r else x for x,(t,y,e) in I.items()}
    if not d:
        a = b = compose(a,b)
    for D,M in (periods if d else ((0,L),)):
        for j in range(2):
            h = D*(3*(j+1)-j) if D else 4**j
            w = compose(shift(-h),b,shift(h))
            c = compose(a,w,inv(a),inv(w))
            q = I
            for v in range(M):
                q = compose(q,shift(-v),c,shift(v))
            target = {x:(t,G[j][y],e) for x,(t,y,e) in I.items()} if d == D else I
            assert q == target and inv(q) == inv(target)
            tested += len(q)
assert tested == 5480
print("commutator roots",tested)

# A defect invisible in the shrinking cones centred only at path vertices.
def g(x,t=1):
    return (x[0],(x[1]+t)%17)
def H(x):
    u,z = x
    return ((u+1)%8,13-z if u==5 and z in (6,7) else z)
x = z = (0,0)
transported = g(x,7)
for l in range(7):
    for t in range(-(7-l),8-l):
        y = g(x,t)
        assert all(g(H(y),e) == H(g(y,e)) for e in (-1,1))
    if l==5:
        assert H(g(z)) != g(H(z))
    x,z,transported = H(x),H(g(z)),H(transported)
assert z == (7,8) and transported == (7,6)
for steps in product((None,-1,1),repeat=7):
    x = z = (0,0)
    w = 0
    for a in steps:
        z,w = (H(x),0) if a is None else (H(g(z,a)),w+a)
        x = H(x)
        assert (z==x) == (w%17==0)
print("fixation histories",3**7)

# Full two-level tree and exact discount accounting with extra marked defects.
k = 32
tree = {(j,t) for j in range(3) for t in range(k**(2-j))}
leaves = {v for v in tree if not v[0]}
top = (2,0)
p = {}
bad = set()
for i in range(k):
    h = {(j,t):(j+1,t//k) for j,t in tree if j<2 and t%k==i}
    assert set(h.values()) == tree-leaves
    h.update(zip(sorted(tree-set(h)),sorted(leaves)))
    inv(h)
    for v in tree:
        if v[1]%k == i:
            p[v] = h[v]
        if (v[1]%k==i) != (h[v] not in leaves):
            bad.add(v)
assert bad == {top}
B = bad | {(1,0),(0,900)}
A = {v:(v[0],(v[1]+1)%k**(2-v[0])) for v in tree}
R = {v:v for v in tree}
R[(0,700)],R[(0,900)] = (0,900),(0,700)
inv(A); inv(R)
layers = []
horizon = 5
unit = k**horizon
near = B
for m in range(horizon+1):
    layers.append(near | {R[v] for v in near})
    assert len(layers[-1]) <= 2*9**m*len(B)
    near = near | {A[v] for v in near} | {v for v in tree if A[v] in near}
mass = Counter()
lost = 0
for x in leaves:
    path = [x]
    source_ok = True
    for j in range(horizon+1):
        y = path[-1]
        weight = k**(horizon-j)
        if source_ok:
            mass[y] += weight
        if any(t in layers[j-l] for l,t in enumerate(path)):
            lost += weight
        source_ok &= y not in B
        path.append(p[y])
    assert not source_ok
assert max(mass.values()) <= unit
assert 0 < (len(tree)*unit-sum(mass.values()))*(k-1) <= unit*k*len(B)
assert 0 < lost*(k-9) <= unit*2*k*len(B)
assert sum(p[x] == (1,0) for x in leaves) == k
print("tree, discarded mass",len(tree),F(lost,unit*len(tree)))

# A NO test: Fix(a) AND NOT Fix(b^-1 a b). Try every selected subset.
X = tuple(range(4))
P = [dict(zip(X,a)) for a in permutations(X)]
def accepted(a,b):
    w = compose(inv(b),a,b)
    return {x for x in a if a[x]==x and w[x]!=x}
def repair(a,W):
    q = {x:a[x] for x in W if a[x] in W}
    loss = len(W)-len(q)
    q.update(zip(sorted(W-set(q)),sorted(W-set(q.values()))))
    assert sum(inv(q)[x] != inv(a)[x] for x in W) == loss
    return q,loss
checks = bias = 0
for a,b in product(P,repeat=2):
    good = accepted(a,b)
    for mask in range(16):
        W = {x for x in X if mask>>x&1}
        aa,da = repair(a,W)
        bb,db = repair(b,W)
        fresh = accepted(aa,bb)
        old = good & W
        assert 2*len(fresh) <= len(W)
        assert len(old ^ fresh) <= 2*(da+db)
        bias = max(bias,2*len(old)-len(W))
        checks += 1
assert bias == 2 and checks == 9216
print("selection cases, max unchecked gain in counts",checks,bias)

# Exact score normalization, top cost, and both oracle-error endpoints.
assert ceil(F(2*k,k-9)+F(k,k-1)+6) == 10
r = 8
C = F(2*r*k,k-9)+F(k,k-1)
K = ceil(C+6)
assert K-C-F(5,k-1) >= 6-F(5,k-1) > 0
times = (1,4,8,13,19,26)
q = [F(k-1,k**(j+1)) for j in times]
for bits in product((0,1),repeat=len(times)):
    tau = sum(b*w for b,w in zip(bits,q))
    val = (tau+K+1)/(K+2)
    for N in range(times[-1]+1):
        Z = sum(F(1,k**j) for j in range(N+1))
        raw = (sum(F(b,k**j) for b,j in zip(bits,times) if j<=N)-F(K,k**N))/Z
        assert 0 <= tau-raw <= (K+F(1,k))/k**N
    for sign in (-1,1):
        known = 0
        for b,w in zip(bits,q):
            ans = val+sign*w/(4*(K+2))
            bit = ((K+2)*ans-K-1-known)/w > F(1,2)
            assert bit == b
            known += bit*w
print("score masks, cutoff cases, penalty",2**len(times),64*27,K)

# Rational-to-Boolean wrapper, including illegal rotations and short cycles.
for z,num,col in product(permutations(range(3)),product(range(4),repeat=3),
                         product(range(3),repeat=3)):
    got = 0
    for x in range(3):
        orbit = (x,z[x],z[z[x]])
        ok = (len(set(orbit))==3 and z[orbit[-1]]==x and
              all(num[t]==num[x] and col[z[t]]==(col[t]+1)%3 for t in orbit))
        got += ok and col[x]<num[x]
    assert 3*got <= sum(num)
    if z==(1,2,0) and col==(0,1,2) and len(set(num))==1:
        assert 3*got == sum(num)
print("Boolean wrapper cases",6*64*27)
```
