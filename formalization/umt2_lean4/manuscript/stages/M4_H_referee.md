# Specialist referee report H — finite permutation tests and the countable conjunction

**Object frozen for this review:** §2 of `stages/M2_10_source.md`, 78 lines, SHA-256 `BA2730C87959FA05978D10B18E8C5829F56ADFC1FB0C9866FF5C757BC7E6F772` (line numbers below refer to this snapshot). This is an independent mathematical audit of the source theorem, **not** a full M4 pass, an audit of the memory-rate compiler, a priority claim, or a reproof of the nonlocal-game compression theorem.

**Verdict.** Theorem H survives conditional on the stated, named hardness input S. I found no counterexample to either implication. One literal error at line 53 must be fixed: a finite *alphabet* supplies a generally **infinite** computable stream. Guard all transition checks by the noninitial successor condition, and use separate spare coordinates in the two products to make the construction unambiguous. I give quantitative bounds below so that neither the counting nor the word transport depends on an implicit compactness argument. I also give a direct route from the cited theorem *statement* in part II to S with **constant** $\lambda=1/2$, avoiding the convention issues of part I and its unspecified stability constant. This independent route uses very large finite tests; it is not a claim of efficient compilation.

## 1. Lines 1–21: problem definition, import, quantifiers

* **1–3.** For walks $u,v$ the requisite equality bit is $\mathrm{Fix}(v^{-1}u)$; inspecting $\mathrm{Fix}(w)$ at $u x$ uses $u^{-1}wu$. A conditional branch based on finitely many already observed colors is expanded into cases, so does not secretly quantify over a choice of word. A finite action is a disjoint union of transitive actions and its score is the size-weighted mean. No transitivity, freeness or group laws beyond permutation invertibility may be assumed.
* **5–13, external interface.** I checked [BCLV, part I, Def. 7.1 and Thms. 7.3–7.4, pp. 38–39](https://arxiv.org/pdf/2408.00110#page=38) and [BCV, part II, Thm. 2.31, p. 20](https://arxiv.org/pdf/2501.00173#page=20). Part II states the stronger strict no-case inequality $<1/2$. [Part II, Defs. 2.18, 2.21 and Remark 2.19](https://arxiv.org/pdf/2501.00173#page=15) use the normalized finite-dimensional trace and explain the signed/unsigned strategy conventions. The completeness in I is finite, and the loss factor and direction on line 11 are correct. With $\Lambda>0$ the weighted test defect in the no case is at least $1/(2C\Lambda^4 2^{6\Lambda})$ per finite model. Taking the conjunction over the sampler support can only **increase** defect and preserves perfect completeness. A bounded random tape gives a finite support; even without knowing the bound one can expand the finitely branching computation tree until every branch halts. The fixed integer majorant in line 13 suffices for an existence claim, not for a supplied numeric implementation. The game-to-test step can in fact be made explicit without this constant (section 5 below).
* **Interface cautions if retaining I.** Ensure $\Lambda>0$ by appending an ignored answer bit, set to the identity by the perfect strategy; forgetting it marginalizes any strategy. Also [part II, Def. 2.16 and Remark 2.17](https://arxiv.org/pdf/2501.00173#page=15) allow $x=y$, where an answer variable is shared, whereas the two products in I, Def. 7.1, Check 4 can literally double its coefficient. For example, when the same single variable occurs in both endpoint sets, multiplying it twice is not the unary test. Without assuming the actual reduction ever emits loops, normalize every $xx$ to an edge $x z_x$ with a fresh dummy endpoint ignored by the decision, substituting the same $x$ answer into both original slots (combine duplicate coefficients modulo 2). Extend by identity for perfect completeness. The joint trace law marginalized over the dummy gives exactly the old diagonal law, hence no increase in value. Discard unused questions. The direct proof below handles diagonal pairs as is.
* **15–21.** For every fixed positive integer $k$, a witness is a finite number of vertices and lists of images, checked to be permutations, with a decidable exact score inequality. An attained optimum is unnecessary. For any total recursive $R$, the code searching the $j$'s at fixed $(e,i)$ is produced effectively **without** running that search. Apply S to that code, not to an answer about its termination. This gives a uniformly computable sequence of finite tests. The no-case gap need not be bounded below uniformly in $i$; a single failed $i$ suffices. The final map outputs a finite verifier for the enumerating *program*, not an infinite truth table.

## 2. Lines 23–37: tags and finite restriction

* **23–33.** All heights and their allocations are computable even for a generator-free test (reserve a new $d$ anyway). Put $M_i=2^{d+2}$. The disjunction over the $M_i$ sites uses only conjugates of $m$. Different sampled sites need not be different vertices: the union bound below does not require disjointness. Forward invariance of each assigned conjugate is enough, despite inverse letters in the test.
* **35.** Let $\alpha,\beta,\gamma$ be respectively the fractions of **all** vertices violating coverage, any closure check, and acceptance-on-tag. Uniform measure gives $\mu(E_i)\ge (1-\alpha)/M_i$. A single permutation loses $b_h\le \beta|\Omega|$ sources in the restriction. Its image there has exactly $|E_i|-b_h$ points, so filling the missing arrows changes $b_h$ forward arrows and $b_h$ inverse arrows on $E_i$ relative to the ambient maps. If $\ell_i$ is the sum of the lengths of all tested $T_i$ words in **its own** letters, the repaired model has defect at most
\[
 \frac{\gamma+\ell_i\beta}{\mu(E_i)}
 \ \le\ \frac{M_i(\gamma+\ell_i\beta)}{1-\alpha}
 \qquad(\alpha<1).
\]
Indeed a repaired prefix preserves uniform measure on the tag, so the first altered step is charged to a set of the stated size. No independence of steps, simultaneous extensions on multiple tags, or approximate inverse identities are used.
* **37.** For a cyclic coordinate $z$ of valuation $<d$, adding $2^d$ preserves it. For valuation $>d$ **or $z=0$** the new valuation is $d$, so the event cannot occur regardless of the zero convention. The wrap $z=-2^d$ can affect whether a genuine $d$ site is selected, not the implication. Each residue $z=2^d\bmod 2^{d+2}$ has valuations $d,d+1$ before/after addition, so every coverage window contains a start. For every selected site and $h<d$ we have $\nu(z+2^h)=h$ in the cycle; conjugation implements precisely the generator on its assigned factor, fixes the cyclic site and all other factors, and so does the inverse with the inverse generator. The marker $m$ acts on its own two-point coordinate, identity for $b=1$, toggle for $b=0$. This proves exact realization for each finite prefix, not for all indices at once.

## 3. Lines 39–70: finite verifier and soundness

* **39–45.** Any independently prescribed Boolean colors on a finite base are simultaneously representable on the product with one more bit: preserve the bit on truth and flip it on falsehood, separately for each fresh color letter. Lift the old permutations trivially on this **new** bit. Do not impose common-letter commutation on color readers or on $U$; the clause bit need not be constant on any common orbit. An illegal encoding rejects locally; for estimates, decode illegal strings to a fixed valid default as well, so the classes still partition the whole vertex set.
* **46–52.** The index equivalences are stronger than a one-sided implication. Both directions are essential to the mass calculation. The map $p$ need not be injective or measure preserving. For example, to test $p(Sx)=S^2p(x)$ branch on $j(Sx)=i$ and $j(x)=l$, then check $h_i S x=S^2 h_l x$. There is no unknown global map or second-order quantifier.
* **53.** Replace “finite instruction stream” by “computable stream over a finite instruction alphabet, with at most one output per transition and an idle symbol”. Literally finite output is incompatible with a general countable list. A tautology may give zero clauses; constant false gives an empty clause, i.e. CLEAR then CHECK regardless of idles. For a positive literal emit OR-FIX, for a negative literal OR-MOVE. For $w=g_\ell\cdots g_1$, issue the left multiplications $g_1,\ldots,g_\ell$, allowing inverse letters; for the empty word issue none after RESET. No branching on truth values. The index and formula are stored on tape, not in an unbounded set of colors.
* **54–57.** Explicit guards remove any wrap ambiguity: impose equality of adjacent instruction colors at $z,Sz$ if $X(Sz)=0$; use the prescribed head instruction at each head. Require the update, escape prohibition, accumulator step, work-bit step and CHECK condition at $z$ only when $Y(Tz)=0$. Require initial tape, head, $U z=z$, bit zero at $Y(z)=1$. In the prior row, ignore the left neighbor if $X(z)=1$, the right neighbor if $X(Sz)=1$, use the one-sided left-end convention, and count head arrivals as stated. This is a finite truth table, with an initial head only at $X=1$ in each segment. The head cannot leave a forced $L$-wide square during the first $L-1$ transitions, since its starting distance is zero and each move has length at most one. A spurious head or instruction outside the square cannot influence the segment. An initial row following the last row does not impose a periodic computation.
* **59–68, quantitative mass check.** Write $\delta$ for the local rejection probability. For a fixed common constraint $C$, let $B$ be its failure set and $m_C$ the total literal word length in $s,a,m$ after expansion to fix bits. With normalized Hamming distance, $d(gq,qg)\le\delta$ for each common generator $g$ and $q\in\{S,T,h_1,\ldots,h_8\}$. Bi-invariance gives the same for $g^{-1}$ and at most $|w|\delta$ for a word $w$. If $wqx=qwx$, then $w$ fixes $qx$ iff it fixes $x$ because $q$ is injective. Thus $\mu(B\triangle q^{-1} B)\le m_C\delta$. This argument does **not** require $B$ invariant under the common letters themselves.
  
  Summing the eight indicator equations on $B$ and changing variables by $h_i$ gives
  \[
   |\mu(B)-8\mu(B\cap I_{00})|\le(7+8m_C)\delta,
  \]
  since the rootwise sum differs from one by at most seven on a bad root. Adjacent parity masses inside $B$ differ by at most $(1+m_C)\delta$ by the $S,T$ rules and the same symmetric-difference estimate. Relative to $00$ the three other classes lie one, one, two steps away. Therefore
  \[
    |\mu(B\cap\mathrm{leaf})-\tfrac12\mu(B)|
    \le [4(1+m_C)+(7+8m_C)/2]\delta
    \le 8(1+m_C)\delta .
  \]
  These are **absolute masses**, not conditional probabilities on a possibly small $B$. In particular a bad constraint cannot hide on the internal vertices. No sibling synchronization is used.

* **70, grid.** Fix a leaf $x$ with a sufficiently good bounded neighborhood, put $y_t=p^t x$ and $z_t(u,v)=S^u T^v y_t$. By walking the parent equations,
  \[
     p(z_t(u,v))=z_{t+1}(2u,2v).
  \]
  At $t=0$, all needed grid sites remain leaves. At the next level, even-even coordinates inherit $X,Y$, a horizontal odd step forces $X=0$, and a vertical odd step forces $Y=0$. Invariance in the transverse direction and local $ST=TS$ fill the other entries. Inductively on the closed square $[0,2^t]^2$, $X=1$ exactly at columns $0,2^t$, and $Y=1$ exactly at rows $0,2^t$. In fact the half-open square is injective: if $0\le u<u'<2^t$ gave the same point in two rows, apply $S^{2^t-u'}$ to contradict the $X$ pattern. For equal columns and unequal rows, translate by $T$ similarly using commutation. No assumed global planar embedding or free action is needed.
* **70, computation and transport.** Choose $L=2^k$ with all CHECKs for $C$ at transition indices $j\le L-2$; if none are required the constraint is vacuous. On the forced square the first row, then every successor row up to $L-1$, are uniquely determined by the initial and update rules. The instruction in column zero is the true instruction by propagation from the unique head. For $y=y_k$, $U(T^j y)=T^j w_j y$ follows by induction: RESET gives the empty word, a signed generator $g$ yields $TgT^j w_j y=T^{j+1}g w_j y$, all other instructions preserve $w_j$. Thus each literal uses exactly its true bit since $T^j$ is injective. The clause bit is the successive disjunction since CLEAR. To transport back, freeze the finite sequence of selected $h_i$ along **this** ancestor path. Its product $H$ is bijective, $Hx=y$, and $wHx=Hwx$ for each required word by local commutations (use the positive rule at $g^{-1}z$ for an inverse). It is $H$, not the generally many-to-one $p^k$, whose injectivity is used. The check at $y$ therefore certifies $C$ at $x$.
* **70, order of limits.** For fixed $C$ the requisite ball radius is finite: e.g. $r=k+4L+2m_C+10$ suffices for the above derivation. The grids need paths of length at most $k+2L$, accumulator words before time $L$ have length at most $L$, and inverses cost at most one extra site per elementary commutation. All possible adaptive ancestor choices occur among ordinary words. For $b$ total generators, the fraction of roots with a bad site in that ball is at most $N_r\delta$, $N_r=\sum_{j=0}^r(2b)^j$. Consequently
  \[
     \mu(B)\le 2\,[N_r+8(1+m_C)]\,\delta .
  \]
  This estimate grows with $C$; taking a supremum over all constraints before the limit would be invalid. Apply it separately to the finitely many constraints of one fixed $i$, then use the repaired-model inequality above. Any one nonhalting machine contradicts $\delta\to0$. No global compactness theorem, exchange of infinitely many limits or equality of sibling depths enters here.

## 4. Lines 72–78: finite lift and an additional check

At level $j<k$ write a panel number as $8a+i$ ($0\le i<8$). The $i$-th maps $(j,8a+i,u,v)$ to $(j+1,a,2u,2v)$ and, over all levels, bijects its designated domain with the entire internal $00$ class. Extend **on the panel base first** by a bijection of the complements, independently for each $i$, then take products. At all non-top sites precisely the selected map hits $I_{00}$; at the top none does, so every top site fails the index test. The forward equations for lower sites use no selected index of a parent. Commutation with common letters is exact everywhere by product structure.

Take one common finite model for the finite initial segment through all constraints used by the truncated runs. Set the accumulator independently on each pixel fiber to the prescribed word in that model; this is a permutation because the word depends on the structural program alone. Lift by an *additional* passive bit for all verifier colors. The work bit may vary across the common-model fiber and is not required to be structural. With disjoint marker and color bits there is no need to assume any compatibility between them.

The total number of pixels before products is $4^k(2^{k+1}-1)$, so the exact failure fraction is $1/(2^{k+1}-1)\le 2^{-k}$, including $k=0$. This proves the reverse implication. A useful consistency check: **no finite output model of this hierarchy is perfect**, even on yes inputs. An exact model would have half its vertices leaves and by the injectivity argument would contain a square with $4^k$ distinct sites for every $k$. Thus replacing the supremum by a maximum anywhere in the reduction would genuinely fail.

## 5. Optional independent simplification of lines 5–13: direct constant-gap S

Only [BCV, *The Aldous–Lyons Conjecture II*, Thm. 2.31](https://arxiv.org/pdf/2501.00173#page=20) is needed as a non-elementary input. Use [Defs. 2.11–2.18](https://arxiv.org/pdf/2501.00173#page=14) and [Def. 2.21](https://arxiv.org/pdf/2501.00173#page=16): a yes strategy supplies finite signed-permutation observables, involutions commuting within each question and across each queried pair, with perfect score. A signed permutation is a permutation commuting with the free sign flip $J$ on paired points, acting on the antisymmetric space. This action is faithful: images of basis differences $e_u-e_{Ju}$ identify the ordered pair of images. Thus matrix commutations and involution identities hold as permutation identities too. In the no case every finite-dimensional synchronous strategy has value at most $1/2$. Expand the bounded sampler and finite answer predicates; the size is not required to be polynomial. Ignore questions of zero marginal. No restriction on the positive answer lengths, readability convention, or absence of loops is needed.

**Stronger finite test.** Use a permutation for each bit variable and one more for $J$. For each positive-probability pair $e=(x,y)$ let $D_e$ be the set consisting of $J$ and the union of the bit variables at its endpoints (once for a diagonal pair). For $v\in\mathbb F_2^{D_e}$, $P_v$ is the corresponding product in a fixed order. At a root $z$ demand, for every such pair,

1. $Jz\ne z$ and $dP_v z=P_{v+\mathbf e_d}z$ for every $d\in D_e$ and $v$;
2. for every assignment $a\in\mathbb F_2^{D_e}$ with $a_J=1$ whose answers are rejected by the game, there exists $v$ with $a\cdot v=1$ and $P_v z=z$.

Both are finite Boolean tests; the existential is a finite disjunction. The first rule makes $O=\{P_v z\}$ a whole orbit of a commuting elementary abelian action. Each generator acts by translation on the labels, so it is an involution there even when labels coincide. $J$ is free everywhere on $O$ by transitivity. The stabilizer $K=\{v:P_v z=z\}$ is a subgroup and $O$ identifies with $\mathbb F_2^{D_e}/K$.

**Support calculation.** On $O$, a joint sign eigenspace with labels $a$ occurs iff $a$ annihilates $K$. Necessity follows by applying the stabilizer, which acts trivially on the orbit; sufficiency follows from the well-defined nonzero vector with components $f(P_v z)=(-1)^{a\cdot v}$. The antisymmetric space is exactly the restriction $a_J=1$. Thus rule 2 says precisely that all occurring joint outcomes there win. This is why it is essential to require the *existence* of a negatively paired stabilizing word for each forbidden assignment, not its absence.

**Yes.** Take the signed model supplied by the theorem. On each positive pair the observables commute globally, hence the joint outcome probability is the normalized rank of its joint eigenspace. A violating assignment supported on even one orbit would have positive probability there, contradicting perfection. Both rules hold at every root.

**No.** For arbitrary candidate permutations on $\Omega$, let $G$ be the passing roots and $W=\{z:J^2z=z,\ Jz\ne z\}$. If $G$ is empty the claim is trivial; otherwise $G\subseteq W$, and $W$ is paired by $J$. For each question $x$ separately, retain all orbits of its original bit permutations together with $J$ on which they are commuting involutions and $J$ is free. These whole orbits lie in $W$. Define the $x$ bit permutations on $W$ by keeping them on this union and setting them to identity on its complement, **without changing $J$**. The complement is $J$-invariant. The repaired bit operators on the antisymmetric space of dimension $|W|/2$ give one valid synchronous projective measurement per question by their simultaneous eigenspaces. They need not commute across questions globally.

Fix an edge $e$. The union $V_e$ of original $D_e$-orbits through $G$ contains $G$ and lies in $W$. On each such orbit both endpoint families were retained: their question-orbits are suborbits satisfying the required identities. Thus $V_e$ reduces both endpoint measurements. On its antisymmetric summand every outcome wins by rule 2; the complementary summand contributes nonnegative probabilities since $\operatorname{Tr}(PQ)=\operatorname{Tr}(PQP)\ge0$ for projections. Hence the pair wins with probability at least
\[
      \frac{|V_e|/2}{|W|/2}\ \ge\ \frac{|G|}{|\Omega|}.
\]
The strategy is the same for every pair; only the reducing subspace used to bound the score changes. Averaging proves $v_{\rm test}\le \operatorname{val}^*(\mathrm{game})$. In particular $\lambda=1/2$ works. This construction is distinct from the weaker local test of part I; no uniform stability constant for that earlier test is asserted. It also does not convert an arbitrary near-perfect quantum strategy in the opposite direction.

## 6. Finite stress checks actually run

The following single block is a reproducible, assertion-enabled supplement, not a proof of the unbounded reduction. It checks both values at the tag's cyclic zero, non-top and top incidence for $k=0,\ldots,4$, and every permutation triple on four points for the **optional** bridge (all one-bit answer predicates for a pair, including the diagonal convention). In the latter test, $w_{ab}=4\operatorname{Tr}(P^A_a P^B_b)$ is computed by expanding the two projectors on the signed space; this is independent of the stabilizer-character support check. The remaining controls exhaust one-letter restriction/repair on five points through walk length five and exercise noncommuting word order, true and false clause bits, RESET and idle.

Run the contents with `python -B -X utf8 -`. Observed results: 147,472 tag evaluations (10,857 starts); (pixels, failures) = (1,1), (12,4), (112,16), (960,64), (7936,256); 442,368 bridge cases; 3,720 restriction cases and 234,360 walks; clause and order controls passed. These are not a run of a machine-to-game compiler or a complete verifier over all finite models.

```python
from itertools import permutations, product
assert __debug__
tags = starts = 0
for n in range(3,13):
    N = 1 << n
    V = [((z & -z).bit_length()-1) if z else n for z in range(N)]
    for zero in (0,1):
        b = [zero]+[k % 2 for k in V[1:]]
        for d in range(n-2):
            M = 1 << (d+2)
            for z in range(N):
                ok = (b[z] == d%2 and b[(z+(1<<d))%N] != b[z])
                assert z%M != (1<<d) or ok
                if ok:
                    assert V[z] == d
                    assert all(V[(z+(1<<h)) % N] == h for h in range(d))
                tags += 1
                starts += int(ok)

counts = []
for k in range(5):
    F = [(j,c,u,v) for j in range(k+1) for c in range(8**(k-j))
         for u,v in product(range(2**j),repeat=2)]
    S = {(j,c,u,v):(j,c,(u+1)%(2**j),v) for j,c,u,v in F}
    T = {(j,c,u,v):(j,c,u,(v+1)%(2**j)) for j,c,u,v in F}
    p = {(j,c,u,v):(j+1,c//8,2*u,2*v) for j,c,u,v in F if j<k}
    I = {x for x in F if x[0] and x[2]%2==x[3]%2==0}
    good = dict.fromkeys(F, True)
    for i in range(8):
        h = {x:y for x,y in p.items() if x[1]%8==i}
        assert len(h) == len(I) and set(h.values()) == I
        h.update(zip(sorted(set(F)-set(h)),sorted(set(F)-I)))
        assert set(h.values()) == set(F)
        for x in F:
            good[x] &= ((x[1]%8==i) == (h[x] in I))
    for x in F:
        assert S[T[x]]==T[S[x]] and good[x] == (x in p)
        if x in p:
            y = p[x]
            assert p[S[x]]==S[S[y]] and p[T[x]]==T[T[y]]
            assert all((x[q]==0)==(y[q]==0) for q in (2,3))
            assert S[y][2] and T[y][3]
    counts.append((len(F),len(F)-sum(good.values())))
    assert len(F)==4**k*(2**(k+1)-1) and len(F)-sum(good.values())==4**k
print(tags,starts,counts)

# Additional check: all permutations of four vertices for J,A,B, with
# one bit per question, both distinct and diagonal question pairs.
Z = tuple(range(4))
P = list(permutations(Z))
def orbit(letters, x):
    f = [x]
    for g in letters:
        f += [g[t] for t in f]
    if f[1]==x or any(g[y]!=f[v^(1<<i)] for i,g in enumerate(letters)
                     for v,y in enumerate(f)):
        return ()
    return f

def repair(J,A,W):
    return {x:A[x] if orbit((J,A),x) else x for x in W}

def tr(J,R,W):
    return sum(int(R[x]==x)-int(R[x]==J[x]) for x in W if x<J[x])

Ncases = 0
for J,A,B in product(P,repeat=3):
    W = [x for x in Z if J[x]!=x and J[J[x]]==x]
    for loop in (False,True):
        H = A if loop else B
        D,E = repair(J,A,W),repair(J,H,W)
        assert all(set(R.values()) == set(W) and
                   all(R[J[t]]==J[R[t]] and R[R[t]]==t for t in W)
                   for R in (D,E))
        supports = []
        for x in Z:
            f = orbit((J,A) if loop else (J,A,H),x)
            if f:
                supp = 0
                for a,b in product(range(2),repeat=2):
                    if loop and a!=b:
                        continue
                    z = 1+2*a+4*b
                    if all((v&z).bit_count()%2==0 for v,y in enumerate(f) if y==x):
                        supp |= 1<<(2*a+b)
                assert supp
                supports.append(supp)
        m=len(W)//2
        t,s,r = tr(J,D,W),tr(J,E,W),tr(J,{x:D[E[x]] for x in W},W)
        w = [m+(-1)**a*t+(-1)**b*s+(-1)**(a+b)*r for a,b in product(range(2),repeat=2)]
        assert min(w)>=0 and sum(w)==4*m
        for mask in range(16):
            n_good=sum((s0 & ~mask)==0 for s0 in supports)
            mass=sum(t0 for i,t0 in enumerate(w) if mask & (1<<i))
            assert len(W)*mass >= 4*m*n_good and (W or not n_good)
            if len(supports)==4:
                assert (n_good==4) == (mass==4*m)
            Ncases += 1
print(Ncases)

# One repaired letter, all subsets of [5], all words of length at most 5.
F=tuple(range(5))
walks=cases=0
for A in permutations(F):
    Ai={A[t]:t for t in F}
    for mask in range(1,32):
        E={t for t in F if mask & (1<<t)}
        Q={t:A[t] for t in E if A[t] in E}
        h=len(E)-len(Q)
        Q.update(zip(sorted(E-set(Q)),sorted(E-set(Q.values()))))
        Qi={Q[t]:t for t in E}
        assert set(Qi)==E and sum(Qi[t]!=Ai[t] for t in E)==h
        frontier=[({t:t for t in E},{t:t for t in E})]
        for d in range(6):
            nxt=[]
            for R,V in frontier:
                assert sum(R[t]!=V[t] for t in E)<=h*d and set(V.values())==E
                walks+=1
                if d<5:
                    for B,H in ((A,Q),(Ai,Qi)):
                        nxt.append(({t:B[R[t]] for t in E},{t:H[V[t]] for t in E}))
            frontier=nxt
        cases+=1
print(cases,walks)

# Noncommuting letters, asynchronous clause-truth bits, one common spare
# sign for colors independent of the model coordinates.
base=range(3)
a=(1,0,2); b=(0,2,1)
assert any(a[b[t]]!=b[a[t]] for t in base)
instr=['clear','reset','a','bf','idle','reset','b','bm','check',
       'clear','reset','a','b','bm','check']
# First clause as written is fix(a) OR move(b); fails at 0.
def evaluate(first):
    u=tuple(base); c=[False]*3; history=[]
    for ins in first:
        assert set(u)==set(base)
        C={(t,d):(t,d ^ int(not c[t])) for t in base for d in (0,1)}
        assert set(C)==set(C.values()) and all((C[x]==x)==c[x[0]] for x in C)
        if ins=='clear': c=[False]*3
        if ins=='reset': u=tuple(base)
        if ins in ('a','b'): u=tuple((a if ins=='a' else b)[s] for s in u)
        if ins in ('bf','bm'):
            c=[c[t] or ((u[t]==t)==(ins=='bf')) for t in base]
        if ins=='check': history.append(tuple(c))
    return history
assert evaluate(instr)==[(False,True,True),(True,True,True)]
instr[6]='a'
assert evaluate(instr)==[(True,True,True)]*2
print('clause controls OK')
b=(1,2,0)
assert evaluate(['a','b','bf','check'])==[(False,True,False)]
assert evaluate(['b','a','bf','check'])==[(True,False,False)]
print('walk order OK')
```
