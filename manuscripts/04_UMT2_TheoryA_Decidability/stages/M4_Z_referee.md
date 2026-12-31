# Specialist referee Z — two questions and direct binary witnesses

**Verdict.** I found no blocking error in §11.5 or in §5 of the Y report, including the latter's exact causal value. Both claims have strict, independently verifiable margins. Below I give a common-action deletion refinement and a smaller direct transitive binary example: **100 inputs, 30 questions, three actions**, still at budget $1/3$, with an exact causal value and an explicit rational cut for the joint game. None of these numbers is asserted to be globally minimal except the stated individual question and action thresholds.

**Scope.** This is a focused referee report, not another full-book pass. Line references and SHA-256 identify the reviewed snapshots:

* §11.5, `stages/M3_40_examples.md` lines 133–205, `f5ef9eecefaacd6a2d034e19e76362adc64f271cfdbd61e304ecdfc77d637902`.
* `repro/check_two_questions.py` lines 1–143, `877399d71346fd0bdb48602339c30375d6d25d07ca01f5b8bd72bf9ff3b0ee94`. I also inspected `certificates/two_questions.json`, `2635a978472850c4dcc605f7b5c877c171b3e3df0b6b939cd83f99f633ea9817`.
* `stages/M4_Y_referee.md` lines 111–165 and the corresponding checks, `d3016abffa82e6dce13b7d74897a17402fe42cae3954e56fece0adebdebbd526`. `repro/check_referee_Y.py` lines 118–186, `830189f4edf88a3be5a77a7795fa221823a09e09ae3ff1ade4eae8d058c201b0`. The entire frozen code block agrees with the report after reading as text.

I ran both existing checkers without regeneration under `python -IB -X utf8`. Both passed. My independent check below uses coefficient identities rather than polynomial interpolation, a separate binary-table construction and exact quotient-ring comparisons. There are no file dependencies in the code block.

## 1. Which inequalities may be used?

The bridge needed here is §§1, 8: the maximizing decoder in the exponential game is maximizing over attainable **upper vectors**. If such a vector is not a vertex, decomposing it into vertices and applying convexity can only increase the moment. Thus a mixture of explicit columns with every row moment at least $v$ proves $V_b\ge v$; a prior giving **every** column expectation at most $v$ proves $V_b\le v$. These mixtures do not relax deterministic storage or change the guarantee to a prior-average guarantee. Products of the same one-letter mixture give $V_b\ge V_1^b$, not the opposite inequality. At positive budget, the rate objective per symbol is $-\log V_b/b-sd$, with the slope in the units used for the prices. Its maximum exists by §8.2. In particular $R_J\le R_2/2$, and $R_C=R_L=R_1$. Neither a single-slope gain nor a finite label-count gain, without more, proves the desired separation.

## 2. §11.5 checked line by line

**133–153.** All six rows have a zero before normalization. The two costly columns at $U$ are identical; the costly third column at $W$ is not disposable in the original example, since it supplies the zero at input 2. With action-zero probability $a$ on the first two columns of $W$, its raw losses are $(18a,12(1-a),9+6a)$. Taking the componentwise maximum with $(9,0,0)$ gives the two affine segments meeting at $a=1/2$. The printed $A,B,C$ and $(9,10,10)$ follow. In fact $d_*=10$ by the posterior on inputs 1 and 2 used below. For the four ordered question pairs the additive loss arrays are the two self-sums of $u=(9,0,0)$ and $w'=(0,12,9)$ and the two ordered sums of $u$ with $(12,4,13)$. Their entrywise maximum is exactly $L$. This realizes the required vector for every ordered input pair; conditioning on the other question is allowed in J, not substituted for a causal strategy.

**155–176.** With $z=1/t$, convenient cleared numerators are
\[
 D_0=1+2z^9,\quad B_0=1+z^3+z^6,\qquad
 D_0 w=(1-z^6,z^9,z^6+z^9),\quad D_0v=z^9+z^{18}+z^{21},
\]
\[
 D_0B_0\theta=(z^9,z^{15},D_0 B_0-z^9-z^{15}).
\]
They give both matrix equalities. In particular $w_1=z^9/(1+2z^9)$ is increasing in $z$, and its minimum here exceeds $3/10$. The first two mixture entries are at least $z^{15}/9>3/40$, the third at least $1/3$ since $z^9\le D_0/3$. Jensen for $C$ gives $v\ge z^{9+3w_1}\ge z^{10}$. These statements also hold at $t=1$, without using an inverse there.

If either protected loss exceeds 200, its prior mass is at least $3/10$. Use $(1+x)^{200}\ge1+200x$, $0\le x=t-1\le1/40$, and $(1+x)^{-10}\ge1-10x$. Otherwise the loss cap on input 1 alone controls **both** expensive probabilities separately by $200/H$. Replacement by the specified cheap actions increases any coordinate by at most $9\cdot200/H$ per question, so even the printed $18\cdot200/H$ is safe after the maximum. This argument works for non-tight upper vectors: the new actual worst-loss vector is bounded above by the old upper vector plus the error, not necessarily equal to it. The derivative magnitude of $t^{-l}$ on $l\ge0$ is at most $\ln t\le1/40$. The new vector lies on a segment and its moment is bounded by the endpoint maximum. Hence (11.3) follows; in particular one must **not** impose a bound on the rare input 0 when $w_0$ is small.

**178–196.** The checker below proves the gain and determinant as coefficient identities. The negative monomials in $P$ total at worst $-5$; the other factors except $1-z$ and the denominator are positive increasing on $[40/41,250/251]$, including $1-z+z^2$. The substitutions in the text prove the strict gain lower bound. After removing $(1-z)^2$ the determinant magnitude is increasing and exceeds 35. A cofactor with exponent difference $k$ has magnitude at most $k(1-z)$ by the geometric sum. The largest $k$ is 21. Crucially, subtracting $z^C(z^C)^\top$ first saves a power of $1-z$: the matrix of absolute exponent differences has rows $(3,8,4),(8,0,0),(4,0,0)$. This proves the stated bound on $\gamma$.

Write $G=\operatorname{adj}(M)T\operatorname{adj}(M)^\top$. Then $MGM^\top=(\det M)^2 T$ and $v^2\sum G_{ij}=(\det M)^2 w^\top T w$, also checked symbolically. Therefore the proposed signed adjustment gives nonnegative weights, strictly positive total mass and exactly constant row moments before normalization. Its mass deficit exceeds $10^{-13}$ since $v\le1$. With $\delta=90/H$, $2\delta+\delta^2<1/(2\cdot10^{13})$ and $v^2>1/2$. This proves the strict comparison **against every prior**. Testing only the product prior would not suffice.

**198–203.** Outside the closed middle interval, repeating the cap-10 vector gives the lower-slope bound; at the upper end keep the fixed mixture at $t_+$ and apply Jensen to $x\mapsto x^{\log t/\log t_+}$. Its row moment is at least $t^{-d}$, so the normalized joint objective is nonpositive. Both printed power comparisons pass exactly. In particular $R_1$ is strictly above the low-slope ceiling. On the middle interval the joint objective is pointwise strictly below the one-letter objective. Applying these statements at an attained joint maximum proves the claim without exchanging an infimum and a strict inequality.

**205, sharpness and controls.** One question gives a concave Bayes function, so two questions are indeed minimal. Removing input 0 makes $U$ free; the $W$ costs at the $1:2$ posterior are $10,10,H/3$, so the rate remains positive. Removing 1 leaves the zero column on $W$; removing 2 permits $a=2/5$ giving both $W$ losses $36/5$. In both cases the $U$ cap 9 is below $d$. A singleton is free. Flattening to $H$ keeps the row zeros and the budget, with $W$ action 2 dominating action 1; the same retained indices 0 and 2 work for both questions. $U$ separates 0 from 1 and 2, and $W$ separates 1 from 2. This gives the complete three-vertex conflict graph, with fractional chromatic number 3 and $d/H<1/3$. Theorem G gives positive, additive rate $\log 3-h_2(d/H)-d/H$. No global two-input impossibility or minimal total size follows.

**Small refinement.** If one wants minimality under deletion on **all three common axes**, interchange the names 0 and 1 on $U$ only. This is an exact equivalence at every timing. Reapply §1 row subtraction after restricting a common action alphabet. Omit index 1: $U$ becomes identically zero. Omit 0: the retained first $W$ column has losses $(0,0,9)$ after subtraction; $U$ costs at most 9. Omit 2: the two remaining $W$ columns have losses $(18,0,6)$ and $(0,12,0)$, and mixing with weights $2/5,3/5$ costs at most $36/5$, while $U$ costs at most 9. One retained action is free. These arguments persist under further input or question restrictions. This is a labeling-dependent statement about common-axis deletion, **not** minimality under deleting local duplicates or among all two-action tables.

**Implementation.** `check_two_questions.py` lines 1–32, 132–143 guard optimization, serialize the two input-major tensors and compare canonical bytes. The raw divisor and normalized rational budget in the JSON agree. Lines 34–54 verify all four ordered query types, controls and scalar bounds. Lines 57–108 use 55 distinct rational points for polynomial identities only: with the displayed denominators the two linear identities have degrees at most 27 and 33, the cleared gain at most 42 and the determinant at most 54. No sampled positivity claim is needed. The cyclic cofactor signs and transposed second factor of the inverse are correct. Lines 111–129 prove interval constants and power comparisons and exercise three actual mixtures. These last mixtures are checks, not the interval proof.

## 3. Referee Y §5: 135 by 50 by 3

**Y:111–124.** There are $(27-1)/2=13$ directions. In the dependent case the annihilator of a nonzero difference has four directions, so nine directions separate the triple before omissions. In the independent case the three solutions with prescribed values $1,2$ are pairwise nonproportional because the first value is fixed and nonzero. They lie in one plane. Any three omitted directions span the whole ambient space, as can be verified by the absence of a common nonzero annihilator. The triple claim is therefore correct. Translation on the marks gives a question-dependent action permutation, which is enough for literal table transitivity. The two pulled-back edges cannot coincide, so at least one contains a group outside the top two. With ordered masses $p_1\ge p_2\ge p_3$, $p_2+p_3\le2/3$ and $p_2+p_1/3\le2/3$. The posterior argument is valid even for correlated marks. The direct mixed decoders verified below also suffice, independently of minimax.

**Y:126–138.** Read “three distinct losses” as “the losses at three distinct marks,” **allowing equal values**. For a separating question the three relevant expected prices sum to one; conversely the minima in the three disjoint nonempty cells sum to at least one, permitting a probability vector bounded by them. For edges the dominated action need not be used. The ordered simplex argument is valid: decreasing the three smallest entries proportionally at fixed ordering weakens the upper bound on the moment in the safe direction. The three printed vertex values are correct. For $a_i=\min(1,(3u_i-1)_+)$, the two untruncated arguments sum to at least one on each edge; clipping preserves this. A fractional tight path permits an alternating perturbation, so the only nonintegral vertex is the all-half point. The strict comparison is $65^2-5\cdot29^2=20$. Thus even the short proof gives strict separation.

**Y:140–165.** The exact computation is also correct, not just a lower bound. Section 5 below supplies a second derivation for both sizes. In particular the mixed vertex has coefficient $3\cdot27-2=79$, and $4z^2-50z-131=0$ indeed gives $(25+\sqrt{1149})/4$. Neither $R_J$ nor $K_2$ is computed exactly by this argument.

**Y checker, 118–186.** Lines 118–145 enumerate the nine normalized forms, all triples and all prices, then verify generators, not just equality of unordered marginal distributions. Lines 146–159 compute actual mixed expected prices in thirds; bounding the five group sums suffices because the checks are pointwise in every mark. Lines 160–166 test feasible columns for the two lower bounds on the game. Lines 167–172 safely replace $1/\sqrt{13}$ by $1/3$ and enumerate the half-integral candidates. Lines 173–186 use $16z^2=200z+524$ and $16z^3=3024z+6550$ at the root. The affine remainders tested at 14 and 15 have the indicated signs throughout the interval. This is a valid exact root comparison, not an inference from samples of a cubic.

## 4. Smaller direct example: 100 by 30 by 3, no lifting

Keep the five groups indexed by $i$ modulo five, the five edge questions $E_i$ charging respectively the groups $i$, $i+1$ and their union, three actions $0,1,2$ and $D=1/3$. Now use marks $u\in\mathbb Z/20$ and let
\[
 f(u)=\begin{cases}0&u=0,10,\\-1&1\le u\le9,\\1&11\le u\le19.\end{cases}
\]
The answers are residues modulo three. Add five questions per edge $i$, indexed by $r=0,2,4,6,8$: on group $i$ charge one only for answer $f(u-r)$; on $i+1$ only for $f(u-r-1)$; elsewhere charge nothing. All other entries are zero. This pairs two mark tests into one question. Every column at a question is distinct.

Each group sees all ten cuts modulo ten, since outgoing tests have even centers and incoming tests odd. Any three distinct marks are separated by a cut. If two are antipodal, center at the third. Otherwise among the three cyclic gaps at most one exceeds ten and none equals ten. Center at a mark with both incident gaps below ten. The other two marks then lie in opposite open semicircles. Moving the center by ten only interchanges answers, since $f(u+10)=f(-u)=-f(u)$.

The table is transitive. Translate the group index; translate marks by two and shift $r$ by two, negating answers at a wrap modulo ten; and reflect $(i,u)\mapsto(-i,1-u)$. Reflection takes edge $i$ to $-i-1$ and swaps its endpoint answers. For its paired mark question use center $-r$ before reduction modulo ten and negate both answers, with an extra negation if the center wraps. The reflection changes mark parity, so these permutations reach all inputs.

For length two consider five strategies indexed by $k$, with favored fiber $i_2=2i_1+k$. Use the fair three-way mixture on every mark question. Two edge questions have at most one common group after pullback to the fiber. An edge and a mark question also have at most one common group: a pair of neighbors in either coordinate becomes a nonedge in the other. For each edge question put probability $1/3$ on the action charging the shared endpoint, $2/3$ on the other; if disjoint choose either ordering. Two mark questions simply cost at most $1/3$ each. Consequently the total is at most $2/3$ on the fiber **and at most $4/3$ everywhere else**. This latter bound matters here, unlike the pure five-label argument.

Use $z=2^{s/3}\ge1$ and $S_b(z)=z^b V_b(s)$, so the objective per symbol is $-(\log S_b)/b$. Each word is on exactly one favored fiber. Uniformly mixing the five columns gives
\[
 S_2(z)\ge (1+4/z^2)/5.
\]
Also $S_1(z)\ge B_{20}(z)=(4z+96/z^2)/100$ by the feasible columns in §5 below. Thus $S_2\ge B_{20}^2$ by independent repetition. For $z\le45/4$ use the decreasing first bound, and for $z\ge45/4$ the increasing $B_{20}$. The two strict margins are
\[
 \frac{1+4/(45/4)^2}{5}-\left(\frac{84}{185}\right)^2
    =\frac{2161}{13861125},\qquad
 B_{20}(45/4)-\frac{84}{185}=\frac{8819}{2497500}.
\]
Combining with the exact causal computation,
\[
 R_J\le R_2/2<\log(185/84)<R_C
     =\log\frac{5z_{20}}{2z_{20}+3},\qquad z_{20}=(9+\sqrt{177})/2 .
\]
Here merely using five labels and then $\frac12\log5$ would **not** give this separation. The argument uses only §8's finite information game, not a stochastic relaxation of (1.1).

## 5. Both exact causal values by one calculation

Let $N=27$ for Y and $N=20$ for the new example. Uniform input is minimizing at every slope by averaging a prior over the transitive group, since a maximum of linear functions is convex. Equivalently, one can average every explicitly constructed column over its translations to obtain its uniform mean in every row. Write
\[
 A(z)=(2+3/z)/5,\quad B_N(z)=\frac{4z+(5N-4)/z^2}{5N},\quad
 q_N(z)=4z^2+(4-2N)z+4-5N.
\]
Both $A$ and $B_N$ are lower bounds on $S_1$. For $A$ take losses $1/3$ on two nonadjacent groups and $2/3$ elsewhere. Edge mixtures exist because the endpoint caps sum to at least one; uniform mark answers suffice. For $B_N$ take two zero marks in each of those groups and loss one elsewhere. Each question meets at most one of the two groups, so it can protect its two selected marks. These statements hold also for the paired questions. The stronger claim that within-group triples and edge conditions are **sufficient** for arbitrary upper vectors is not needed in the paired construction.

We have $5Nz^2(B_N-A)=(z-1)q_N(z)$. The positive root $z_N$ of $q_N$ lies in $(14,15)$ for Y, in $(111/10,45/4)$ for the smaller table. $A$ decreases and $B_N$ is increasing from the respective left bracket onward since $4z^3>2(5N-4)$. Thus $S_1(z)\ge A(z_N)$ for every $z$. In particular $A(z_{20})<A(111/10)=84/185$.

For the reverse at $z=z_N$, take any feasible clipped vector and denote its minimum in group $i$ by $u_i$. The edge questions imply $u_i+u_{i+1}\ge1$. Triple separation implies that the three smallest losses in each group sum to at least one, regardless of ties. For a given minimum $v$, the group's shifted sum is at most $Nz^{1-3v}$ if $v\ge1/3$, and otherwise at most
\[
 \max\{2z^{1-3v}+(N-2)z^{-2+6v},\
           z^{1-3v}+(N-1)z^{-1/2+3v/2}\}.
\]
Indeed if the next smallest loss is $w$, all remaining terms use losses at least $\max(w,1-v-w)$. The bound is convex on $v\le w\le(1-v)/2$ and decreasing thereafter. The resulting group bound is convex on each side of $1/3$.

Split the feasible cycle at every $u_i=1/3$. A vertex is all halves or has entries from $0,1/3,2/3,1$. To see this, propagate $x\mapsto1-x$ along tight edges starting at any coordinate bound. A component with no bound admits two opposite alternating perturbations unless it is the odd cycle, which forces all halves. A convex maximum can be tested at vertices of each cell. The all-half mean is $1/\sqrt z<2/5<A(z)$. For the four indicated entries the upper sums, in order, are
\[
 2z+(N-2)/z^2,\qquad N,\qquad N/z,\qquad N/z^2 .
\]
At zero the first option wins by $(z^{3/2}-1)(z^{3/2}-(N-2))>0$. The list decreases because $2z>N$. The entries $0,1/3$ form an independent set in the five-cycle and can be extended to two by lowering further nonadjacent coordinates to $1/3$. The remaining entries can be lowered to $1$ next to a zero and $2/3$ otherwise. Equal cheap entries give $A$ or $B_N$; one of each gives
\[
 C_N(z)=\frac{2z+N+N/z+(3N-2)/z^2}{5N},
 \qquad 5N(A+B_N-2C_N)=N/z-N/z^2>0 .
\]
So $S_1(z_N)=A(z_N)$ and $R_C=-\log A(z_N)$ in both cases.

**Sharpness of this comparison only.** At the intersection the shifted two-block lower bound $(1+4/z^2)/5$ beats $A^2$ exactly when $(z-1)(z-11)>0$. For the root above one, $z_N>11$ is equivalent to $q_N(11)=532-27N<0$, first true at $N=20$. This sharpens the mark count for this particular comparison at the intersection, not for all possible decoders, all perfect-hash families, or all transitive binary tables. Two actions at binary prices remain additive by §9.1, so the action threshold itself is sharp.

## 6. Independent exact checks

The last part verifies every generated table row, the actual transitive permutations up to local answer permutations, all triples in each group, both one-letter columns, and all 12,500 and 4,500 decoder cases. It checks the two root calculations by long division and verifies all cycle patterns, including the ten equality patterns per table. This is a finite check of the displayed algebra and constructions, not an enumeration of arbitrary blocklength codes.

```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
import sys
if not __debug__ or sys.flags.optimize or not sys.flags.utf8_mode:
    raise SystemExit("Use Python -X utf8 with assertions enabled.")

# Univariate coefficient arithmetic in ascending powers, no grid inference.
class P(tuple):
    def __new__(cls,a):
        t=[a] if isinstance(a,(int,F)) else list(a)
        while t and not t[-1]:
            t.pop()
        return super().__new__(cls,t)
    def __add__(a,b):
        b=P(b)
        return P((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))
    __radd__=__add__
    def __neg__(a):
        return P(-x for x in a)
    def __sub__(a,b):
        return a+(-P(b))
    def __rsub__(a,b):
        return P(b)+(-a)
    def __mul__(a,b):
        b=P(b)
        t=[0]*(len(a)+len(b))
        for i,u in enumerate(a):
            if u:
                for j,v in enumerate(b):
                    t[i+j]+=u*v
        return P(t)
    __rmul__=__mul__
    def __pow__(a,n):
        assert isinstance(n,int) and n>=0
        ans=P(1)
        for _ in range(n):
            ans=ans*a
        return ans
    def __call__(a,x):
        return sum(c*x**i for i,c in enumerate(a))
    def rem(a,b):
        assert b
        while len(a)>=len(b):
            a=a-b*P([0]*(len(a)-len(b))+[F(a[-1],b[-1])])
        return a

I=range(3)
H=10**16
d=F(991,100)
# Input-major prices; independent check of both controls and joint costs.
U=((9,0,0),(0,H,H),(0,H,H))
W=((18,0,0),(0,12,H),(15,9,0))
assert all(min(r)==0 and max(r)<=H for r in U+W)
def law(q,w):
    assert sum(w)==1 and min(w)>=0
    return tuple(sum(r[i]*w[i] for i in I) for r in q)
def play(a):
    return law(W,(a,1-a,0))
u=law(U,(1,0,0))
cols=[tuple(map(max,u,play(a))) for a in (1,F(1,2),0)]
assert cols==[(18,0,15),(9,6,12),(9,12,9)]
assert max(u+play(F(1,6)))==10
assert min(W[1][i]+2*W[2][i] for i in I)==30>3*d
assert max(U[1][0],U[2][0],W[0][2],W[2][2])==0
assert play(F(2,5))[:2]==(F(36,5),)*2 and max(u)==9<d
flat=[[[H*int(v>0) for v in r] for r in q] for q in (U,W)]
assert all(r[1]==r[2] for r in flat[0]) and all(r[1]>=r[2] for r in flat[1])
for i,j in combinations(I,2):
    assert any(min(q[i][k]+q[j][k] for k in I)==H>2*d for q in flat)
# Relabel U so that deletion of a common action is also harmless.
for omitted in I:
    keep=[j for j in I if j!=omitted]
    def reduced(q):
        return [[row[i]-min(row[j] for j in keep) for i in keep] for row in q]
    u2=reduced([(y,x,z) for x,y,z in U])
    w2=reduced(W)
    if omitted==1:
        assert not any(map(max,u2))  # only W remains effective
    elif omitted==0:
        assert max(row[0] for row in u2+w2)==9
    else:
        assert max(row[1] for row in u2)==9
        assert max(2*x+3*y for x,y in w2)==36<5*d
L=[[max(u[i]+u[j],play(0)[i]+play(0)[j],u[i]+play(F(2,3))[j],
        play(F(2,3))[i]+u[j]) for j in I] for i in I]
assert L==[[21,13,22],[13,24,21],[22,21,18]]
assert all(0<=x<=18 for c in cols for x in c)
assert max(u[i]-U[i][a] for i in I for a in (1,2))==9
assert max(W[i][1]-W[i][2] for i in I)==9
assert U[1][1]==U[1][2]==W[1][2]==H

x=P([0,1])
D=1+2*x**9
B=1+x**3+x**6
w=(1-x**6,x**9,x**6+x**9)
v=x**9+x**18+x**21
th=(x**9,x**15,D*B-x**9-x**15)
M=[[x**int(c[i]) for c in cols] for i in I]
T=[[x**int(L[i][j]) for j in I] for i in I]
assert sum(w)==D and sum(th)==D*B
assert all(sum(w[i]*M[i][j] for i in I)==v for j in I)
assert all(sum(M[i][j]*th[j] for j in I)==v*B for i in I)
poly=2*x**10+2*x**8+2*x**7+x**6+x**5-x**3-2*x**2-x-1
gain=sum(w[i]*w[j]*T[i][j] for i,j in product(I,repeat=2))-v**2
assert gain==x**18*(1-x)**3*(1+x)**2*(1+x+x**2)*(1-x+x**2)*poly
def tr(A):
    return list(zip(*A))
def mm(A,B):
    return [[sum(a[k]*b[k] for k in I) for b in tr(B)] for a in A]
def adj(i,j):
    a,b=[k for k in I if k!=j]
    c,d=[k for k in I if k!=i]
    return (-1)**(i+j)*(M[a][c]*M[b][d]-M[a][d]*M[b][c])
J=[[adj(i,j) for j in I] for i in I]
det=sum((-1)**sum(p[i]>p[j] for i,j in combinations(I,2))*
        M[0][p[0]]*M[1][p[1]]*M[2][p[2]] for p in permutations(I))
pref=x**18*(1+x+x**2)**2*(1+x**3+x**6)*(1+x**9+x**12)
assert det==-(1-x)**2*pref
assert mm(M,J)==mm(J,M)==[[det*int(i==j) for j in I] for i in I]
G=mm(mm(J,T),tr(J))
assert mm(mm(M,G),tr(M))==[[det**2*p for p in r] for r in T]
assert v**2*sum(map(sum,G))==det**2*(v**2+gain)
def width(p):
    a,b=[i for i,c in enumerate(p) if c]
    assert p[a]==-p[b] and abs(p[a])==1
    return b-a
assert max(width(c) for r in J for c in r)==21
assert sum(abs(L[i][j]-cols[2][i]-cols[2][j]) for i,j in product(I,repeat=2))==27
lo,mid,hi=F(251,250),F(253,250),F(41,40)
a=1/hi
assert 1<lo<mid<hi and w[1](a)/D(a)>F(3,10)
assert a**15/9>F(3,40) and a**20>F(1,2)
assert F(3,10)*200/(1+200*(hi-1))==10
delta=F(18*200,H)*(hi-1)
assert delta==F(90,H)
b=1-1/lo
assert b==F(1,251) and a>F(1,2)
assert pref(a)>35
pm=sum(c*a**i for i,c in enumerate(poly) if c>0)-5
assert sum(-c for c in poly if c<0)==5 and pm>0
gl=a**18*b**3*(1+a)**2*(1-a+a*a)*(1+a+a*a)*pm/9
eta=F(1,500000)
assert gl>F(1,2*10**7) and gl*eta>F(1,10**13)
assert 1+F(21,35)**2*27/b<2500<F(3,40)**2/eta
assert 2*delta+delta**2<F(1,2*10**13)
assert (v(1/hi)/D(1/hi))**100*hi**991>1
assert (v(1/mid)/D(1/mid)+delta)**100*mid**991*lo**9<1
print("PASS: Z two questions; coefficient identities, interval bounds, controls")

# Two explicit binary tables. Each question is a list of charged
# action sets indexed by input. Check transitivity on actual columns.
Z=range(5)
fields=list(product(I,repeat=3))
reps=set()
for f in fields[1:]:
    reps.add(min(f,tuple((-a)%3 for a in f)))
omit={(1,0,0),(0,1,0),(0,0,1),(1,1,1)}
assert len(reps)==13 and omit<=reps
def val(f,u):
    return sum(a*b for a,b in zip(f,u))%3
for f,g,h in combinations(omit,3):
    assert not any(val(f,u)==val(g,u)==val(h,u)==0 for u in fields[1:])
def arc(u):
    r=u%20
    return 0 if r in (0,10) else 2 if r<10 else 1
assert all((arc(u)+arc(-u))%3==(arc(u)+arc(u+10))%3==0 for u in range(20))
for N in (27,20):
    marks=fields if N==27 else list(range(20))
    cuts=sorted(reps-omit) if N==27 else list(range(0,10,2))
    X=list(product(Z,marks))
    Q=list(product(Z,[None]+cuts))
    assert len(Q)==(50 if N==27 else 30)
    def charged(x,q):
        i,u=x
        j,f=q
        r=(i-j)%5
        if f is None:
            return {r,2} if r<=1 else set()
        if N==27:
            return {val(f,u)} if r==0 else set()
        return {arc(u-f-r)} if r<=1 else set()
    c={(q,x):charged(x,q) for q,x in product(Q,X)}
    assert all(len(v)<3 for v in c.values())
    def signature(q,order):
        return tuple(sorted(tuple(int(a in c[q,y]) for y in order) for a in I))
    sig={signature(q,X) for q in Q}
    assert len(sig)==len(Q) and all(len(set(s))==3 for s in sig)
    gens=[[((i+1)%5,u) for i,u in X]]
    if N==27:
        for j in I:
            gens.append([(i,tuple((a+int(j==k))%3 for k,a in enumerate(u))) for i,u in X])
    else:
        gens+=[[(i,(u+2)%20) for i,u in X],[((-i)%5,(1-u)%20) for i,u in X]]
    for order in gens:
        assert set(order)==set(X) and {signature(q,order) for q in Q}==sig
    reach={X[0]}
    for _ in X:
        new=reach|{order[j] for order in gens for j,y in enumerate(X) if y in reach}
        if reach==new:
            break
        reach=new
    assert reach==set(X)
    for i in Z:
        qs=[q for q in Q if q[1] is not None and c[q,(i,marks[0])]]
        assert len(qs)==(9 if N==27 else 10)
        for a,b,e in combinations(marks,3):
            assert any(len(c[q,(i,a)]|c[q,(i,b)]|c[q,(i,e)])==3 for q in qs)
    def cost(q,y,w):
        return sum(w[a] for a in c[q,y])
    choices=[w for w in product(range(4),repeat=3) if sum(w)==3]
    for upper in ({(i,u):(1 if i in (0,2) else 2) for i,u in X},
                  {(i,u):(0 if i in (0,2) and u in marks[:2] else 3) for i,u in X}):
        assert all(any(all(cost(q,y,w)<=upper[y] for y in X) for w in choices) for q in Q)
    bounded={}
    for q in Q:
        wp=[(1,1,1)] if q[1] is not None else [(2,1,0),(1,2,0)]
        bounded[q]=[tuple(max(cost(q,(i,u),w) for u in marks) for i in Z) for w in wp]
        assert max(map(max,bounded[q]))<=2
    for k,q,r in product(Z,Q,Q):
        assert any(all(a[i]+b[(2*i+k)%5]<=2 for i in Z)
                   for a,b in product(bounded[q],bounded[r]))
    print("PASS: Z binary table",len(X),len(Q),3,"decoder cases",5*len(Q)**2)

    # At the unique positive root, reduce cubic inequalities to affine
    # remainders by exact long division. Endpoints apply only after reduction.
    l,r=(F(14),F(15)) if N==27 else (F(111,10),F(45,4))
    q=4*x**2+(4-2*N)*x+4-5*N
    vals=(2*x**3+N-2,N*x**2,N*x,P(N))
    A=N*(2*x**2+3*x)
    B=4*x**3+5*N-4
    assert B-A==(x-1)*q
    assert q(l)<0<q(r) and l>9 and 4*l**3>2*(5*N-4)
    assert l**3>(N-2)**2 and 2*l>N
    assert vals[0]+vals[1]+vals[2]+2*vals[3]==(A+B-N*(x-1))*F(1,2)
    hits=0
    for t in product(range(4),repeat=5):
        if min(t[i]+t[(i+1)%5] for i in Z)<3:
            continue
        slack=(A-sum(vals[j] for j in t)).rem(q)
        assert len(slack)<=2 and min(slack(l),slack(r))>=0
        hits+=int(not slack)
    assert hits==10
    if N==27:
        assert q==4*x**2-50*x-131 and 50**2+16*131==4*1149
        assert 13+26*F(1,3)<27 and 26+F(25,169)<27
        assert 13>3**2 and 65**2>5*29**2
        for t in product(range(3),repeat=5):
            if min(t[i]+t[(i+1)%5] for i in Z)>=2:
                assert sum((1,F(1,3),F(1,13))[j] for j in t)<=F(29,13)
    else:
        assert q==4*(x**2-9*x-24) and 9**2+4*24==177
        cut=F(84,185)
        assert (2+3/l)/5==cut
        assert (1+4/r**2)/5-cut**2==F(2161,13861125)>0
        assert (4*r+96/r**2)/100-cut==F(8819,2497500)>0
        assert 5*(x**2+4)-(2*x+3)**2==(x-1)*(x-11)
        assert 19*27<532<20*27
print("PASS: Z exact causal algebra and improved rational joint cut")
```
