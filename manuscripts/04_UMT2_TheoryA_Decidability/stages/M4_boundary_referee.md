# Specialist referee: positive boundary and small witnesses

**Scope.** I checked §§1, 8, 9, 11 in `M2_00_model.md`, `M3_10_boundary.md`, `M3_20_graph.md`, `M3_40_examples.md` (respectively 10547, 15021, 10411, 13802 bytes in the reviewed versions). This is not a full pass: I did not audit the computability reduction, its uniform hardness consequences, §10, the cited historical sources or the symmetry of the particular hard instances. No referee notes were used.

**Verdict.** The positive theorems and both new separations survive the checks below. In particular §11.3 actually proves strict inequality of optimized rates, not just strict improvement against a single prior or at a single slope. I found one overbroad sentence about extra actions and several wording issues, but no counterexample to the stated rate formulas or witness constructions.

## Suggested repairs

* In §1.1 use “A dominated extra action can always be ignored; an undominated one may change the problem.” Dominance is not *necessary* for an extra action to be redundant in a particular instance. Take two identical binary Hamming questions. Add an action costing $1/4$ on both letters for the first question and 1 on both for the second. No mixture of old actions dominates it on the first question. Yet the second question alone retains the old $g$, so by (1.2) all three label counts are unchanged (the old $g$ is concave).
* In §9.1's lower-bound extension say “if there is an edge” ($F_1$ is not defined) and “distinct positive entries of $\Delta$”. In §11.1 restrict the one-price assertion to two actions **without an additional undominated option**, as in Theorem G. If counting nonredundant actions, first remove duplicate/redundant columns iteratively.
* In §11.2 specify nine pattern/index cases **up to exchange of the two positions**, or twelve ordered cases. Reference the aligned-block part of §8.2 for the $R_2/2$ upper bound: an upper bound on $R_J$ alone would not imply it. The same justification applies in §11.4.
* In §11.3 one can give the guard-tail comparison in a single line by subtracting the high-$l_0$ estimate from the **$C$ column**. I give this and useful quantitative slack below. In §11.4 the final comparison simplifies to $2\cdot245^{32}<256^{32}$.

## Stress tests of §§1, 8 and 9

1. **Posterior quantifiers.** For J the two maxima over laws and complete questions commute after minimax *at a fixed question*. For L a law on pairs can realize all the desired posterior splits at once by letter-conditioned kernels; merging equal questions can only improve the adversary's expectation and cannot exceed the envelope. Subtracting an arbitrary vector before minimax gives (1.3); no stationarity or independence of a label is needed. Padding, concatenation, strict loss for $D>0$, and transitive covering are consistent with the pointwise constraint.
2. **Boundary cases.** For $D<d_*$ fix a label and the constant question string *before* averaging over the product test law. The independent variables are losses averaged over actions, not sampled losses and not losses conditioned on the encoder having selected that label. The negative exponential bound transfers to mixed actions by Jensen. Zero loss and coordinatewise loss really give rectangles, by testing the whole projection with one fixed setting of all other questions. The LP reciprocal and the disjoint convex-combination argument for the forbidden-set bound work on simplex faces as well.
3. **Block game.** Clipped upper vectors preserve implementations; conversion to vertices preserves expected upper loss and is a postprocessing of labels. The clipped epigraph used in the minimax step is convex and closed. Exact transmission controls the cutoff for $d>0$; compactness at fixed prior and interchange of suprema, not a finite-slope claim, justify $d=0$. Rounding down then filling cheapest fractional cells minimizes the residual row cost under the unit caps, including at zero slack. Type covering has only polynomial overhead at fixed block length. In the causal converse the pre-choice table is measurable in $(Z,X^{i-1})$ even though the chosen question may use $X_i$; this distinction licenses data processing. Including the time index before forgetting it gives the inequality in the stated direction. These arguments also give the aligned-block rate, ruling out an implicit inference from an unrestricted upper bound.
4. **Exactness.** On a nonsingular optimal basis the game value never vanishes ($\ge m^{-b}$). Zeros, poles, basis changes and endpoints are covered by the algebraic subdivision, with the zero-indicator convention at $z=0$. Identically zero tests need no isolated roots. The equivalence between a strict rate advantage and a finite game witness follows from the infimum, not from a saving of labels at a particular length. The effective tail argument also follows from concatenating a certified good *count* and sending a remainder exactly; no monotone convergence in $b$ is necessary.
5. **Graph bound.** Replacing the sampled independent set on $I\cup N(I)$ gives $w(I)+\alpha(1-w(I)-w(N(I)))\le\alpha$, even with zero dual masses. The common threshold preserves the maximum because the baseline is 1 and the adjacent maximum uses the same threshold. The only possible deficit is on $I=S\setminus N(S)$; its neighbors are outside $S$ and the compensation is exactly $r(V-T^{-2})\ge1-V$. The induction permits arbitrary functions of words. Testing two words under (1.3) bounds *each* product of the two maxima by 1; the reverse game bound mixes exponential columns, not actions in place of exponentials. The switch occurs at $T=r$ and the right derivative there is $1/t-\delta$. The $t=2$, zero-loss and half-price endpoints agree. For finite labels the ceiling in $k$ rounds toward cheaper risk.
6. **Ultrametric and quotient.** Reciprocal rescaling makes both maxima $\sqrt{(\max a)(\max b)}\le1$. Applying the cross bound at the opposite maximizing index gives the same-side bounds by the ultrametric inequality. Taking the pointwise maximum and clipping at $2M$ therefore works even with zeros. For fixed first letters one may divide one tail slice by the positive first-letter factor, apply induction, and rescale the slice means by $Z^{b-1}$; there is no unwarranted independence of the columns. Symmetry only allows averaging priors; actual clone projection works because a law on projected words can be lifted using a representative **word** in the family for each projected one.

## Witness checks

**§§11.1–2.** The two-bit Hamming strategy incurs exactly $1/2$ total expected loss; one label fails the uniform test. In the six-observation table the edge law costs 4, so feasible one-letter sets lie in single groups and each full group costs at most 3. The micro-question inequalities give $3-3\alpha+12p\ge a+2+6\alpha\ge3a$ for the other mark. The two convex intervals thus have the stated endpoint moments. I checked both rational slopes by squaring only after verifying $3-z-z^{-2}>0$, the type comparison by integer powers, and all 12 ordered pattern/index cases by maximizing the three cyclic offsets independently. The componentwise worst totals are exactly $(6,9,12)$. My integer volume and floor were

```
V' = 835322737432941185941387251937627802055237834742182166403302241410345212084
floor(176*3^240/V') = 680392468322307361282363925771537493705483
```

They satisfy $V'<2^{250}$ and the claimed strict sandwich at $2^{139}$; the harmonic bound is valid because every candidate set with $i$ uncovered points could itself have covered $i$ points at that step.

**§11.3: primal columns and the finite guards.** For fixed $l_1\ge6$ the componentwise lower bounds in the auxiliary region are $\max(6,48-6l_1)$ and $\max(6,15-l_1)$. Their breakpoints are 7 and 9. All 144 actual joint inequalities hold, including the asymmetric ordered query pairs. The guards cost at least $6-6036/H$ on each protected letter if all losses are at most 1006. Increasing deficient losses decreases the moment by at most $6036/H$ in total since the prior sums to 1. A large loss at 1 or 2 is penalized by a weight at least $1/3$. For a large loss at 0 write $e=t-1$, $q=e/(1+z^3)$. The difference between $v$ and the proposed upper bound, multiplied by $q+t+1$, is
\[
qz^6(1-z^{1000})-(1-z^9)(t-z^6)
\ \ge\ (225/2-63)e^2 .
\]
Here $q\ge e/2$, $z^6>9/10$, and Bernoulli's inequality gives $1-z^{1000}\ge250e$. This closes the rare-letter loophole without assuming the guards force a hard floor.

**§11.3: strictness and optimization.** In the code below $M=z^{-6}W$, $x,y$ are the cleared, unnormalized $w,\theta$. The equal-mean, determinant and gain tests are polynomial identities in $z$, of degrees at most 20 (the largest possible degree comes from squaring a degree-10 column sum). Checking 21 distinct integers is an identity certificate, **not** numerical sampling of the slope interval. On the indicated interval the gain is $>e^3/144$, and the absolute determinant is $>e^2/8$. Every cofactor has absolute value at most 1, so $|\gamma_j|<9\cdot10^{20}$. The unnormalized $\theta$ entries lie between 1 and $3/2$ (for the middle entry use $z^3>9/10$, $z>9/10$), giving more than $1/5$ after normalization. Thus subtracting $\eta\gamma$ cannot make any product weight negative. Since the unnormalized payoffs are constant and $v\le1$, the excess moment reduces the mass by more than $10^{-42}$. The guard error is smaller than this improvement even at $v=1/2$.

The large-slope argument applies Jensen **within each row of a fixed column distribution**. The small-slope vector is feasible since $6+6(15/2)=51\ge48$ and its last two entries sum to 15. The two exact power checks place the one-letter optimum above both outer bounds. On the remaining compact interval the joint maximum is attained and is strictly below the one-letter value at its own maximizer. On deleting 0 only $F$ can matter; otherwise $d>48/7$ exceeds the remaining minimax values. This proves deletion minimality, not global input minimality.

**§11.4: independent lower-bound check.** The fiber permutation really interchanges edges and nonedges. Two high cross-group maxima therefore use different unordered pairs; at most one can have smaller endpoint mass above $p_3$. The other cases use $p_2\le1/2$, $p_1+p_2\le1$, and $m_*\le C$. For the opposite orientations it is essential that the minimizing mark be charged **$L$** to get the slope $H/L$. The mark estimate reduces to $(2^y-1)(2^y-2^C)\le0$.

One can bypass Theorem G here. Clip $a_i/(2b)$ at 1 to obtain a fractional vertex cover of the five-cycle. At any vertex the subgraph of tight edges between fractional coordinates has no bipartite component: alternating small perturbations on that component preserve feasibility in both directions. No tight edge joins a fractional coordinate to an integral one. Hence any fractional component must be the entire odd cycle, with all entries $1/2$. Otherwise the cover is integral with at most two zeros. Maximizing the convex exponential mean at these vertices gives $\max(1/4,(2+3/16)/5)=7/16$. The code independently enumerates all feasible half-integral covers. The strict power comparison at $C=256$ then extends monotonically to larger $C$. As an optional stress test, the same reasoning already works at $C=128$ since $256^{16}-2\cdot245^{16}=3237788599429477164149997751592430206>0$. No smaller size is needed for the claim.

## Standalone exact checks for §§11.3–4

```python
from fractions import Fraction as F
from itertools import product
I = range(3)
H = 10**50
L = ((18,12,15),(12,18,15),(15,15,12))
Q = dict(E=((48,0,0),(0,8,0)), F=((0,15,0),(0,0,15)),
         U=((6,0,0),(0,H,H)), V=((0,6,6),(H,0,0)))
def loss(q,r,i):
    p = dict(E=F(1,4) if r=="U" else 0,
             F=F(2,5) if r=="U" else F(3,5), U=1, V=1)[q]
    return p*Q[q][0][i]+(1-p)*Q[q][1][i]
assert all(loss(q,r,i)+loss(r,q,j)<=L[i][j]
           for q,r,i,j in product(Q,Q,I,I))
for z in range(21):
    x = (1-z,1+z**3,z+z**4)
    y = (1+z,z**3*(1+z+z*z),1+z+z**4)
    M = ((z**6,1,1),(1,z,z**3),(z**3,z**2,1))
    a,b,c = M
    col = [sum(x[i]*M[i][j] for i in I) for j in I]
    row = [sum(M[i][j]*y[j] for j in I) for i in I]
    assert len(set(col)) == len(set(row)) == 1
    assert col[0] == sum(x)-x[1]*(1-z**3)
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in I)
    assert det == -(1-z*z)*((1-z**6)*(z+z**3)+(1-z**3)*(1-z))
    g = sum(x[i]*x[j]*z**(L[i][j]-12) for i,j in product(I,I))
    assert g-col[0]**2 == x[0]**2*(1-z**6)
def v(t):
    z = 1/t
    return z**6*(1-t*(1-z**3)/((t-1)/(1+z**3)+t+1))
a,m,c = F(20001,20000),F(1001,1000),F(1003,1000)
assert v(c)**500*c**3749 > 1 > (v(m)+F(6036,H))**500*m**3749*a
assert (a-1)**3/144 > F(1,10**16) and (a-1)**2/8 > F(1,10**10)
assert c**18 < 2 and 9*c**6 < 10
assert (1+2*F(6036,H))**2*(1-F(1,10**42)) < 1
assert max(sum(F(1,4)**i for i in x)/5 for x in product(I,repeat=5)
           if all(x[i-1]+x[i]>=2 for i in range(5))) == F(7,16)
assert 2*245**32 < 256**32
assert 256**16-2*245**16 == 3237788599429477164149997751592430206
print("exact checks passed")
```
