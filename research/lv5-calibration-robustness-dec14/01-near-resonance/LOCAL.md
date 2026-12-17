# Pricing one missing label, with the policy free

## Model and claim

Use natural logarithms. The old memory budget is zero. One hidden
\(X\) is drawn uniformly on \([0,1)\) and is never replaced. Read \(i\)
asks a measurable binary predicate of \(X\), then a fresh independent
binary-symmetric channel flips its answer with probability \(p_i\).
A known clock, the current finite label and independent coins suffice
to choose the next command; only that label, command and current receipt
can enter the next update. The clock contains no path information. No free
record of outcomes or actions, uncounted posterior, or branch-specific
external storage is available. Skips may be allowed. Each legal command in
the *attaining* library is a union of at most two intervals. A finite
library is fixed before any measurement; its endpoints can be designed
for the experiment, not chosen using unrecorded outcomes. Lower bounds
allow **all** binary predicates, not just that library.

Score the terminal density \(q_M\) by \(\mathbb E\ln q_M(X)\). More
generally one can score the log likelihood ratio to the initial law.
The full-history reference has gain
\[
 C=\sum_{i=1}^3(\ln2-h(p_i)),\qquad
 h(p)=-p\ln p-(1-p)\ln(1-p).
\]
An explicit reference splits the probability coordinate into eight
equal bins in reflected Gray order (000,001,011,010,110,111,101,100),
asks the three digit sets without feedback, stores all eight replies,
and outputs the posterior. Each digit uses at most two windows; the
three reply bits are independent fair bits *for every* noise triple.
The cost of a policy is its deficit from \(C\). Write \(L_k\) for the
minimum deficit with at most \(k\) final labels, and interread budgets
2 and 4. The known-channel theorem holds for any atomless inherited
scalar prior using the probability coordinate, and the lower bounds for
arbitrary priors with the reference \(C\) as a ceiling. For independent
continuous coordinates and a late query of each marginal, **sum** of
marginal gains is bounded by joint gain (conditional dependence costs
nonnegative KL); querying only one coordinate attains the same total.
Equal average allocation can use a public choice of that coordinate.
This does not solve arbitrary simultaneous coordinate targets with a
charged seed.

**Theorem.** Write \((x,y,z)=(p_1,p_2,p_3)\),
\(d=x+y-2xy,\ e=x+z-2xz\), and
\[
 D_0(s)=\tfrac12[(1+s)\ln(1+s)+(1-s)\ln(1-s)],\qquad
 j=D_0((y-x)/d),\quad h_3=D_0((z-x)/e).
\]
Assume the local cube \([.249,.251]^3\), or either of the longer
segments \((p,p,r),(p,r,p)\), \(p=1/4,\ p\le r\le3/10\).
Then \(L_8=0\), every controller using at most six labels has
deficit **above** \(183/100000\), and
\[
 \boxed{L_7=w-\ln\frac{\exp(-u-v)+\exp(-v)+2}{4}}.
\]
Use the following two faces:
\[
\begin{array}{c|ccc}
 &u&v&w\\ \hline
 A:\ j\le h_3&j&(h_3-j)e(1-y)/(1-y-d)&-vd\\
 B:\ j>h_3& h_3+k&-ke&0
\end{array}
\qquad k=(j-h_3)\frac{1-z}{1-z-e}.
\]
The tie gives the same coefficients. The optimum uses **one** online
controller from a finite library designed for the given triple. Exact
optimal endpoints can be real constants; one can approximate them by
rational constants to arbitrary accuracy. These are not online real-valued
registers. The strict decision witnesses below use rational endpoints.

## 1. A deficit identity and a contrast inequality

Condition on an independent tape, even revealing it to the decoder to
strengthen the competitor. We now have a deterministic controller, and
the full receipt tree has eight leaves. A skip can be padded with an
ignored fair coin. For a fixed hidden point let \(L_i\) denote the
likelihood of leaf \(i\), and \(S_m=\sum_{i\in m}L_i\) for each nonempty
final label class. Let \(P_m=\mathbb E_X S_m,\ U_m=|m|/8\), where the
expectation here is over the prior. The following identity holds:
\[
 C-I(X;M)=D(P\|U)+
 \mathbb E_X\sum_m\sum_{i\in m}L_i\ln\frac{L_i}{S_m/|m|}
 +\sum_t\Pr(\text{skip at }t)(\ln2-h(p_t)). \tag{1}
\]
Indeed, summing \(\mathbb E_X L_i\ln(8L_i)\) gives the capacity sum
minus the skip charge by the conditional entropy chain rule. Subtract
\(\sum_m\mathbb E_X S_m\ln(S_m/P_m)\). The expected score of any
decoder is at most \(I(X;M)\) by proper scoring; posterior output
achieves equality. With all histories retained, (1) also bounds
\(D(P_{\rm full}\|U_{\rm full})\) by the deficit. Conditioning on the
tape and averaging thus gives all-policy lower bounds even with random
actions, writes or predictions. In the stated regimes, a first skip
occurs on a prefix of probability at least \(.249^2\), with per-use
cost at least \(2(.5-.30)^2\), already above \(183/100000\) after
multiplication. For a randomized policy apply the deterministic argument
separately to each tape; do not assume that the probability of choosing
a skip-containing tape is itself bounded below.

Refining the terminal partition only helps. If two leaves are merged,
isolate that pair and treat other leaves as singletons. Its pointwise
internal cost is
\[
 K(A,B)=(A+B)D_0\big((A-B)/(A+B)\big), \qquad A,B>0.
\]
Within any coarser partition the pointwise internal cost is still at
least this much by splitting off the pair, a KL chain rule. We may
also isolate two disjoint merged pairs. An unequal likelihood matters
*as well as* the cost of shaping the overall cell probabilities:
keeping only the internal term is generally not sharp.

For any real cell contrast \(f\) of range \(c\),
\[
 D(P\|U)+\mathbb E_P f\ \ge\ \mathbb E_U f-c^2/4. \tag{2}
\]
Use \(D\ge {\rm TV}^2\), the range-times-TV bound and complete the
square. We use the deliberately weak version to keep rational margins
simple. Also, for \(|s|<1\),
\[
 s^2/2\le D_0(s)\le s^2/2+s^4/[12(1-s^2)]. \tag{3}
\]
The series has coefficients \(1/(2n(2n-1))\) on \(s^{2n}\).
Thus a ratio at least 2 gives \(K\ge(A+B)/36\) even with the
weaker TV bound, and ratio at least \(7/3\) gives
\(K\ge2(A+B)/25\) by (3).

## 2. Eliminate the other collision shapes

Write \(S=A+B,\ a=\mathbb E S\). A pair differing only at tick 3
has ratio at least 2; (2) gives deficit at least
\(1/(4\cdot36)-(1/72)^2\). For first divergence at tick 2
let \(B_1\) be the likelihood of the common first response.
At each point either the complementary second agreements are
cancelled by opposite third agreements, so
\(S=(y+z-2yz)B_1\le .4 B_1\), or the ratio is at least \(7/3\).
Consequently \(K\ge(2/25)(S-.4B_1)\), and (2) gives
\[
 (2/25)(1/4-.4/2)-(1/25)^2=.0024.
\]
Both bounds exceed \(183/100000\).

For a pair differing at tick 1, orient the paths separately at each
hidden point: the first agrees with the noiseless first digit, the
other does not. Denote agreements at tick 2 by \(i,i'\) and at tick 3
by \(k,k'\). Let \(B_2\) be total likelihood of the two targeted
two-bit prefixes and \(b=\mathbb E B_2\). The four patterns with
equal total agreement count \(1+i+k=i'+k'\) are:

| Type | \(i,i',k,k'\) | \(S\) | \(B_2\) | \(K\) | Count |
|---|---|---|---|---|---|
| \(2+\) | 0,1,1,1 | \(d(1-z)\) | \(d\) | \(jS\) | 2 |
| \(2-\) | 0,1,0,0 | \(dz\) | \(d\) | \(jS\) | 1 |
| \(3+\) | 1,1,0,1 | \(e(1-y)\) | \(1-y\) | \(h_3 S\) | 2 |
| \(3-\) | 0,0,0,1 | \(ey\) | \(y\) | \(h_3 S\) | 1 |

Every other pattern has ratio at least 2. At the equal quarter triple
it is at least 3. On the cube it loses at most a factor
\((1.004/.996)^3\), and on the long segments at most \(9/7\)
from changing a single read.

With at most six labels, either a same-first-digit pair has merged,
or two disjoint first-diverging pairs have. For each hidden point,
flip words and response words correspond bijectively, even under
feedback: simulate commands on successive responses in either
direction. There are exactly three paths of count 2. Both pairs
therefore cannot simultaneously occupy equal-count 2 rows. Those
rows have \(S\le .30\); equal-count 1 rows have \(S\le9/80\).
Hence \(K_1+K_2\ge(S_1+S_2-33/80)/36\). The joint nominal mass
is \(1/2\), so (2) gives
\[
 (1/2-33/80)/36-(1/72)^2 >183/100000 .
\]
No choice of different adaptive questions can escape this bound.

**The earlier widths are necessary too.** If a single label remains
after the first read, all first-read capacity is lost. If at most three
labels remain after the second, choose a merged pair of the four prefixes.
The same identity applies with four leaves. For two prefixes sharing
a first bit the ratio is at least 2; otherwise either their two agreements
cancel, giving \(S=d\le2/5\), or their ratio is at least 2.
Thus in every case \(K\ge(S-2/5)/36\). The nominal pair mass is
\(1/2\), so the two-read loss is at least
\((1/2-2/5)/36-(1/72)^2>183/100000\).
A skip cannot improve this. By the conditional channel bound an
additional read can contribute at most its own capacity. Therefore the
displayed positive tolerances require both earlier widths 2 and 4,
even if later storage is unrestricted.

## 3. The supporting planes give the value

Coarsen the seven classes into the merged pair, the two remaining
siblings of the targeted prefixes, and the four off-prefix paths.
Their probabilities are
\(Y=(a,b-a,1-b)\), reference \(Y_0=(1/4,1/4,1/2)\).
The first KL in (1) is at least \(D(Y\|Y_0)\), with equality when
singleton probabilities agree within each group.

On the four displayed rows
\[
 K\ge uS+vB_2+w. \tag{4}
\]
Face A is tight on \(2+,2-,3+\); on \(3-\) the slack is
\((h_3-j)ey-v(y-d)\ge0\). Face B is tight on \(2+,3+,3-\);
on \(2-\) the slack is \(kde(1-2z)/(1-z)\ge0\), with \(k\) now
the face coefficient in the theorem. In the cube
\(d,e\in[.373,.377]\), \(j,h_3\le1/30000\) by (3),
\(0\le u\le .0001,\ |v|\le2/30000,\ w\le0\).
Even the smallest unmatched cost exceeds \(.03/36\), so (4)
holds on all 16 patterns. On the longer segments set
\(t=p+r-2pr=.25+r/2\) and \(J=D_0((r-p)/t)\le1/120\)
by (3), since \((r-p)/t\le1/8\).
On order \(p,p,r\) we have \(u=0,v=2tJ,w=-3v/8\); unmatched
cost is at least \(B_2/144\) since \(S\ge B_2/4\), enough.
On order \(p,r,p\), \(u=2J,v=-3J/4,w=0\), also enough.

Consequently our lower bound is \(D(Y\|Y_0)+ua+vb+w\).
Let
\[
 Y^*=(a^*,b^*-a^*,1-b^*)=
 \frac{(\exp(-u-v),\exp(-v),2)}{\exp(-u-v)+\exp(-v)+2}.
\]
Direct expansion gives the bound as the boxed expression plus
\(D(Y\|Y^*)\). Thus the optimizer must use this tilt within a
first-diverging reduced pair. At \(Y=Y_0\) the cost is strictly higher
off the diagonal \(x=y=z\), since \(u=v=0\) is necessary for
\(Y^*=Y_0\). The remaining issue is **causal realization**, not just
an optimum for a relaxed distribution.

## 4. One finite, causal two-window realization

Target 111 and 011. Work in the initial or inherited posterior CDF
coordinate. Split the coordinate in halves, marked 1 then 0 (the
noiseless first answer). Split each half further in order
\(2-,2+,3+,3-\), with respective lengths \(V/2,U/2,R/2,H/2\).
Use the same list in each half. The letters here denote nonnegative
mixture weights summing to 1. Read 1 is membership in the first half.
At reply \(c\), call half \(c\) the matching half.

| Command after prefix | Matching half | Other half |
|---|---|---|
| \(c\) | only \(3+\) | all except \(3-\) |
| \(c1\) | only \(2+\) | all except \(2-\) |
| \(c0\) | use a median of the actual posterior at \(c0\), across both halves | |

Each union needs at most two intervals. A zero weight makes an empty
bin. Precompute all commands on the finite tree, storing the received
prefix as a label up to the last step; coalesce just the target pair.
By the table, symmetry of the halves and the median choice, **each**
target path has probability \(a/2\), each sibling \((b-a)/2\), and
each other path \((1-b)/4\). Thus the coarsening costs no KL. To get
any desired nearby \((a,b)\), in particular the Gibbs tilt, take:

- A: \(H=0,\ R=(b-d)/(1-y-d),\
 U=(a-Re(1-y)-(1-R)dz)/(d(1-2z)),\ V=1-U-R.\)
- B: \(V=0,\ U=(a-eb)/(d(1-z-e)),\
 R=(b-Ud-(1-U)y)/(1-2y),\ H=1-U-R.\)

Indeed \(b=(U+V)d+R(1-y)+Hy\) and
\(a=Ud(1-z)+Vdz+Re(1-y)+Hey\). Only the supporting rows are used.
To check positivity in the cube, the coefficient bounds above imply
\(.249\le a^*\le .251,\ .499\le b^*\le .501\)
(e.g. \(1-q\le e^{-q}\le1/(1+q)\) for \(|q|<1\)).
A gives \(.322\le R\le .345\) and
\((1-R)dz+Re(1-y)<a<(1-R)d(1-z)+Re(1-y)\).
B gives \(.42\le U\le .47\) and
\(Ud+(1-U)y<b<Ud+(1-U)(1-y)\). Each displayed strict inequality
follows even using these loose end bounds.

On the longer A segment \(a^*=b^*/2,\ b^*=1/(1+\exp v)\in[.497,.5]\);
substitution gives \(U=1/2,\ R=(b^*-.375)/.375,\ V=.5-R\).
On the longer B segment \(\exp(-5J/4)\in[.989,1]\) and
\(\exp(3J/4)\in[1,1.007]\), hence
\(a^*\in[.246,.251], b^*\in[.497,.503]\).
Then \(.38<U<.47\) and \(Ud+(1-U)y<b<Ud+(1-U)(1-y)\).
These estimates also work for \(Y_0\). That balanced feasible choice
costs at most \(\max(j,h_3)/4\) on the cube and exactly \(tJ/4\)
or \(J/8\) on the long A or B segments. These bounds are strictly
below \(183/100000\); the other collision shapes and skips eliminated
above cannot beat the constructed optimum.

The CDF pullback preserves the interval count up to null sets. The
decoder is the posterior given the final **label**, integrating the
two target histories, never a decoder with access to the erased digit.

## 5. The local phase diagram

Around \(p=.25\), let \(\delta=\max_i|p_i-p|\).
By (3), \(j=(32/9)(x-y)^2+O(\delta^3)\), and similarly for \(h_3\).
The tilt improves the balanced value by \(O(\delta^4)\):
expand the logarithm of the normalizer at zero coefficients.
Substitution into the two faces gives
\[
 L_7=\frac19\min\{5(x-y)^2+3(x-z)^2,\,
                         4(x-y)^2+4(x-z)^2\}+O(\delta^3).
\]
The face switch is exact in \(j,h_3\); replacing it by the leading
quadratics in this expansion changes the value by at most
\(O(\delta^3)\). In particular the diagonal has zero deficit, not a
positive uniform seven/eight separation. For \(0<|r-p|\le .001\),
order \(p,p,r\) costs at most \(.09425J\) by the balanced choice;
order \(p,r,p\) costs at least
\(2(a^*-.375b^*)J\ge .12225J\). Thus moving the same perturbation
one slot earlier costs more than \(J/40\), however small it is.
