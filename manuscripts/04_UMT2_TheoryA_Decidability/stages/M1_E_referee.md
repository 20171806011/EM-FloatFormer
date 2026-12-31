# E referee report — one symmetric score, metric prices, and fixed thresholds

**Scope.** I read *EMFA_E.typ*, SHA-256
`d6dba9970d9073d4806468d44ccb13ae662ad5575f8df312a9f3be694ea31d6b`,
62,533 bytes, in the pinned source archive. Numbers below refer to its UTF-8
source lines, not to PDF pages. This is an independent mathematical audit of
that draft, **not** a review of another referee's conclusions, a proof-assistant
check, or a second proof of the named external hardness theorem. No inference
below uses U, M, J, a training experiment, or a finite numerical replay as a
hardness premise.

**Verdict.** The finite-test-to-risk transformation, including the one-sided
constraint, entropy regularization, and small-margin fixed-threshold scaling,
survives my checks. I found no fatal internal defect. The exact interface is
important:

* Unapproximability of the *finite permutation test value* suffices for E's
  fixed-additive-error obstruction. A **computable halting separation** for
  that value is the additional input for its many-one completeness claims.
  Neither input is proved in E itself.
* The reduction uses all block lengths, deterministic encoding, randomized
  decoding **after seeing the entire query word**, worst case over the pair of
  words, and expectation of **total** loss. Altering this model is not licensed
  by the reduction.
* Symmetry only requires the posterior functional to be invariant. It need not
  give one global action permutation independent of the query. The fixed-rate
  reduction keeps a positive **instance-dependent** gap, not one universal
  constant at a fixed comparison rate.
* This report verifies the source inequalities, not any assertion that a
  specific fixed rational matrix has a noncomputable rate. It does not infer
  exact equality hardness or second-level completeness from a strict cut.

## 1. Dependency ledger

Lines 1–86 are layout/macros. Lines 87–112 announce E and the road map; they
are discharged by §§21–22 and 28, not used as hypotheses. Section ranges
below include heading and adjacent explanatory lines. Page breaks and blank
trailing lines carry no mathematical assumptions.

| Section, lines | Claim checked | Immediate mathematical inputs |
|---|---|---|
| 01, 115–138 | limit, posterior test, transitive covering, upper enumeration | finite games, product, union bound |
| 02, 141–156 | finite permutation test and external interface S | named external result, **not** derived from §01 |
| 03, 159–174 | zero-score / pressure sandwich via two endpoints | 01, Shannon bound on collisions |
| 04, 177–193 | cyclic transitive lift within one bit | 03 notation, base-eight sums, Hamming balls |
| 05, 196–216 | formal names, three columns, markers, free bits | 02 notation |
| 06, 219–242 | one rational signed local score | 05 |
| 07, 245–263 | zero-score witness, truncation, fixed-marker count | 02–06, entropy chain rule |
| 08, 266–285 | Lemma 1: a one-bit conditional gain | elementary covariance |
| 09, 288–309 | logarithmic conditional output entropy | 06–08 |
| 10, 312–329 | fresh low-covariance conditioning and uniform kernels | 07–09 |
| 11, 332–353 | complement and independent inner-product estimates | 06, 08, 10 |
| 12, 356–376 | Lemma 2: noise inequality and degree bound | orthogonal signs, induction, duality |
| 13, 379–401 | tail by shared sampled indices | 06, 10–12 |
| 14, 404–421 | first-level energy, linear row rounding | 06, 10–13 |
| 15, 424–445 | weighted positive excess of selected coordinates | 06, 10–11, 14 |
| 16, 448–468 | repair to permutations, absorb the small score | 05–06, 14–15 |
| 17, 471–489 | sparse thinning, one-sided bilinear test and fixed-point test | 06, 10, 14–16 |
| 18, 492–512 | complementary totals, cut bounds, recovery of constituent matrices | 05–06, 17 |
| 19, 515–535 | genuine action, indicators, pressure upper bound | 02, 05–07, 09, 17–18 |
| 20, 538–561 | effective dimension and vanishing normalized error | 07–19 |
| 21, 564–582 | general gap hardness and upper cut | 01–04, 07, 19–20, S |
| 22, 585–606 | cyclic form, diameter version | 01, 03–04, 07, 19–21 |
| 23, 609–627 | F: existence of *some* fixed error | 03–04, 21–22 |
| 24, 630–649 | Lemma 3: scaled instance, upper bound | 01, 03, 22 |
| 25, 652–672 | Lemma 4: sharp enough entropy/collision loss | binary entropy |
| 26, 675–698 | large-fiber estimates | 24–25 |
| 27, 701–726 | common projection and Lemma 3 lower bound | 01, 03, 24–26 |
| 28, 729–751 | G: fixed positive threshold | 01–04, 07, 19–20, 22–27, gapped S |
| 29, 754–771 | zero-rate LP; shrinking errors | 01 for zero; 28 for obstruction |
| 30, 774–789 | four-point witness and sharp rectangle factor | 02, 05–08, 18 |
| 31, 792–814 | six parameter rows, finite checks | 06, 09–20, 30 |
| 32, 817–835 | evidence/claim boundaries, literature | no new reduction premise |

The objects named “test”, “score”, “metric” and “risk” are distinct. In
particular a single local signed score is **not** a loss row; it is converted
into nonnegative metric losses by §§03–04 or §§24–27. The symbols \(B,J,L,D\)
are reused in the source; they have local scopes below. All unqualified logs
are base two.

## 2. Operational and hardness interfaces

**§01, 118–129.** Let \(F\subset X^n\) be nonempty. For fixed query \(v\),
list the loss vectors over \(F\) of all deterministic action words. Mixing
them gives their convex hull. A simultaneous bound \(c\) exists if and only
if \(c\mathbf 1\) belongs to this hull plus the nonnegative orthant. If it
does not, project \(c\mathbf 1\) onto that closed convex set. The vector
from \(c\mathbf 1\) to the projection separates strictly: differentiate the
squared distance towards any point of the set. Its coordinates are
nonnegative since the set is upward closed. Normalize it to have sum one.
The result is a distribution \(\mu\) on \(F\) against which **every** action
word costs more than \(c\). Conversely any such distribution certifies
infeasibility. This proves the finite minimax step including equality.

The decoder may prescribe a separate distribution for every \(v\), so the
relevant condition is
\[
 \max_v\max_{\mu\in\Delta F}\sum_i\min_a
       \sum_x\mu_i(x)\rho(x,v_i,a)\ \le nd.
\]
The maxima commute; for fixed \(\mu\) the outer choice of \(v\) is
coordinatewise. This gives \(\max_\mu\sum_i g(\mu_i)\), **not**
\(\sum_i\max_\mu g(\mu_i)\). It does not interchange a minimization in
actions with a maximization in questions. All future converses apply to the
whole fiber, not to a stationary or product subcode. Coupling decoder coins
across coordinates cannot change a sum of expected losses.

**§01, 120–121 and 131–138.** Singleton fibers work for nonnegative budget
after subtracting row minima. A cover becomes an encoder by selecting the
first covering fiber, since feasibility is hereditary. Concatenation gives
\(K_{m+n}\le K_mK_n\); division with remainder by each fixed block length
gives the claimed infimum and limit. Every finite feasibility test can
instead keep one variable per query word and action word in a finite
rational LP. Exhaustive cover search therefore gives the exact integer
\(K_n\). For \(|X|=m\), any feasible family of size \(s\) has a product-group
translate hitting a fixed word with probability \(s/m^n\) under independent
uniform group elements. With
\(\lceil(m^n/s)(1+n\ln m)\rceil\) independent copies the expected number
uncovered is at most \(e^{-1}\). Repeating the given family before covering
removes the subexponential factor. The reverse bound is counting.

**Symmetry clarification.** Only invariance of \(g\) under a transitive
input group is required: push the distribution on the whole family forward.
For equal endpoint prices \(g(p)=\max_{x\ne y}d(x,y)\min(p_x,p_y)\), hence
every metric isometry suffices. An action exchange may depend on the
question. It would be incorrect to demand one global exchange as a
consequence of an isometry: on \(\mathbb Z/4\), translation by \(1\) squared
swaps endpoints in the fixed pair \(\{0,2\}\), whereas a permutation of two
action names squared is the identity. This stronger assertion is neither
needed nor used. Constant-one refusal is dominated. The produced alphabets
have at least two letters; one may omit the vacuous one-letter no-query
case.

**§02, 144–156.** The transformation needs a finite list \(W_0\) of words
in generators and formal inverses, a rational table \(0\le h\le1\), and
\[
 v=\sup_{n,\pi_s\in S_n} n^{-1}\sum_{i=1}^n
 h\big((1_{\pi_w(i)=i})_{w\in W_0}\big).
\]
A finite distribution of finite Boolean tests of stabilizer membership
becomes exactly this table by taking the union of the probed words and
averaging the indicators. A finite action on a uniform point has exactly the
displayed statistic. A supremum of such actions does not require attainment.
This translation is elementary; the external source of undecidability itself
is not a finite script check. Distinguish:

* **S-value**: no uniform arbitrary-precision algorithm for this value.
* **S-gap**: there is a total effective map from machines to tests and
  rational \(0<\lambda\le1\) with \(v=1\) on halting and
  \(v\le1-\lambda\) otherwise.

Where S-gap is used it is explicitly indicated below. Knowing only the
existence of an invariant object not approximable by finite actions would
give neither of these computational conclusions by itself. If test
probabilities require rationalization, uniform payoff error \(\lambda/16\)
changes the supremum by at most \(\lambda/16\). Taking
\(\epsilon_A+7/A<\lambda/8\) preserves the same comparison centers and
gives strict margins exceeding \(A\lambda/4\) in §21 and
\(pA\lambda/4\) in §28. For an extra absolute error \(e_0\) in §21, take
\(\epsilon_A+(e_0+7)/A<\lambda/8\). No such fixed-error guarantee is
implied at the fixed comparison rate of §28.

## 3. One signed score to an honest metric risk

**§03, 162–168.** Write
\(\Psi(F)=\max_{u,v\in F}\sum_i W(u_i,v_i)\),
\(P_W=\sup_{n,F}(\log|F|-\Psi(F))/n\), and \(A_W(0)\) for the supremum
of \(\log|F|/n\) subject to \(\Psi=0\). Diagonal zero and repetitions imply
\(0\le A_W(0)\le P_W\le\log|X|\). For \(|W|\le B\), \(J\ge5B\), attach
\(2^J\) tags and give distinct augmented letters price
\((J+W(x,y))/(2J)\). Equal augmented letters have distance zero. The ratio
of maximum to minimum nonzero distance is at most \(3/2\); this proves the
triangle inequality, including near-coincident tags. Nonzero prices differ
from \(1/2\) by at most \(B/(2J)\); choose a strict bound for the required
open neighborhood. Scaling all costs by \(4J\) makes the budget \(J\).

**§03, 170: arbitrary-posterior check.** Fix any queried augmented pair
with base letters \(x,y\) and smaller probability \(t\). Select mass \(t\)
from each endpoint, splitting atoms if necessary. For two independent draws
from this posterior, with projected letters \(X_1,X_2\),
\[
 \mathbb E W(X_1,X_2)\ge 2t^2W(x,y)-(1-4t^2)B.
\]
Hence
\[
 J+2\mathbb E W-2t(J+W(x,y))
 \ \ge\ (1-2t)\{J-2tW(x,y)-2(1+2t)B\}\ \ge0.
\]
This holds even for \(x=y\). It upper-bounds the risk of **every** query.
For an arbitrary distribution on the extended family draw two independent
*whole words*, not independent coordinates. Their projected pair has total
score at most zero whenever the original family has \(\Psi=0\). Summing
the bound proves feasibility with all tags free. By §01,
\(R\le\log m-A_W(0)\) for a transitive base of size \(m\).

**§03, 172–174: converse.** For any feasible family, group all tags for a
base word \(u\) into \(Z_u\), and put
\(d_u=nJ-\log |Z_u|\). For augmented words over \(u,v\), the equal two-word
posterior costs exactly \(J+W(u_i,v_i)\) at unequal augmented letters and
zero at equal letters. At equality the omitted charge is \(J\), since
\(W(x,x)=0\). Draw tags independently from the two uniform fibers,
including when \(u=v\). At each coordinate the collision probability is
bounded by the mean of the two largest marginal atom sizes. If \(m_i\) is
one such maximum, \(Jm_i\le J+1-H(Z_i)\) by isolating that atom. Thus
\(\sum_i Jm_i\le d_u+n\) by entropy subadditivity. It follows that
\[
 \sum_i W(u_i,v_i)\le(d_u+d_v)/2+n .
\]
Among words with \(k=\lceil d_u/n\rceil\) this bounds the score by
\(n(k+1)\); there are at most \(2^{n(P_W+k+1)}\) base words and at most
\(2^{n(J-k+1)}\) extensions per word. The \(J+1\) classes are fixed before
\(n\to\infty\). Counting gives \(R\ge\log m-P_W-2\). This uses only the
two-word necessary condition; the forward proof did **not** assume that
such a condition is generally sufficient.

**§04, 180–182: no modular alias.** Let \(m=8^{m_0}\), with
\(S=\{8^j:0\le j<m_0\}\subset\mathbb Z/m\). A sum of at most three chosen
powers is less than \(m\) and its base-eight digits are the multiplicities.
A nonzero difference therefore has a unique ordered representation
\((a,b)\). Translate a bad-pair-free set to contain zero. For two nonzero
differences \((a,b),(c,d)\) whose difference is \((f,g)\), equality of
the multisets \(\{a,d,g\}=\{b,c,f\}\) forces \(a=c\) or \(b=d\):
otherwise neither \(a\) nor \(d\) can match \(b,c\), leaving only one
slot \(f\). If two ordered pairs share the first but not the second index,
all other pairs must share that first index, and conversely. The points
are therefore in a translate of \(S\) or \(-S\); reflection preserves
scores by symmetry. The embedding realizes the original zero-score families.

**§04, 184–193: approximate copies.** Write \(W'\) for the translated
table with bad-pair penalty \(D_0\). Families with
\(\Psi'>n\log m\) cannot improve pressure. For the others, two independent
uniform words have bad probabilities \(b_i\) with
\(D_0\overline b\le\log m+B\). At coordinate \(i\), atoms of probability
strictly greater than \(\sqrt{b_i}\) form a bad-pair-free set. Choose one
copy containing them, arbitrary if empty. Average omitted mass is at most
\(t=m\sqrt{(\log m+B)/D_0}\). At least half the words have at most \(2nt\)
exceptions. Project these back using the fixed copies, arbitrarily filling
exceptions. Each preimage lies in a radius-\(2nt\) Hamming ball about the
canonical lifted word. For \(0<z<1/2\), such a radius-\(nz\) ball has
size at most \(2^{n f_m(z)}\), \(f_m(z)=h_2(z)+z\log(m-1)\): assign each
position mass \(1-z\) at its center and \(z/(m-1)\) elsewhere. Every word
in the ball has probability at least \(2^{-nf_m(z)}\).
Each projected pair changes score upward at most \(2B\) on each of at
most \(4nt\) positions. Thus the normalized payoff is at most
\(P_W+f_m(2t)+8Bt+1/n\). Apply the same argument to independent powers
of the original family, preserving the per-letter score maximum, to remove
\(1/n\). Choose \(D_0\) so \(2t<1/2\) and \(f_m(2t)+8Bt<1\). This is
effective by bounding \(h_2(z)\le z(\log(1/z)+2)\) with a dyadic upper
radius. Consequently
\[
 A_{W'}(0)\ge A_W(0),\quad P_{W'}\le P_W+1,\quad
 3m_0-P_W-3\le R(1/4)\le 3m_0-A_W(0).
\]
No equality of zero-score and pressure exponents is asserted.

## 4. Finite action to one signed score

**§05, 199–216.** Use a finite set \(O\) of **formal names**, including
the empty word \(1\), each generator and formal inverse, and all prefixes of
test words. The checks \(u=u\cdot1,\ 1=s s^{-1}\), and every last-letter
prefix recursion are sufficient; there is no assumption that the tested
names already satisfy group laws. Pad with a dummy generator and dummy
test when necessary. Let \(\ell=|O|\), \(s=3(\ell-1)\), and \(A\) a
positive multiple of the denominators of \(h\). Per original position
there are \(M\) bits in each column \(F_{u,r}\), \(r=1,2,3\). In a
length-\(n\) word, \(N=Mn\). Columns for \(u=1\) are raw. For each
test word \(w\), the marker supplies two colors \(c_w,b_w\) in a
three-color alphabet and \(I_w=1_{c_w=b_w}\). Repeat each marker \(M\)
times when indexing small positions. There are \(q=9^{|W_0|}\) marker
choices per original position, and exactly \(A h(I)\) free bits at that
position. In particular the alphabet cardinality is
\[
 |Y|=2^{3\ell M}\sum_{\text{markers }J}2^{A h(I(J))},
\]
a finite integer independent of \(n\).

**§06, 222–242.** For a pair of records, \(f_{u,r}\) is the XOR of their
columns, \(x_r=f_{1,r}\), and \(t_{u,r,i}\) is the proportion of ones in
block \(i\) of that difference column. Normalize inner products by \(N\).
Give the \(s\) outputs distinct weights \(a_\nu=1,2,\ldots,2^{s-1}\)
(powers of two), sum \(C\). Let
\[
 D(t)=t-20(t-9/10)_+,\quad
 U=\sum_{\nu=(u,r)}a_\nu\,\overline{D(t_{u,r,i})-D(t_{1,r,i})}.
\]
The bar averages over \(i\). The slopes of \(D\) are \(1,-19\);
\(-1\le D\le1,\ D(1)=-1,\ D(t)\ge-t\), and
\(0\le t-D(t)\le2\,1_{t>9/10}\).

Independently weight the following terms by distinct powers of two, sum of
weights \(B\), to form \(V\):
\[
 \begin{split}
 &\langle f_{u,1},f_{v,r}\rangle-\langle f_{w,1},x_r\rangle
       &&(u=vw,\ r=2;\ \text{also }r=3\text{ for }u=u\cdot1),\\
 &\langle1_{b_w=j} f_{w,1}, f_{w,2}-f_{w,3}\rangle
 -\langle1_{c_w=j} x_1,x_2-x_3\rangle
       &&(w\in W_0,\ j\text{ a color}).
 \end{split}
\]
Let \(Z=\sum_w\langle I_w,f_{w,1}\mathbin{\mathrm{xor}}x_1\rangle\).
Color terms and \(Z\) vanish locally where the markers differ. Write
\(d_H\) for normalized Hamming distance. The one score average is
\[
 \Omega=(3C+2)d_H(J,J')/\tau+Z+U+\xi V .
\]
It is a rational average of **single-letter** quantities, including the
piecewise-linear \(D\) taken *inside* each letter, symmetric and zero on
the diagonal. \(|U|\le2C,\ |V|\le2B,\ Z\ge0\). A difference bit changed
in a term of \(V\) costs at most one per occurrence before normalization:
a product with a signed difference has factors in \([-1,1]\), and the
shared factor of a signed difference has coefficient of magnitude at most
one. There are at most six difference slots per term, counting duplicates.

**§07, 248–257: exact completeness.** Take \(0<\tau<1/4\) and
\(0<\xi\le1/(48B)\) as set later. The actual table \(W\) is the local
score multiplied by a common denominator \(L\) large enough that
\(L\tau\ge\log |Y|\). For a finite action on \(n\) points, let
\((P_\pi z)_i=z_{\pi^{-1}(i)}\), so \(P_\pi P_\sigma=P_{\pi\sigma}\).
Each \(\pi_u\) permutes whole \(M\)-bit groups. Take arbitrary raw
columns; the output for \(u\) is \(P_{\pi_u}\) of its own raw column.
On each nontrivial cycle of \(\pi_w\) choose a proper three-coloring
(alternate two colors, with a third at the end if the length is odd).
Set \(b_w=P_{\pi_w}c_w\). Then \(I_w\) is exactly the fixed-point
indicator. Use the same markers on the entire family. For every record
pair, the \(D\)-lists are permuted, the composition terms cancel by
\(P_{\pi_u}^TP_{\pi_v}=P_{\pi_w}^T\), and the masked inner products
cancel by transporting the colors. The fixed-point XOR vanishes on its
support. All pairs have score zero and all free bits remain free.
Thus
\[
 3M+Av\le A_W(0)\le P_W
\]
by taking a supremum, even if \(v\) is not attained.

**§07, 259–263: preliminary soundness.** A family with \(\log|F|<3N\)
or \(\Psi(F)>n\log|Y|\) already has payoff at most \(3M\). Otherwise
**every** pair satisfies \(\Omega\le\tau\). Hence
\[
 d_H(J,J')\le \tau(\tau+2C+2\xi B)/(3C+2)\le\tau.
\]
All marker words lie in a ball; choose \(\tau\) so \(f_q(\tau)\le1\).
Keep the largest class of equal markers and sample uniformly in it.
With \(R_0\) the raw columns, \(Y_0\) the output columns, \(r_0\) the
mean test score of these fixed markers, the original family satisfies
\[
 \log|F|\le n+H(R_0)+H(Y_0\mid R_0)+n A r_0.                 \tag{1}
\]
This is the chain rule and the count of possible free bits, not
independence of outputs and free bits. All future conditional samples
remain in this same family.

## 5. Two different conditioning procedures

**§08, 269–285: Lemma 1.** Work inside any conditional cell. Let a group
of \(M\) output signs be \(S=(S_h)\) and \(Y=S/\sqrt M\), with mean
\(m\), covariance \(\Sigma\), and \(\rho=\operatorname{tr}(\Sigma^2)\).
For an independent copy \(Y'\), \(Y^TY'=1-2t\), so
\(\mathbb E t=(1-\|m\|^2)/2\). Revealing \(S_j\) increases the expected
squared conditional mean by at least
\(M^{-1}\sum_h\operatorname{Cov}(S_h,S_j)^2\), by Cauchy–Schwarz and
\(\operatorname{Var}(S_j)\le1\). The average of this lower bound over
\(j\) is \(\rho\).

Write \(p=\Pr(t>9/10)\),
\(b=\Pr((Y-m)^Tm<-1/4)\). Expand \(Y^TY'\) around \(m\).
On the event \(Y^TY'<-4/5\), at least one of the three nonconstant
terms is less than \(-1/4\). The centered product has second moment
\(\rho\) by independence, so \(p\le16\rho+2b\). Revealing the indicator
in the definition of \(b\) increases expected squared conditional mean by
at least \(b/16\): on that event the conditional mean has distance at
least \(1/4\) from \(m\), since \(\|m\|\le1\). Thus one binary variable
achieves at least \(\max(\rho,b/16)\ge p/48\). It may be a computed bit,
not necessarily one original sign. Choices are deterministic functions
of the current conditional law. Revealing all \(ns\) choices at once
cannot reduce any group's expected gain (conditional Jensen), and costs
at most \(ns\) bits without transmitting indices.

**§09, 291–303: compress the conditional outputs.** Start **with**
\(D_0=R_0\). At step \(j\), independently sample two records given
\(D_j\), and write \(T_j,Q_j\) for the averages of \(t,1_{t>.9}\)
over positions and conditions, **summed** with output weights. The
raw differences vanish. Then
\(\mathbb EU\ge T_j-2Q_j\). Every surviving product in \(V\) contains
a changed output bit, whose expected normalized count is at most \(T_j\)
for each output because \(a_\nu\ge1\). Even the loose bound
\(\mathbb E|V|\le12B T_j\) suffices. Hence
\[
 T_j/2\le\tau+2Q_j,\qquad
 T_{j+1}\le T_j-Q_j/96
          \le(1-1/384)T_j+\tau/192 .
\]
The second bound uses half the squared-mean gain. The stationary residual
is \(2\tau\). With \(k=384\lceil\log(C/\tau)\rceil\),
\((383/384)^{384}<1/2\), \(T_0\le C\), hence \(T_k\le3\tau\).
For a conditional sign with probability \(p\), its smaller atom is at
most \(2p(1-p)\), the conditional independent disagreement probability.
The averaged smaller atom is thus at most \(3\tau\) **for each output**.
For \(3\tau\le1/2\), entropy concavity and subadditivity give
\[
 H(Y_0\mid R_0)\le nL_0,\qquad L_0=s k+sM h_2(3\tau).
\]
Here the \(nsk\) revealed bits have been charged; the rest is the sum of
conditional sign entropies.

**§09, 305–309.** Using (1), \(\log|F|\ge3N\), and \(r_0\le1\),
\[
 H(R_0)\ge3N-n(A+1+L_0),\qquad
 \log|F|/n\le3M+A r_0+1+L_0.                              \tag{2}
\]

**§10, 315–320: restart.** Begin again with the fixed-marker law and
**no** prior observations. In what follows \(\mathrm{av}\) means the
group average with weights \(a_\nu/(nC)\), and expectations also average
over the current condition unless specified. Do \(K\) rounds taking the
\(\rho\)-gain sign of Lemma 1. The weighted expected squared conditional
means are in \([0,1]\), so before one of the rounds the information \(D_*\)
then available satisfies
\[
 \mathrm{av}\,\mathbb E\rho\le 1/K,\qquad
 H(R_0\mid D_*)\ge3N-N\delta,\quad
 \delta=(A+1+L_0+sK)/M .
\]
The second inequality follows from (2) and \(H(D_*)\le nsK\). The initial
squared means need not vanish. These new bits affect only \(\delta\);
charging them again to (2) would break the eventual scaling.

**§10, 322–329: one kernel per condition.** Given any positive-probability
value of \(D_*\), draw the \(3N\) raw bits in sequence from their true
conditional distribution. At each step couple the conditional probability
\(p\) to a fresh fair bit with mismatch \(|p-1/2|\). Keep the latter bit
fair even given both past sequences. This produces a uniform cube input
\(X=(X_1,X_2,X_3)\), with each \(X_r\) an independent \(N\)-bit word.
The chain rule and \(1-h_2(p)\ge2(p-1/2)^2\) (compare second derivatives)
give
\[
 \mathbb E\sum_r d_H(X_r,F_{1,r})
 \le N^{-1}\sqrt{3N\cdot N\delta/2}=e=\sqrt{3\delta/2}.
\]
Complete the record conditional on the raw word. Disintegrating this finite
joint law yields a fixed kernel from \(X\) to a record at each value of
\(D_*\). Future input pair laws may depend on \(D_*\) but **both marginals
must be uniform conditional on it**. Draw the two kernels independently
given the pair and the common condition. Each one-sided marginal is
unchanged, and every pair still meets the pointwise score bound. Neither
the chosen condition variable nor the kernel is reoptimized for each
direction.

## 6. Moving from independent to correlated directions

**§11, 335–345: complement.** Set \(X'=\overline X\) bitwise. Let
\(S=C\,\mathrm{av}\,\mathbb E(1-t)\) for the output groups. The raw
columns have total matching fraction in expectation at most \(2e\).
As \(D(1)=-1,\ D(t)+1\ge1-t\), Lipschitz comparison on the raw side gives
\(\mathbb E U\ge S-40Ce\). The all-ones difference has \(V=0\); counting
the at most six slots in a term gives
\(\mathbb E|V|\le12B(S+2e)\). Absorbing the \(S\)-term yields
\[
 S\le h_0=2(\tau+(40C+1)e).
\]
For any two signs with the same conditional mean \(a\), their agreement
probability is at least \(|a|\ge a^2\), regardless of dependence. Thus
\(w_0=\mathrm{av}\,\mathbb E\|m\|^2\le h_0/C\).

**§11, 347–353: independent draws.** Return to conditional independent
inputs. For \(L=Y^TY'\) the independent copies have
\[
 \mathbb E(L^2\mid D_*)=\operatorname{tr}((\Sigma+mm^T)^2)
 \le\rho+2\sqrt\rho+\|m\|^2,
\]
since \(\|\Sigma\|_{\rm op}\le\sqrt\rho\) and \(\|m\|\le1\).
Consequently \(\mathrm{av}\,\mathbb E L^2\le
q_0=1/K+2/\sqrt K+h_0/C\). This is **not** yet a bound under noise.

**§12, 359–376: Lemma 2.** In the orthonormal basis \(\chi_S\) of
products of uniform signs, induction on dimension gives
\(\|f\|_4^2\le\sum_S 3^{|S|}\widehat f(S)^2\). Indeed
\(f=u+xv\) has fourth moment \(\mathbb E(u^4+6u^2v^2+v^4)\),
bounded by \((\|u\|_4^2+3\|v\|_4^2)^2\) via Cauchy–Schwarz.
For \(T_r\chi_S=r^{|S|}\chi_S\), \(T_{1/\sqrt3}\) therefore contracts
\(L^2\) to \(L^4\), and by self-adjointness and Hölder contracts
\(L^{4/3}\) to \(L^2\). For product sign pairs with correlation \(1/3\)
at each bit, \(\mathbb E f(X)g(X')\) is the inner product of these
two smoothed functions. For \(0\le f,g\le1\) it is at most
\((\mathbb E f\,\mathbb E g)^{3/4}\). Also
\(\|f\|_4\le3^{d/2}\|f\|_2\) up to degree \(d\).

**§13, 382–401.** Choose \(j\) independent indices **with replacement**
within a group, the same indices on both sides. Condition on the indices,
group and \(D_*\); write \(p_a\) for the single-side pattern probabilities.
For independent inputs the collision probability is \(\sum_a p_a^2\).
Averaging over indices given two outputs, it is
\(((1+L)/2)^j\), a function of Lipschitz constant at most \(j/2\).
Thus the averaged collision probability is at most
\(2^{-j}+(j/2)\sqrt{q_0}\). For noise-coupled inputs the patterns still
have marginal \(p\); applying Lemma 2 to **conditional probabilities**
of patterns gives opposite-pattern probability at most
\[
 \sum_a (p_a p_{-a})^{3/4}\le\sum_a p_a^{3/2}
          \le\sqrt{\sum_a p_a^2}.
\]
But conditional on \(t>9/10\), sampling the indices gives opposition with
probability at least \((9/10)^j\). Jensen therefore yields
\[
 \mathrm{av}\,\Pr(t>9/10)\le
 b=(10/9)^j\sqrt{2^{-j}+(j/2)\sqrt{q_0}}.
\]
This controls the loss from replacing \(D\) below by \(t\) by \(2Cb\)
on the output side. The raw side needs only \(D(t)\le t\).

## 7. Rounding while the small term is still present

**§14, 407–414.** For each condition value choose, for each output, a
signed coordinate permutation from its own raw column, with no restriction
of preserving \(M\)-bit groups. Minimize the maximum over strings of the
expected normalized error under the single-side kernel; the raw strings
are constrained to the identity. Let \(\beta\) be the average of this
minimum over conditions. All minimizers exist by finiteness. At this point
\(\beta\) may be large. For any admissible input coupling, replacing
actual XOR strings by these permuted input XOR strings removes the fixed
signs and changes each slot by at most \(2\beta\) in expected normalized
distance. Thus \(\mathbb EV\) changes by at most \(12B\beta\).
For the noise coupling, replacement makes \(\mathbb EV=0\), because
each product uses two distinct input columns, each changed with probability
\(1/3\), and colors subtract identical expectations. The raw contribution
in \(U\) costs at most \(C/3+2Ce\) in expectation. Allowing two extra
nonnegative reserves \(h_0,4Cq_0\), define
\[
 \theta_0=h_0+\tau+2Ce+2Cb+4Cq_0,\qquad
 \theta=\theta_0+12\xi B\beta .
\]
Then \(C\,\mathrm{av}\,\mathbb E t\le C/3+\theta\).

For a true output sign \(f\), use the Walsh expansion of
\(\mathbb E[f\mid X,D_*]\), not of a deterministic substitute for the
kernel. The sum of coefficient squares is at most one. Independence of
the two kernel draws gives the noise correlation as the sum of squares
weighted by \(3^{-|S|}\). With \(w_1\) the averaged level-one squared
mass, the preceding distance bound implies
\[
 1/3-2\theta/C\le w_0+w_1/3+(1-w_0-w_1)/9,\qquad
 1-w_1\le9\theta/C+4w_0\le13\theta/C.
\]

**§14, 416–421: the needed linear estimate.** For a row let
\(Z_1=\sum_j a_j X_j\) be its degree-one projection in sign notation,
\(A_1=\sum_j a_j^2,\ e_1=1-A_1=\mathbb E(f-Z_1)^2\), and
\(Q=Z_1^2-1\). The \(a_j\) here are Fourier coefficients, not output
weights. Since \(f^2=1\),
\[
 \|Q\|_2^2=\mathbb E[(Z_1-f)(Z_1+f)Q]
 \le\sqrt{e_1}(\sqrt3+1)\,3\|Q\|_2\le9\sqrt{e_1}\|Q\|_2.
\]
This is Hölder with exponents \(2,4,4\) and the degree bounds from §12.
It holds also when \(f\) uses extra kernel randomness. Expanding
\(\mathbb E Z_1^4\) yields
\(\mathbb E Q^2=e_1^2+2(A_1^2-\sum_j a_j^4)\).
Since \(\sum_j a_j^4\le\max_j a_j^2\) and \(1-A_1^2\le2e_1\),
\[
 1-\max_j a_j^2\le(2+81/2)e_1,\quad
 \Pr(\text{error of best signed coordinate})
      =(1-\max_j|a_j|)/2\le22e_1 .
\]
The weighted sum \(\alpha\) of the averaged row errors is at most
\(22C(1-w_1)\le286\theta\le308\theta\). These choices may repeat
coordinates and use the wrong column. A square-root estimate in this
step would not justify the later absorption.

**§15, 427–435: detect repeated uses.** Given a condition, let \(L_i\)
be the weight of all selected rows using input \(i\) across \(3N\)
coordinates. Its target \(T_i\) is the total weight of layers assigned
to that input's column. For one group, \(w_i\) is the fraction of rows
selecting \(i\). Under independent inputs the inner product of the two
selected sign patterns is \(\sum_i w_i X_iX'_i\); its square has expectation
\(\sum_i w_i^2\). Changing one sign on either side changes the square by
at most \(4/M\). Consequently
\[
 \mathrm{av}\,\mathbb E\sum_i w_i^2\le q_0+8\alpha/C.
\]
Now independently flip each input from an arbitrary subset \(J\) of
**one column** with probability \(1/2\). The subset may depend on
\(D_*\), not on the actual draw of \(X\). The selected group difference
\(t'\) has mean at most \(1/2\) and variance
\(\le\sum_i w_i^2/4\); Chebyshev gives
\(\Pr(t'>9/10)\le(25/16)\sum_i w_i^2\le2\sum_i w_i^2\).
No independence among repeated selections was assumed.

**§15, 436–445: charge every replacement.** The expected linear
distance of selected outputs is
\(\mathbb E\sum_{i\in J} L_i/(2N)\). The cost of replacing true output
differences by the selected ones inside \(D\) is at most \(40\alpha\).
The tail cost is at most \(4Cq_0+32\alpha\). The raw term is at most
\(\mathbb E\sum_{i\in J} T_i/(2N)+2Ce\). For \(V\), *separately* use
the best same-column permutations defining \(\beta\), not the repeated
choices. Since only one raw column is flipped, every replaced product
vanishes. Inserting into the same pointwise inequality gives
\[
 \mathbb E\sum_{i\in J}(L_i-T_i)/(2N)\le\theta+72\alpha
 \le22177\theta.
\]
In each column take its entire positive-excess set. Adding the three
bounds gives
\(\mathbb E\sum_i(L_i-T_i)_+\le 133062N\theta\le140000N\theta\).

**§16, 451–466: repair and absorption.** Process remaining layers in
decreasing weight \(a\). Lower weights sum to at most \(a-1\).
At a wrong-column input hit \(h\ge1\) times by this layer, positive excess
is at least \(ha-(a-1)\ge h\). At a correct-column input hit \(h\ge2\)
times it is at least \(ha-(2a-1)\ge h-1\). Thus the number of moves to
fill all missing positions in the target column is bounded by total
current positive excess. There are exactly as many missing positions as
extraneous hits. Each move adds at most \(a\) to total positive excess;
subtracting the repaired layer from both target and load leaves the
difference unchanged. With \(G=\prod_\nu(1+a_\nu)\), the number of edits
in **any** layer is at most \(G\) times initial total excess. This is a
simultaneous bound, not a sum charged to every layer.

The original maximum expected string error is bounded by the sum of
raw errors plus the weighted output error, since each weight is at least
one. The repaired permutations are candidates in the definition of
\(\beta\), so
\[
 \beta\le e+308\theta+140000G\theta\le K_0\theta,
 \qquad K_0=200000G .
\]
Here \(e\le\theta\). Choose \(\xi=1/(48K_0 B)\) **before seeing the
family**. This depends only on the finite test; then
\(\beta\le K_0\theta_0+\beta/4\), hence \(\beta\le2K_0\theta_0\).
The apparent circularity is just an inequality with a coefficient less
than one.

## 8. Extracting the action, including false and missed fixed points

**§17, 474–489.** Use again the optimizing permutations from §14, not
an assumption that they respect the original groups. Denote their unsigned
matrices by \(P_{u,r}\), with \(P_{1,r}=I\). For any three direction
vectors \(z_r\) chosen conditional on \(D_*\), thin each one-entry
independently with retention \(1/2\), producing \(y_r\). Use
\(X'=X\mathbin{\mathrm{xor}}(y_1,y_2,y_3)\) with \(X\) uniform and
independent of thinning. In any single ideal group of \(P_{u,r}y_r\),
the bits are independent since this is a permutation. Its mean fraction
is at most \(1/2\), variance at most \(1/(4M)\), tail probability above
\(9/10\) at most \(2/M\). The linear distances cancel exactly over full
columns. Thus the expected ideal \(U\) is at least \(-4C/M\). Returning
to the actual differences costs at most \(80C\beta\) by Lipschitz
comparison on both sides of each difference in \(U\).

Let \(V_*(z)\) be \(V\) with all differences replaced by
\(P_{u,r}z_r\). Each product involves two different columns, hence its
thinned expectation is exactly one quarter the unthinned product. The
actual-versus-ideal cost is at most \(12B\beta\). Therefore
\[
 \mathbb E Z+(\xi/4)\mathbb E V_*(z)\le
 \omega=\tau+4C/M+(80C+12\xi B)\beta .
\]
Maximize \(V_*(z)\) separately for each condition, using finiteness.
Since \(z=0\) gives zero and \(Z\ge0\),
\(\mathbb E\kappa_*\le\kappa=4\omega/\xi\) for
\(\kappa_*=\max_z V_*(z)\). Separately set \(z_1=\mathbf1,z_2=z_3=0\).
This gives uniform \(y_1\), \(V_*=0\), and \(\mathbb EZ\le\omega\).
The two choices use the **same** kernel and permutations.

**§18, 495–510: verify signs and direction.** Fix one condition. With
\(z_3=0\) write \(V_*=z_1^T H_2 z_2/N\). Constituents of \(H_2\) are
\[
 P_{u,1}^T P_{v,2}-P_{w,1}^T,\qquad
 P_{w,1}^T\operatorname{diag}(1_{b_w=j})P_{w,2}
       -\operatorname{diag}(1_{c_w=j}).
\]
With \(z_2=0\) obtain \(H_3\), retaining only column-three relations
and the **negative** column-three version of each color matrix.
Constituent entries are \(0,\pm1\); a weighted entry equal to zero forces
every constituent entry to vanish, since the largest participating power
of two exceeds the sum of all smaller powers.

All rectangular sums of either \(H_r\) are at most \(N\kappa_*\).
Composition matrices have total zero, and each masked matrix total is
the color-count difference, independent of the column permutation. Thus
the two full totals are opposite, so each is at least \(-N\kappa_*\).
The complement of a rectangle splits into at most two rectangles, hence
all sums are at least \(-3N\kappa_*\). For a binary column vector \(z\),
taking positive and negative rows separately gives \(\|H_r z\|_1\le
4N\kappa_*\). With uniform \(z\), each nonzero integer row has absolute
dot product at least one with probability at least \(1/2\): fix all bits
but one having nonzero coefficient. Hence \(H_r\) has at most
\(8N\kappa_*\) nonzero rows. A single arbitrary one-sided matrix bound
without the opposite-total condition would be insufficient.

For permutation matrices, multiplying the first displayed difference on
the left by \(P_{u,1}\) and right by \(P_{w,1}\) gives
\(P_{v,2}P_{w,1}-P_{u,1}\) without changing the count of nonzero rows.
The resulting normalized count is the ordinary permutation disagreement
distance. Thus \(d_H(\pi_{u,1},\pi_{v,2}\pi_{w,1})\le8\kappa_*\).
The row sum of the first masked product at \(i\) is the indicator
of \(b_w(\pi_{w,1}(i))=j\). On every zero row of \(H_2\),
\(b_w(\pi_{w,1}(i))=c_w(i)\) for all tested words simultaneously.
Both orientations agree with the convention of §07.

**§19, 518–526: inverse words and labels.** Let \(\pi_u=\pi_{u,1}\).
The relation \(u=u\cdot1\) gives distance at most \(8\kappa_*\) to
\(\pi_{u,2}\). Bi-invariance of permutation Hamming distance now gives
\(d_H(\pi_u,\pi_v\pi_w)\le16\kappa_*\) for each stored relation.
Use \(\pi_s\) as actual generators and let \(\sigma_w\) be their true word
evaluation. The inverse rule costs at most \(16\kappa_*\), and a last-letter
extension costs at most one such inverse error plus \(16\kappa_*\) for
multiplication. Induction yields \(d_H(\pi_w,\sigma_w)\le32|w|\kappa_*\).

If \(\pi_w(i)=i\) but \(I_w(i)=0\), the color-row conclusion fails there;
the missed fraction is at most \(8\kappa_*\). For the converse use the
second direction of §17. Replacing the two differences in a fixed
\(w\)-term of \(Z\) by the permuted and raw uniform \(y_1\) costs at most
\(4\beta\) in expectation. Each nonfixed site compares independent fair
bits and disagrees with probability \(1/2\). Thus the expected false
fraction is at most \(2(\omega+4\beta)\le4\kappa\), using
\(\omega\ge80C\beta,\ \xi\le1\). No fixed-point test is omitted.

**§19, 528–535.** The fixed-point vectors for \(\pi_w,\sigma_w\) differ
on at most their disagreement fraction. Take a union bound over \(w\),
use \(0\le h\le1\), and average over \(D_*\). Repetition of the marker
at its \(M\) subpositions preserves \(r_0\). For each condition the
recovered action is on all \(N\) small positions, which is an allowed
finite action whether or not it preserves the original groups. Therefore
\[
 r_0\le v+D_1\kappa,\qquad
 D_1=\sum_{w\in W_0}(12+32|w|).
\]
By (2), all retained families have normalized payoff at most
\(3M+Av+1+L_0+A D_1\kappa\). The discarded families were already
bounded by \(3M\). This rules out leakage by a small exceptional set of
positions, not by assuming all individual positions satisfy all checks.

## 9. Effective estimates and ordinary hardness consequences

**§20, 541–561.** With \(D_2\) a common denominator of \(h\), fix the test
first, then take
\[
 A=D_2\,2^a,\qquad M=2^{8a},\qquad \tau=M^{-2},\qquad
 K=2^{4a},\qquad j=a .
\]
All of \(s,C,B,G,K_0,\xi,q,D_1,D_2\) are independent of \(a,n\).
For sufficiently large \(a\) all earlier smallness conditions hold.
Since \(k=384(\lceil\log C\rceil+16a)\), the entropy bound from §04
gives \(L_0\le sk+3s\,2^{-8a}(16a+2)=O(a)\).
It follows in order that \(\delta=O(2^{-4a})\);
\(e,h_0,q_0=O(2^{-2a})\);
\(b=O(\sqrt a(10/(9\sqrt2))^a)\); and
\(\theta_0,\beta_0=2K_0\theta_0,\omega_0,\kappa_0\) all tend to zero,
where the last two use the previous formulas with \(\beta_0\).
Thus the test-specific, **block-length-independent** error
\[
 \epsilon_A=(1+L_0)/A+D_1\kappa_0
\]
tends effectively to zero and
\[
 3M+Av\le A_W(0)\le P_W\le3M+Av+A\epsilon_A.               \tag{3}
\]
Rational upper bounds suffice: bound the positive logarithms of integers
by bit lengths and each positive square root by a dyadic power less than
twice that square root. The finite number of such operations preserves
the stated decay. A strict-error search then halts. The unbounded table
sizes do not amount to a promise of practical expansion.

**§21, 567–582.** With \(m_0=|Y|\), put \(H=3m_0-3M\).
Equations (3) and §04 give
\[
 H-Av-A\epsilon_A-3\ \le R\le\ H-Av.                      \tag{4}
\]
An absolute-\(e_0\) algorithm returning \(y\) would give a value estimate
\((H-y)/A\) of error at most \(\epsilon_A+(e_0+3)/A\).
This contradicts S-value. For S-gap take the latter error below
\(\lambda/2\), and choose the **variable** comparison
\(r=H-A+A\lambda/2\). On halting \(R<r-e_0\); otherwise \(R>r+e_0\).
For \(r=p/q\ge0\), \(R<r\) iff \(K_n^q<2^{np}\) for some \(n\).
Each comparison is exact and finite, so this strict cut is c.e.-complete.
A uniform lower approximation converging to \(R\) would meet the running
upper approximations; a uniform good-block selector could be used by
evaluating its computable block value to one extra bit of absolute error.
Both contradict the fixed-error obstruction. A halting oracle can bisect
using the strict cut. These conclusions do not require an effective
convergence modulus for the block values.

**§22, 588–606.** Identify the expanded alphabet with
\(\mathbb Z/(m2^J)\) by taking the old cyclic letter as residue mod \(m\).
The identity case is tested first. All unequal-pair prices then depend
only on the cyclic difference. Write \(A_d(1/2)\) for the supremal
normalized log size of a family with every pair at mean distance at
most \(1/2\). Equal two-word posteriors make this condition necessary
for feasibility. The tag converse of §03 uses no stronger condition;
independent powers remove \(\log(J+1)/n\) for the supremum over lengths.
Free extension of a zero-score family gives the reverse side:
\[
 J+3M+Av\ \le A_d(1/2)\le
 J+3M+Av+A\epsilon_A+3 .
\]
Its strict **upper-side** predicate \(A_d(1/2)>r\) is c.e. by enumeration,
and is c.e.-hard by the reversed gap, e.g. at
\(r=J+3M+A-A\lambda/2\) with \(\epsilon_A+3/A<\lambda/2\).
Fixed-error impossibility and absence of a uniform upper approximation
follow with the same reversal. No general identity between diameter and
risk optima is necessary.

**§23, 612–627: Theorem F.** Fix a total computable positive rational
width \(\eta(t)\), capped at \(1/8\) if desired, where the alphabet has
\(2^t\) letters. Exactly revealing \(\lceil 2n\eta(t)/(1+2\eta(t))\rceil\)
positions and uniformly mixing actions elsewhere works at budget \(1/4\).
Thus \(0\le R\le 2t\eta(t)/(1+2\eta(t))\). The midpoint algorithm has
a finite uniform error whenever \(\sup_t t\eta(t)<\infty\), without
needing the numerical supremum as input. Conversely, after the cyclic
score lift on \(2^h\) letters with bound \(B\), search \(t\) such that
\(J=t-h\ge5B\) and \(2J\eta(t)>B\). Unbounded \(t\eta(t)\) gives
arbitrarily large successful \(t\). The sandwich (4) is unchanged.
This is an iff for existence of **some** finite uniform error. It is
not a decidability criterion for equality or arbitrary precision.

## 10. The separate fixed-threshold scaling argument

**§24, 633–649: Lemma 3, construction.** Reset notation: \(W\) is the
cyclic score on \(2^h\) letters after §04, symmetric, zero diagonal,
\(|W|\le B\) with integer \(B\ge1\). Set
\[
 D=1024(B+1)^2,\quad L\ge2^{16}(h+2)(D+h+1),\quad
 16\mid L,\quad\delta=(h+2)/L .
\]
Choose rational \(L^{-2}\le p\le1\), integers \(J\ge5D\),
\(U\ge4(J+1)L^4\), and \(t=L+h+U\). Inputs are triples \((z,x,y)\)
with \(2^L,2^h,2^U\) respective possibilities. On unequal triples use
\[
 d=\frac{J+S}{2(J+(1-p)D)},\qquad
 S=\begin{cases} W(x,x')&z=z',\\ D&z\ne z'.\end{cases}
\]
Set equal distances to zero. The nonzero ratio is at most
\((J+D)/(J-B)<2\), and \(|d-1/2|\le (D+B)/(2J)\le D/J\).
Cyclic addition in the encoding \(z+2^L x+2^{L+h}y\) preserves \(z\)
equality. When \(z=z'\), the carries into \(x,x'\) agree even with
wrap-around, hence \(W\) is unchanged. This is one transitive metric
on \(2^t\) points.

Multiply by \(4(J+(1-p)D)\) so that the budget is \(J+(1-p)D\).
On a proportion \(p\) of the positions fix \(z\), use a zero-score family
for \(x\), and leave \(y\) free. Their mean risk is at most \(J\) by the
arbitrary-posterior check of §03. Leave all other positions free at cost
at most \(J+D\) each. For \(p=a/b\) and an old length-\(m\) family, use
total length \(bm\) with \(a\) copies of the old family, so no rounding
or budget slack is needed. Transitive covering and the diameter
necessity give
\[
 t-A_d(1/2)\le R\le p(L+h-A_W(0)).                         \tag{5}
\]

**§25, 655–672: Lemma 4.** For a probability vector \(P\) on \(2^L\)
symbols, put \(m=\max P,\ q=\sum P^2,\ s=1_{m>3/4}\),
\(\vartheta=2^{-L/8}\). If \(s=1\), put \(b=1-m\); otherwise \(b\)
is the total mass of atoms strictly greater than \(\vartheta\).
For \(s=1\), \(q\le(1-b)^2+b^2\) and \(H(P)\le h_2(b)+Lb\);
thus \(L-H(P)-Lq\ge Lb/2-h_2(b)\).
For \(s=0\), \(q\le3b/4+\vartheta\), and at most \(2^{L/8}\)
heavy atoms give \(H(P)\le h_2(b)+L(1-7b/8)\). Thus
\(L-H(P)-Lq\ge Lb/8-h_2(b)-L\vartheta\).
Maximizing the concave function by differentiation gives
\[
 h_2(b)-(L/16)b\le\log(1+2^{-L/16})\le 2\cdot 2^{-L/16}.
\]
For \(L\ge2048\) divisible by 16,
\((L+2)2^{-L/16}\le L^{-4}\): it holds at 2048, and
\(((L+18)/(L+2))(1+16/L)^4<2\) thereafter. Consequently
\[
 L-H(P)\ge Lq+(L/16)b-L^{-4},\qquad
 |q-s|\le2b+\vartheta,\qquad P\cdot P'\le s+b+\vartheta      \tag{6}
\]
for all probability vectors \(P'\). The last two follow from
\(q\ge(1-b)^2\) when \(s=1\), and splitting heavy/light symbols otherwise.
Paying even a fixed one-bit entropy remainder here would not suffice
when \(p\) is small.

**§26, 678–686: large fibers.** Let \(G\) be **any** family satisfying
the diameter bound. For each occurring base word \(u=x^n\), let \(F_u\) be the
fiber in \((z^n,y^n)\). Put \(d_u=L+U-n^{-1}\log|F_u|\).
The small fibers with \(d_u>p(L+h)\) contribute at most
\(2^{n(t-p(L+h))}\) words in total, since there are at most \(2^{nh}\)
base words. In each remaining fiber use the uniform distribution.
The mean entropies of the \(z_i,y_i\) marginals are at least
\(L-d_u,U-d_u\), respectively, by entropy subadditivity and the trivial
upper bound for the other set of marginals. Write \(P_i^u\) for the
\(z_i\) marginal and \(q_i^u,b_i^u,s_i^u\) for (6). Define
\(c_i^{uv}=P_i^u\cdot P_i^v,\ w_i=W(u_i,v_i)\). Bars denote averages
over \(i\). Equation (6) gives
\[
 \bar q^u+\bar b^u/16\le(d_u+L^{-4})/L\le p(1+\delta),       \tag{7}
\]
using \(L^{-2}\le p\).

**§26, 687–698: sampled pairs including self-pairs.** Draw independent
uniform elements of \(F_u,F_v\), even when \(u=v\). The half-distance
in the unscaled units above is
\[
 J+D-(D-w_i)1_{z_i=z'_i}-J\,1_{\text{full letters equal}}.
\]
The last correction is exact since full equality forces \(w_i=0\).
The average probability of \(y_i=y'_i\) is at most the average maximal
\(y_i\) atom for the first fiber, at most \((1+d_u)/U\) by §03.
Thus \(J(1+d_u)/U\le(1+2L)/(4L^4)\le p/L\). Diameter feasibility implies
\[
 \overline{(D-w)c^{uv}}\ge pD-p/L .                         \tag{8}
\]
Setting \(u=v\) is essential: \(w_i=0\) and \(c_i^{uu}=q_i^u\), so
\(\bar q^u\ge p(1-1/(DL))\). Combining with (7),
\(\bar b^u\le32p\delta\) and \(d_u\ge p(L-2)\).
For general pairs use \(2c_i^{uv}\le q_i^u+q_i^v\) and (8):
\[
 p(1-B/D-\delta)\le p(D-1/L)/(D+B)
       \le\bar c^{uv}\le p(1+\delta).                      \tag{9}
\]

**§27, 704–710: a common, not pair-dependent, projection.** If there are
no large fibers the bound is immediate. Otherwise fix one such fiber \(o\).
Use the **mean** absolute norm \(\|a\|_1=n^{-1}\sum_i|a_i|\).
Since \(\vartheta\le L^{-4}\le p\delta\), (6)–(9) give
\[
 \|s^u-q^u\|_1\le65p\delta,\qquad
 |\bar s^u-p|\le66p\delta.
\]
Also \((c_i^{uv}-s_i^u)_+\le b_i^u+\vartheta\), whence
\[
 \|s^u-c^{uv}\|_1
 \le\bar s^u-\bar c^{uv}+2(\bar b^u+\vartheta)
 \le p(B/D+133\delta).
\]
The path \(s^o,c^{ou},s^u,c^{uv}\) gives
\(\|s^o-c^{uv}\|_1\le3p(B/D+133\delta)\) for **all** remaining pairs.
In particular \(S=\{i:s_i^o=1\}\) is now fixed once for every base word.

**§27, 712–726: pressure on the common positions.** From (8)–(9),
\(\overline{w c^{uv}}\le p(D\delta+1/L)\). Thus
\[
 \frac1n\sum_{i\in S}w_i
 \le p(D\delta+1/L+3B^2/D+399B\delta)\le p .
\]
For the last inequality, \(\delta\le2^{-16}/(D+h+1)\),
\(3B^2/D\le3/1024\), \(B\le D\), and \(L\ge2^{16}\) suffice.
Also \(|S|/n\ge p(1-66\delta)>0\). The projected family has cardinality
at most \(2^{|S|P_W+np}\) by definition of pressure. Its unprojected
coordinates cost at most \((n-|S|)h\) bits. Each fiber costs at most
\(n(L+U-p(L-2))\) bits. Therefore the log size per position of the large
part is bounded by
\[
 t-p(L-2)-(|S|/n)(h-P_W)+p\le t-p(L+h-P_W-4),
\]
using \(0\le P_W\le h\) and \(66h\delta\le1\). Adding the small fibers
costs at most a factor two. Apply this to arbitrary powers of \(G\),
which still satisfy the same mean diameter criterion, and divide by the
repetition count to remove the factor. With (5) this gives the precise
scaled sandwich
\[
 p(L+h-P_W-4)\le t-A_d(1/2)\le R\le p(L+h-A_W(0)).           \tag{10}
\]
The lower argument never fixed an ex ante time-sharing schedule for an
unknown competing code.

**§28, 732–746: Theorem G.** Fix \(r>0\) rational and a neighborhood
radius \(u>0\) (a smaller rational radius suffices). Under S-gap choose
\(A\) from §20 with \(\epsilon_A+7/A<\lambda/4\).
After lifting to the cyclic score,
\[
 3M+Av\le A_W(0)\le P_W\le3M+Av+A\epsilon_A+1 .
\]
Take the new \(D,L\) as above. Put
\(F=L+h-3M-A+A\lambda/2\), \(p=r/F\). Increase \(L\) in multiples of
16 until \(F>0,\ L^{-2}\le p\le1\) and
\(p(2A+A\epsilon_A+6)<u\). This halts since \(F/L\to1\) with all
earlier parameters fixed. Use rational upper bounds on \(\epsilon_A\).
For either \(Z=R\) or \(Z=t-A_d(1/2)\), (10) yields
\[
 p[A(1-v-\lambda/2)-A\epsilon_A-5]\le Z-r
     \le pA(1-v-\lambda/2).
\]
Thus \(|Z-r|<u\); on halting \(Z\le r-pA\lambda/2\), otherwise
\(Z>r+pA\lambda/4\). The calculation does not rely on either value
being attained at finite length.

**§28, 748–751: choose the final size last.** For large \(t\), take
\(U=t-h-L,\ J=\lfloor U/(8L^4)\rfloor-1\).
Then \(U\ge4(J+1)L^4\) and \(J/t\to1/(8L^4)>0\).
If \(\sup t\eta(t)=\infty\), a search for
\(J\ge5D,\ J\eta(t)>D\) succeeds, preserving the strict open price
constraint. Thus \(R<r\) and \(t-A_d(1/2)<r\) are c.e.-hard at each
fixed positive rational \(r\); membership is the finite search of §§01
and 22. The neighborhood is a guarantee about outputs of the reduction,
not a claim that testing membership in that neighborhood is c.e.

**§29, 757–762: zero rate.** For an arbitrary normalized finite rational
table let \(\gamma=\max_q\max_{p\in\Delta X}\min_a\sum_x p_x\rho(x,q,a)\).
One rational LP per \(q\) maximizes a variable constrained below all the
action means (i.e. subject to \(z\le\sum_x p_x\rho(x,q,a)\) for every
\(a\)). If \(\gamma\le d\), one label works. Otherwise fix maximizing
\(p,q\) and use i.i.d. input with the constant query \(q^n\).
For each candidate label separately **freeze its decoder**; use the
unconditional product law, not the law conditioned on this label.
Its per-coordinate conditional-on-input mean costs \(Y_i\) are independent
functions of the input coordinates in \([0,1]\), each with mean at least
\(\gamma\). The natural log moment generating function of \(Y_i-\mathbb E Y_i\)
vanishes to first order at zero, with second derivative at most \(1/4\)
(the variance under exponential tilting). Multiplication and the negative
parameter \(-4(\gamma-d)\) give
\(\Pr(\sum Y_i\le nd)\le\exp[-2n(\gamma-d)^2]\).
Every word assigned that label must lie in this event. The union bound
therefore gives \(R\ge 2(\gamma-d)^2/\ln 2>0\). This includes equality
in the zero-rate criterion, not just a strict inequality.

**§29, 764–771: vanishing precision.** For a total computable positive
rational \(e(t)\to0\), add \(e(t)<pA\lambda/8\) to the final search.
There are arbitrarily large eligible \(t\); no supplied modulus of
\(e(t)\to0\) is required. An \(e(t)\) approximation would distinguish
the two promised cases. A computable good-block selector with error
\(e(t)\), followed by evaluation to \(e(t)\), would yield error \(2e(t)\),
also an excluded vanishing function (or refine the search). This does not
give fixed additive-gap hardness at each fixed rate.

## 11. Finite illustrations and what they check

**§30, 777–789.** For \(a=(1\,3)(2\,4),\ b=(3\,4)\),
\(w=a^{-1}ba=(1\,2)\). For any action, the accepting set for
\(I_b(1-I_w)\) is \(B_0\cap a^{-1}(B_0^c)\), \(B_0=\mathrm{Fix}(b)\),
of size at most \(\min(|B_0|,n-|B_0|)\). The displayed action accepts
exactly \(1,2\), proving \(v=1/2\). The colors separate every nontrivial
adjacent pair. With \(M=1\), all \(2^{12}\) raw directions satisfy the
zero-score checks by the general witness calculation; the family size
is \(2^{12+2A}\). This small choice of \(M\) is not the soundness scale.
The five stated \(D\)-values at \(0,1/2,18/20,19/20,1\) are respectively
\(0,1/2,9/10,-1/20,-1\). For the displayed matrices, the first has
entries \((-3,1;1,0)\), totals \(-1\), maximum rectangle sum \(1\),
minimum \(-3\); the second has a single \(+1\) and total \(+1\).
Thus factor three is sharp for the specified rectangle information,
not necessarily for every matrix realized by the gadget.

**§31, 795–814.** There are seven formal names (empty word, four signed
letters, two further prefixes), \(s=18\) outputs, \(7+2+2=11\)
column-two relations, seven column-three relations and six color terms.
Therefore \(C=2^{18}-1,\ B=2^{24}-1,\ D_1=24+32(1+3)=152,\ D_2=1\).
I recomputed the six reported rows with rational arithmetic and a dyadic
ceiling based directly on the bit lengths of numerator and denominator:

| \(a\) | \(\log M\) | \(k\) | \(\lceil\log L_0^+\rceil\) | \(\lceil\log E^+\rceil\) |
|---:|---:|---:|---:|---:|
|64|512|400128|23|413|
|256|2048|1579776|25|347|
|512|4096|3152640|26|258|
|1024|8192|6298368|27|81|
|1536|12288|9444096|28|−97|
|2048|16384|12589824|28|−275|

Here \(E^+\) includes \(4/A\) **in addition to** the bound on
\(\epsilon_A\). Its last row is a conditional bound with a hypothetical
one-bit oracle, not the result of running such an oracle. The finite
checks in the original M archive have the following limits:

* `verify_metric.py` lines 23–43 test selected denominators 7, 12 and
  18, not all real posteriors. Lines 44–75 check genuine four-point
  directions; lines 76–134 check sample conditional laws, all pairs of
  three-bit indicator functions and all two-bit maps with three hash
  lengths; lines 135–166 check repeated choices, bilinear thinning and
  opposite-total rectangles; lines 167–212 concern compact parameters.
* `verify_strength.py` lines 80–163 also test true-action terms,
  selected product-law averages, all \(6^6\) tiny layer choices, bounded
  signed weights and tiny integer matrices. These do not prove the
  uniform recovery estimate.
* `verify_scale.py` lines 23–131 check small cyclic forms, particular
  dyadic entropy vectors, several parameter choices and **abstract**
  separation parameters. They do not instantiate the giant end-to-end
  scaling theorem. The algebra in §§24–28, not these samples, supplies
  its general proof.

**§32, 820–835.** The draft's warning about independent review and
formalization is justified. Even a perfect replay verifies finite
identities, not a limit, a uniform compiler from arbitrary machines or
the external hardness theorem. My conditional verdict concerns the
mathematics from finite tests to the operational rate. The numerical
illustrations do not establish novelty or priority.

## 12. Logical boundary of this verdict

For rational \(r\), \(R<r\) is a c.e. predicate and \(R\ge r\) its
co-c.e. complement. With S-gap, E yields completeness for these cuts
at every fixed \(r>0\), and hence also with \(r\) an input. The same
strictly separated halting outputs make \(R\le r\) c.e.-hard and
\(R>r\) co-c.e.-hard. From the upper enumeration,
\[
 R\le r \iff \forall j\ge1\ \exists n\ge1:
        (\log K_n)/n < r+2^{-j}.
\]
This gives a \(\Pi^0_2\) upper bound, a \(\Sigma^0_2\) upper bound
for \(R>r\), and a \(\Pi^0_2\) upper bound for \(R=r\) by conjunction.
These bounds alone are **not** level-two completeness proofs. At
\(r=0\) the LP of §29 takes precedence. Fixed positive \(r\) plus
fixed nonvanishing promise margin is a different question from either
§21 or §28. These limitations prevent treating a successful E audit as
a proof of stronger statements.

### Reproducible independent spot checks

The following finite probe was run with Windows Python, assertions
enabled, UTF-8 mode, and bytecode writing disabled. It checks the six
parameter rows, all \(24^3\) four-point orientation identities, mask row
sums, and the global-action convention caution for all \(2^6\) pair
orientations on four points. It is not the transformation itself.

```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
import sys
if not __debug__ or sys.flags.optimize or not sys.flags.utf8_mode:
    raise SystemExit("run with -B -X utf8 and no optimization")

def clog(x):
    x=F(x)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    k+=F(2)**k<x
    assert F(2)**(k-1)<x<=F(2)**k
    return k

def up(x):
    y=F(2)**((clog(x)+1)//2)
    assert y*y/4<x<=y*y
    return y

assert F(383,384)**384 < F(1,2)
s=18
C=2**s-1
B=2**24-1
K0=200000*prod(2**j+1 for j in range(s))
xi=F(1,48*B*K0)
for a,steps,Lexp,Eexp in ((64,400128,23,413),(256,1579776,25,347),
        (512,3152640,26,258),(1024,6298368,27,81),
        (1536,9444096,28,-97),(2048,12589824,28,-275)):
    A=2**a
    M=A**8
    K=A**4
    tau=F(1,M*M)
    k=384*clog(C/tau)
    l=s*(k+3*M*tau*(16*a+2))
    e=up(F(3,2*M)*(A+1+l+s*K))
    h=2*(tau+(40*C+1)*e)
    q=F(1,K)+F(2,A*A)+h/C
    b=F(10,9)**a*up(F(1,A)+F(a,2)*up(q))
    beta=2*K0*(h+tau+2*C*(e+b+2*q))
    kap=4*(tau+F(4*C,M)+(80*C+12*xi*B)*beta)/xi
    z=(l+5)/A+152*kap
    assert (k,clog(l),clog(z))==(steps,Lexp,Eexp)

I=range(4)
P=list(permutations(I))
def comp(x,y):
    return tuple(x[k] for k in y)
def inv(x):
    return tuple(x.index(k) for k in I)
def bad(p,q):
    return sum(x!=y for x,y in zip(p,q))
for u,v,w in product(P,repeat=3):
    # H has rows of P_u^T P_v minus the rows of P_w^T.
    assert bad(inv(comp(inv(u),v)),w)==bad(u,comp(v,w))
for f,g in product(P,repeat=2):
    for mask in product((0,1),repeat=4):
        for i in I:
            # Entry (i,j) of P_f^T diag(mask) P_g is mask[f[i]] if f[i]=g[j].
            assert sum((f[i]==g[j])*mask[f[i]] for j in I)==mask[f[i]]
edges=tuple(combinations(I,2))
def shift(x):
    return (x+1)%4
for orient in product((0,1),repeat=6):
    chosen={frozenset(e):e[::(1-2*a)] for e,a in zip(edges,orient)}
    for sw in (0,1):
        assert any(tuple(map(shift,pair)) !=
                   chosen[frozenset(map(shift,pair))][::(1-2*sw)]
                   for pair in chosen.values())
print("E independent arithmetic and orientation probes: PASS")
```
