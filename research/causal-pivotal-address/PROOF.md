# Pivotal addresses under a noisy two-draw audit

## 1. A public finite response law

Put $m=2^r-1$, $r\ge3$, $a=2^{r-3}$, $s\ge4m$ and $d=2^s$.
Identify question names $i=1,\ldots,m$ with the nonzero binary
r-vectors. The address alphabet is the set of binary s-vectors,
written as integers in $[0,d)$, with bitwise xor as addition.
The archive consists of **independent fair raw bits**, of two kinds:

1. Payloads $V_{i,b}$ for every question i and every address b.
2. Selector columns $(z,w)$ with $z\in\mathbb F_2^r$, including zero,
   and $1\le w\le m$. In each column there are s separate groups of
   $2J+1$ bits each. Write $K=m(m+1)s$ for the number of groups and set
   $J=(64mK)^2$. The s group majorities form a word $Z_{z,w}$.

This full cube deliberately makes every single-coordinate flip a lawful
new record. There is no independently attached "valid evidence" field.
The archive length is $md+K(2J+1)$ bits. The resolution of an
intervention is **one raw bit**, not one effective word or a simultaneous
flip of a group.

Two channels L,H use the same public record. Their masks are

$$
 L_i(z,w)=i\cdot z,\qquad
 H_i(z,w)=i\cdot z\oplus [w=i].
$$

For $D\in\{L,H\}$ define

$$
 A_i^D=\bigoplus_{(z,w):D_i(z,w)=1} Z_{z,w},\quad
 \beta_i^D(X)=V_{i,A_i^D},\qquad
 p_i^D(X)=\frac14+\frac12\beta_i^D(X).
$$

Channel D is fixed before encoding. Its unmodified future reports
are Bernoulli with these probabilities, independent across draws
conditional on X and on the selected questions. Both channels can
be placed on one source by specifying this law at both ports. They
are compared as **separate** tasks, not required to share one label
between ports.

After seeing X a producer keeps one of at most $2^b$ labels. The
producer now sees only its label and an independent uniform late
question i. It commits to a probability f and a single physical
coordinate c. Arbitrary deterministic encoding, lookup and workspace
before the cut are allowed. There is no retained random tape, history,
side channel, second attempt, or read from the verifier.

The verifier, specified before the archive and the question, holds
the original X. After commitment it obtains independent outcomes

$$
 Y\sim{\rm Bernoulli}(p_i^D(X)),\qquad
 Y'\sim{\rm Bernoulli}(p_i^D(X\oplus e_c)).
$$

No outcome is supplied to the producer. Credit is $[Y\ne Y']$, and
factual loss is $(f-Y)^2$. These use the same factual draw and need
not be independent scores. All criteria below are **expectations**
over the record, question and audit, except where exactness is stated.
A coordinate is pivotal iff the **frozen population prediction**
$p_i^D$ changes, not iff the submitted f or a sampled outcome changes.
It then changes by exactly $1/2$. Direct expansion gives

$$
 \Pr[Y\ne Y']=\tfrac38+\tfrac14\Pr[c\text{ pivotal}],\qquad
 \mathbb E[(f-Y)^2]-\tfrac3{16}=\mathbb E[(f-p_i^D)^2].
$$

Thus the prescribed $19/32$ and $1/128$ imply a pivotal citation with
probability at least $7/8$, and a forecast within strictly $1/4$ of
the factual probability with probability at least $7/8$. With
probability at least $3/4$ **both** hold; then f is strictly closer
to the factual than to the intervened law. All upper bounds below
achieve the exact factual forecast. The disagreement calculation would
change with shared noise across the two outcomes.

## 2. What matches between the two tasks

**All unmodified predictions.** Keep every selector fixed. In row i,
permute payload indices by xor with $A_i^L\oplus A_i^H$. This is an
involution of the entire raw cube, preserving its uniform measure;
it swaps both channels' complete probability vectors. Thus after the
bijection, all unmodified response trees agree, also for repeated,
adaptively chosen passive questions (couple each next conditional
draw). Arbitrary pre-cut encoders can precompose with this map.
This is equality of the passive problems up to an archive bijection,
**not** equality conditional on the same named raw X. The bijection
depends on the selectors and need not preserve single-coordinate moves.

**Any fixed two questions, including their interventions.** Fix
$i\ne j$. For each w there exists a vector $u_w$ with
$(i\cdot u_w,j\cdot u_w)=([w=i],[w=j])$, since the two binary
linear forms are independent. For example, some coordinate separates
them; combine its unit vector with a vector on which the other form
is one. The involution $(z,w)\mapsto(z\oplus u_w,w)$ permutes whole
selector columns, preserving the positions inside each column. It
sends the two low masks to the two high masks and conversely. Leave
all payloads fixed. This time we have a permutation of **raw
coordinates**. It commutes with every one-coordinate intervention
after the coordinate name is transported. It therefore identifies
the complete two-question factual and intervened probability tables,
hence the noisy experiments with the stipulated independent draws.

The permutation is allowed to depend on the pair. Already
$L_1\oplus L_2=L_3$ as column masks, while the identity fails for H.
Section 4 also excludes *any* single global raw-coordinate permutation
conjugating all question tables: it would preserve the exact label
price, which differs. This is not a contradiction to equality of
optimal values under a common isomorphism of full experiments.

## 3. The uniform address index and lawful selector evidence

For L, define the r words $x_j$ as the xor of all columns with $z_j=1$.
Then $A_i^L$ is the xor of the $x_j$ selected by i. They are independent
uniform words: the r distinct columns $(e_j,1)$ give independent
pivots, one per word, with all other columns held fixed. For H, the m
columns $(0,i)$ give independent pivots for the m address words. Pack
the r or m words as little-endian base-d digits of an index x. Its
size N is $d^r$ or $d^m$. In the low family, queries at unit vectors
recover all r words; in the high family the addresses are the digits.

To see the exact counting measure, rewrite each raw majority group as
its majority and a canonical group with majority zero (complement the
entire group if needed). This is a bijection onto a bit times a fixed
set. Use the pivot changes of variables above. Collect the canonical
groups, nonpivot words and all payloads in a nuisance variable h. The
raw cube is now exactly a product of a uniform x and an independent
uniform h, of respective sizes N and B. This is a representation for
the proof, not free information given to the decoder.

A payload citation succeeds **only** at $(i,A_i)$. A selector citation
can succeed if it changes an effective bit in an active column and
the newly addressed payload differs. This possibility is real: choose
an active column, one group with $J+1$ zeros and J ones, and payloads
with opposite values at the selected and redirected addresses.
Flipping any majority-side raw bit there is then a valid alternative.
The construction has positive probability.

For a selector to work, some raw group must have majority margin one.
This event depends only on h. We can additionally insist that some
payload row is nonconstant: if every row is constant, no selector
works. Call the conjunction bad(h), so it is an **upper bound** on
the event of an effective selector citation. For one group,

$$
 \Pr[\text{margin one}]
 =\frac{\binom{2J+1}{J}}{4^J}
 =\frac{2J+1}{J+1}\prod_{j=0}^{J-1}\frac{2j+1}{2j+2}
 \le \frac{2}{\sqrt{J+1}}.
$$

Indeed the squared product times $J+1$ is at most one, by induction
using $(2j+1)^2(j+2)\le(2j+2)^2(j+1)$. A union bound gives
$\Pr[{\rm bad}]\le 2K/\sqrt{J+1}\le1/(32m)$. No restriction on which
coordinate the producer proposes was imposed.

## 4. Exact criteria

Scoring every question with its exact conditional probability requires
m bits, since every m-bit answer vector is realized. Storing the vector
suffices. Requiring a pivotal coordinate on every record as well
raises the exact number of labels to $2^m N$.

Indeed, for every x and every m-bit word v one can choose constant
payload rows with values v and realize x. No selector can be pivotal
on those records. The answers recover v and the only valid pointers
recover all addresses, hence x. All these pairs must have distinct
labels. Conversely store both v and x and cite the addressed payload
in the requested row. The lower bound is independent of the rarity
of selector pivots. It applies unchanged to the parity control below.
"Exact" means matching the conditional laws and supplying pivotal
coordinates, not predicting the realized random draws or guaranteeing
that two draws disagree.

## 5. Mean scores: the general list obstruction

For each label z project its proposed coordinates to an address vector
$g_z$: take the proposed payload address even if its row is wrong,
or zero for selector proposals. This relaxation can only overcount
payload successes. Write $h(x,g)$ for the number of address agreements
(out of m); the variable h is not used as a nuisance argument in this
notation. Suppose that for every guess g at most L indices x have
$h(x,g)\ge t+1$. Then any producer using M labels has

$$
 \Pr[c\text{ pivotal}]\le\frac{t}{m}+\frac{ML}{N}+\frac{1}{32m}.
$$

For each fixed nuisance value, at most ML indices have a guess this
good **anywhere** in the codebook. On all remaining indices even the
chosen label gives at most t payload hits. Add the selector exception.
The proof does not assume that the label separates answers from
addresses, or that it depends only on x. It does not even use the
forecast requirement.

If $8t+R\le7m$ for a positive integer R, a successful code satisfies

$$
 RN<16m\,ML.
$$

Indeed $7/8$ pivotality forces $R\le 8m ML/N+1/4$, which contradicts
$RN\ge16m ML$ for $R\ge1$. The following two list bounds give
matching thresholds on the announced capacity grid.

**Low rows.** Distinct seeds agree at most $(m-1)/2$ times: a
differing bit of the two seed tables defines a nonzero binary linear
form on the questions. Equivalently, pair the questions by a direction
on which this form is one, then remove zero. Two seeds with at least
$6a$ hits against the same guess would agree in at least $12a-m$
positions, impossible. Use $t=6a-1,L=1,R=m$. It follows that
$d^r<16M$, hence $sr<b+4$.

**High rows.** Let $T=7a=\lceil 7m/8\rceil$. Summing $d^{h(x,g)}$
over all address vectors gives at most $(2d)^m$, since in each digit
one match has weight d and at most $d-1$ nonmatches have weight one
(or all d are nonmatches for an out-of-range guess). At most
$L=2^m d^{m-T}$ indices can have T or more hits. Use $t=T-1,R=1$.
Since $m<2^r$, the resulting bound is $sT<b+m+r+4$.

**Upper bounds and threshold.** Store all m answers and all r low
seed words, or all m answers and the first T high address words.
In the high case cite address zero on the omitted rows; the correct
address elsewhere already gives fraction $T/m\ge7/8$. Both producers
have zero excess Brier. In bits the intervals are therefore

$$
 sr-3\le b_L^*\le m+sr,\qquad
 sT-m-r-3\le b_H^*\le m+sT .
$$

For $b=m+qs$, since $s\ge4m$ and $r\le m$, even one step below the
respective sufficient q violates the corresponding strict inequality.
The sharp q values are r and T. The unrestricted-bit ratio is also
unbounded as r grows; the bounds just displayed suffice. No exact
unrestricted-bit optimum for the two mean scores is asserted.

## 6. Negative control: changing only the way selector bits combine

This control was worked out **after** the main conjecture. Keep the
same physical bits, channels, masks, interventions, verifier and
thresholds. Replace the majority of each group with its parity. All
effective words remain independent and uniform. The passive comparisons,
pair conjugacy and exact costs still hold. For example, conditioning
on all but one bit in each group leaves a bijection from that last bit
to the parity, and the exact lower still uses constant payload rows.
But now every raw toggle in an active group moves a selector.

**Upper.** For each question pick a public column with mask one.
For example choose z a unit vector on a set bit of i, and choose
$w\ne i$. Take one public raw bit in each of its first three direction
groups. Toggling the j-th one redirects the payload from $A_i$ to
$A_i\oplus 2^j$, $j=0,1,2$. These three alternatives are distinct
and different from the current address. Given the selectors and
current payload they independently change the answer with probability
$1/2$. Keep the m exact answers and two bits per question to select
the first successful direction (try the third if the first two fail).
The choice is made from X, before the question, *without* observing
either audit draw. Pivotality is exactly $7/8$. The $3m$-bit code
fits $q=1$.

**No code at $q=0$.** Here $M=2^m$. The following argument actually
applies to both kinds of selectors. Think of scoring all m questions
for each archive and then averaging. Use no oracle to select a label.
For a fixed code let $F$ be the number of correct answers among the
m hard guesses obtained by thresholding each label's **posterior**
at $1/2$ for the corresponding answer bit. This is an analytic device,
not an extra report or a claim about rounding f.

1. For one label and one question let the conditional proportion of
   ones be p. The mean square loss against the true probability is
   at least $p(1-p)/4$, and
   $\min(p,1-p)\le 2p(1-p)$. Thus $\mathbb E F\ge15m/16$.
   Equivalently on a cell with n zeros, k ones and distances u,v
   from the submitted probability to $1/4,3/4$, the loss sum is
   $nu^2+kv^2\ge\min(n,k)/8$, since $u+v\ge1/2$. This also explains
   the integer-scaled formal lemma for rational forecasts.
2. Under a fixed label, each of its m payload guesses hits the
   appropriate address with probability at most $1/d$ over the
   **unconditioned** archive. The union over all labels has
   probability at most $m2^m/d\le1/128$, using $s\ge4m$ and
   $m\ge7$. This union bound is taken **before** selecting the label.
   If S counts actual pivotal selector citations, then
   $\mathbb E S\ge(7/8-1/128)m$.
3. Fix the entire selector configuration and a candidate label z,
   not conditioned on the encoder choosing z. Write $h_z$ for its
   number of correct hard guesses plus pivotal selector citations.
   For each row the hard guess is correct on a fair bit. A selected
   raw selector either leaves the address unchanged, or changes it
   to a fixed different address. In the latter case the xor of the
   two payload values is a fair bit independent of correctness of
   the hard guess. In the former case (or on a payload proposal)
   dominate zero by the xor with a different, unused payload in that
   row. These pairs are independent across rows. Consequently
   $\mathbb E\,7^{h_z}\le4^{2m}=16^m$. Equivalently reindex the
   two selected payload bits in each row into correctness and xor,
   a bijection for every fixed selector configuration and label.
   Sum over all $2^m$ labels to get
   $\mathbb E\,7^{F+S}\le32^m$ even for the selected label.
4. For integers $m,h\ge0$ the exact tangent bound
   $32^m(3+5h)\le3\cdot7^h+9m\,32^m$ holds. One proof reduces
   $(m,h)$ by $(5,9)$ using $32^5\le7^9$, with the case $m\ge5,h<9$
   immediate; for $m<5$ check $h<9$ directly, then use growth by a
   factor of seven. Averaging gives $\mathbb E(F+S)\le9m/5$.
   Steps 1 and 2 instead give at least $231m/128>9m/5$.

So q=1 is sharp on this grid. The qualitative difference is important:
if a verifier rewards **any** coordinate whose toggle changes a
prediction, reporting a selector rather than the payload is legitimate.
It can be a cheap solution, even at the same full-credit cost. This
need not be the scoring rule to choose if the intended output is
specifically a measurement address.

## 7. Relation to neighboring questions

* [Minimum missing evidence](https://github.com/20171806011/EM-FloatFormer/blob/9b8eaccc342f148ecd54a2fa1ed81b4aa285b011/research/dec09_minimum_evidence_requests/README.md)
  prices a request for **new** information. Here the producer never
  requests or receives another measurement.
* [Traceable proof memory](https://github.com/20171806011/EM-FloatFormer/blob/0c5effd6b618043e8245bc9a2c0d2292e2356c6b/research/causal-traceable-proof-memory/README.md)
  already separates pairwise and collective evidence prices by a
  parity construction. Its nonerased slots certify evidence directly.
  [Private](https://github.com/20171806011/EM-FloatFormer/blob/2b33c0e51429b5ffddf1721de234b37101902e6e/research/causal-private-traceability/README.md) and
  [tight](https://github.com/20171806011/EM-FloatFormer/blob/506f6d459938a51e873194105b0fde89cc04b432/research/causal-tight-traceability/README.md) variants price
  worst-case randomized coverage. We reuse the low-rank intuition,
  not a claim that pairwise separation itself is new. The issue here
  is a measurable sensitivity test on **all** coordinates of a
  full-support cube, including the selector loophole, with simultaneous
  positive mean tolerances and no new read for the producer.
* [Matched-view localization](https://github.com/20171806011/EM-FloatFormer/blob/657ab9e81e986ffc7218c430d0fbcb8235f159ff/research/dec09_crossview_evidence_localization/README.md)
  concerns identifiability of an unknown transfer law. Here every law
  is known in advance, and the question is what must survive the cut.
  [Prospective evidence scoring](https://github.com/20171806011/EM-FloatFormer/blob/9a81ca9205ad4ee4e0755041f2cb4e636b58b027/research/dec09_q20_evidence_elicitation/README.md)
  separates audit incentives from deployment; this audit has no
  deployment pilot or information supplied back to the producer.
* [Debt](https://github.com/20171806011/EM-FloatFormer/blob/3430f1be9f0c7c76c39ffdb0551bf5766de53ec0/research/causal-debt-memory/README.md), [rescan](https://github.com/20171806011/EM-FloatFormer/blob/368e7d201c801156205c29aef1a06a866064ffe6/research/causal-partial-rescan/README.md)
  and [live witness selection](https://github.com/20171806011/EM-FloatFormer/blob/d393730b96e84d042c2569f2840c8c13d5073682/research/causal-live-witness-selector/README.md)
  involve recovery, access, or revocation. None is available here.
  [Active experiment comparison](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/README.md)
  requires common interfaces when claiming full experiment equivalence.
  Our global passive bijection does not preserve the physical toggle
  interface. The **pair-specific** relabelings do, but are not one
  common relabeling.

The examples concern known finite probability kernels. No inference
of an unknown physical mechanism, empirical RF validation, optimized
input size, or external priority is claimed.
