# Q8/Q9: evidence agreeing across windows can be necessary to pick the useful window

**Result.** Exact unlabeled paired replay, correct truth calibration for
**every pair** of report variables, and even full trusted labels on all
candidate-disagreement records can leave the best next read on an already
disputed answer unidentified. With the same observed information, one
world says only the left candidate can change the defended conclusion,
and another says only the right can. The missing statistic in the
declared model is a single **matched population moment on the agreeing
candidate subset of the disputed prefix**. This is not a single labeled
record. Disagreement-only truth does identify the comparison of two
**frozen sign rules**, which is a different decision from recalibrating
how to use the chosen candidate.

## Locked parent, timing, and information

One stationary coherent civilian BPSK object has independent reference
truth \(Y\in\{-1,1\}\) (for example a transmitted sign keyed to the same
physical burst). The old recorder already retained two signed
checks \(A,B\in\{-1,1\}\), and the current disputed prefix means
\(A=a,B=-a\) for \(a=\pm1\). One post-freeze read may acquire the
left candidate \(C\) or right candidate \(D\), but not both. The answer
is still the same \(Y\); no drift, intervening change, or action effect
on the waveform is assumed. The two potential reports can be jointly
captured in a **separate passive calibration audit**, at a cost of two
captured report channels plus any independent truth reference. A
deployed chooser cannot see either pending report before commitment
and cannot see the unselected one afterward. Historical exact paired
replay here means the full unlabeled law of \((A,B,C,D)\), not a free
second live measurement or a claim about active hardware perturbations.

Use a deliberately transparent calibrated law: the four report signs
are jointly uniform on the cube; the joint law satisfies simultaneous
sign symmetry \((Y,A,B,C,D)\mapsto(-Y,-A,-B,-C,-D)\). This is physically
realizable as a fair stable transmitted sign \(Y\), times a
signal-independent vector of four correlated sign flips. The flips
may be dependent within an epoch; separate ages/receivers with a
verified shared parent need not have independent phase errors.
For any odd function \(w\) with \(|w|\le1\), the table
\[
 P(Y=y,A=a,B=b,C=c,D=d)=\frac{1+y\,w(a,b,c,d)}{32}
\]
has precisely that representation: the error-sign vector given either
\(Y=y\) has probability \([1+w(e_1,e_2,e_3,e_4)]/16\) at \(e\).
Thus the example does not seed a hidden receiver control with the
truth. All counterexample cell probabilities are strictly positive.

The audit may also know the **complete** law of \(Y\) with *any two*
of \(A,B,C,D\), not just accuracy and not just a known noise magnitude.
In particular the calibrated first moments are
\(\mathbb E[YA]=s_A=3/32,\ \mathbb E[YB]=s_B=1/32,\)
and \(\mathbb E[YC]=\mathbb E[YD]=r=1/8\).
Label calibration and the dispute protocol are preregistered and held
fixed. The positive baseline preference on a given dispute is
\(\delta=s_A-s_B=1/16\), not an arbitrary tie.

## Identified decision vs the two missing signs

Under the cube and odd-symmetry assumptions the general posterior
mean has the Walsh form
\[
 w=s_A A+s_B B+r(C+D)+uABC+vABD+hACD+jBCD ;
\]
these are the four first moments and four third-order terms. The exact
unlabeled law and all truth-plus-two marginals reveal the first moments
but not the third-order terms. The values \(h,j\) need not be known for
the results below. Before reading, on \(A=a,B=-a\) the mean of \(Y\)
is \(\delta a\). Its baseline MAP answer is \(a\), with success
\((1+\delta)/2=17/32\). If \(C=c\) is observed, averaging over the
unseen uniform \(D\) gives
\[
 {\mathbb E}[Y\mid A=a,B=-a,C=c]=\delta a+(r-u)c ,
\]
and analogously \(D\) gives \(\delta a+(r-v)d\).

Let \(q_=\) and \(q_\ne\) denote the **independently truth-joined**
signed means
\[
 q_= = E[YC\mid A=a,B=-a,C=D],\qquad
 q_\ne = E[YC\mid A=a,B=-a,C=-D].
\tag{1}
\]
They are the same at each of the two oriented old disputes under this
model. In the equal and different branches the \(h,j\) terms become
constant in \(C\) at fixed old signs and drop after multiplication by
\(C\) and averaging. Thus
\[
 q_= =2r-u-v,\qquad q_\ne = v-u,\qquad
 e_C=r-u=(q_=+q_\ne)/2,\quad e_D=r-v=(q_=-q_\ne)/2.
\tag{2}
\]
Both branches have probability exactly \(1/2\) **conditional on the
already disputed prefix** by the paired replay. Their contributions to
\(E[YC\mid A=a,B=-a]\) are \(q_=/2\) and \(q_\ne/2\), respectively;
to \(E[YD\mid A=a,B=-a]\) the corresponding contributions are \(q_=/2\)
and \(-q_\ne/2\). This is not comparing which branch is more common in
the full deployment population.

- **Frozen sign rule:** predict the chosen report's sign, as its
  marginally calibrated positive reliability \(r\) would suggest.
  The alternative-C-minus-D accuracy difference on the disputed
  prefix is \(q_\ne/2\), exactly identifiable from candidate-disagreement
  truth alone. Agreement cases make the same hard report in both arms
  and contribute zero to this contrast.
- **Recalibrated Bayes choice:** condition on the disputed prefix and
  allow inverting the chosen report if it is negatively reliable.
  With reliability \(e\), success is
  \[
    \frac12+\frac14(|\delta+e|+|\delta-e|)
       =\frac{1+\max(\delta,|e|)}2 .
  \]
  With ties retaining \(a\), the selected channel can flip the prior
  answer (on exactly half its reports) iff \(|e|>\delta\);
  otherwise it never flips. Before the new bit is acquired this is a
  **probability and a choice of channel**, not foreknowledge of an
  individual realization.
  The squared reliability comparison \(e_C^2-e_D^2=q_=q_\ne\)
  reveals why the agreeing subset can matter. If both reliabilities
  are below or at \(\delta\), the Bayes decision ties regardless;
  otherwise these same parameters decide the ranking and the flip
  probabilities.

## Exact indistinguishable controls and smallest missing support

Take \(h=j=0\). The following three full-support worlds have the same
complete unlabeled joint observation table and all six complete
truth-plus-two-report tables. Their behavior on **either** oriented
disputed prefix is:

| World \((u,v)\) | \((q_=,q_\ne)\) | Frozen sign accuracies C/D | Recalibrated Bayes accuracies C/D | Prior-answer flip probabilities C/D |
|---|---|---|---|---|
| I: \((1/8,-1/8)\) | \((1/4,-1/4)\) | \(1/2,\ 5/8\) | \(17/32,\ 5/8\) | \(0,\ 1/2\) |
| II: \((3/8,1/8)\) | \((-1/4,-1/4)\) | \(3/8,\ 1/2\) | \(5/8,\ 17/32\) | \(1/2,\ 0\) |
| III: \((-1/8,1/8)\) | \((1/4,1/4)\) | \(5/8,\ 1/2\) | \(5/8,\ 17/32\) | \(1/2,\ 0\) |

I and II differ in \(w\) only by \(AB(C+D)/4\), which is exactly zero
on every candidate-disagreement row. Thus even **perfect truth on
every disagreement**, with the complete signed row rather than just
its average, cannot distinguish them. Yet in II the left report is
negatively reliable on this dispute: inverting it as the Bayes policy
does gives \(5/8\), whereas reading its raw sign gives only \(3/8\).
The right report is uninformative conditional on the old dispute;
the optimal action with it is to keep the prior \(a\). This is why
truth limited to disagreement can correctly endorse the frozen
comparison and give the wrong basis for a recalibrated choice.
Conversely I and III differ by a multiple of \(AB(C-D)\), invisible
on all agreement truth. They show that agreement-only truth is also
insufficient from the original lower-order receipts.

Given disagreement calibration, the exact missing additional input
in this declared support is **one population moment** \(q_=\) in (1)
for computing both values and flip probabilities; it is sufficient
by (2), and zero additional information from outside the supplied
support cannot suffice by I/II. If one only needs a ranking under a
stated margin, one can sometimes release a coarser decision about
\(q_=\), not its exact value. Without either branch calibrated, one
can pre-register the two separate moments in (1); the two counterpairs
rule out truth restricted to **either single branch**. This is not
a general claim that arbitrary encodings must use two reported
numbers, that two labeled recordings suffice, or that a perfectly
joined audit of \(Y\) and **one randomized chosen report** conditional
on the full pre-read prefix could not identify each arm's own law.
Full joined truth on both paired reports is more than sufficient.

**Matched audit that actually supplies the missing input.** Fix the
parent/epoch key, truthful TX sign or independent calibrated sign
reference, the old dispute criterion, candidate windows, and the
scored statistic before looking at labels. In a separate calibration
panel acquire both passive candidates at their prescribed windows, or
use authorized paired replay with that actual joint pairing. After
locking the pairs, join the independent same-burst truth on a
predeclared **agreeing** subset of disputed rows and accumulate the
signed reference product \(Y C\) there. Retain branch membership and
counts; additional same-source unlabeled replay only improves the
already-known branch frequencies. This independently labeled
agreement statistic is a calibration cost. It is not fed through the
live one-read operating budget, not a copied candidate label and not
a truth value inferred from its other correlated candidate. Finite
label samples produce confidence bounds on the moment and may require
abstention; the calculations here concern exact laws, or an exact
finite population. Changing hardware, mixing unmatched epochs, or
dropping the declared symmetry/independent seals would require a new
identification argument.

## Relation and verification

[M7’s finite calibration library](https://github.com/20171806011/EM-FloatFormer/blob/ab7da780e10fab97f15d0c0a8b38781ff4e8a41b/research/dec02_m7_math/README.md) and the
[Q8 CTTC support audit](https://github.com/20171806011/EM-FloatFormer/commit/f73a81190b5a129a46017775facb2aefe851198d)
ask whether marginal aggregate results or existing paired replay
identify a prospective route. The
[crossed truth Q8/Q9 result](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66)
uses a missing crossed truth count to identify **fixed** update
effects. [Q9 joint-only evidence](https://github.com/20171806011/EM-FloatFormer/commit/2f982f3)
separates per-fact from full-vector utility. The new distinction here is
**one answer**, exact paired replay plus stronger lower-order audits,
and a difference between choosing a frozen reported label and choosing
which report allows the best newly calibrated decision. Agreement truth
is irrelevant to the former contrast but can be indispensable to the
latter.

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true Prescored.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks nine declarations: strict support, exact finite
paired marginal equivalence and identical full truth on each indicated
branch, averaging over the unseen window, the Bayes two-sign absolute
value identity, the ranking polynomial, and the numeric flip reversal.
The general Walsh characterization and acquisition/identifiability
argument are written, not formalized end-to-end. Exact Python replay
independently enumerates three 1,024-count populations, every truth
pair projection, and the actual optimal hard response on both oriented
disputes. This is synthetic stationary calibration; there is no
actual waveform capture, opened sealed data, or measured host policy.
