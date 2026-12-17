# One spare true read: when nonlinear old caches still cannot help

The exact cache theorem at a physically minimal read budget does not
automatically carry over when one extra current sample can expose
a stable contrast of the old state. This addendum proves two
nontrivial boundaries with that one spare read:

1. **With fixed pilot plans, an optimal linear old cache exists
   at every cache width**, even against arbitrary nonlinear encoders.
2. **Even with adaptive pilot choices, if one old bit suffices,
   one linear old bit suffices.** Nonlinear one-bit cache cells
   can genuinely occur, but do not improve the optimal width.
   In particular, no separation is possible for any two late
   tasks under these budgets.

The general case of at least two old bits and at least three
tasks with early adaptive routing is not settled here. No
counterexample is claimed.

## 1. Locked contract and correction menus

Use the [mixed old/current information budget model](https://github.com/20171806011/EM-FloatFormer/commit/62df0cf7346c7e9501fd12804d4ae1f108).
The old coherent sign vector \(x\) ranges over the full
\(\mathbb F_2^n\); its encoder writes one cache label before
seeing the future query. The current vector is
\(y=x+a+h\) with independently trusted \(a+U\) and **every**
\(h\in U\) allowed conditional on **each** old x. A late
query \((p,q)\) asks \(p\cdot x+q\cdot y\). Let
\[
   r(q)=\min\{\operatorname{wt}(\ell):q+\ell\in U^\perp\}
\]
be the minimum physically necessary reads if the whole old
state were known. Our cap on this query is \(r(q)+1\), counting
every actual read including repeats. Thus a physically stable
query \(r(q)=0\) can use at most one actual read. A pilot
returns one calibrated coordinate of the **same** current vector,
not a new independent noise realization, a new acquisition
epoch, or a hidden linear combination. A pilot address is
chosen by the decoder using its cache label, late query,
past reports and optional private coins, not by a sensor
knowing hidden x. No old raw lookback or cached fresh answers
from other query runs. Exact guarantees hold on the full
set of admissible states; finite zero-error randomization
is no loophole since one can fix all random tapes on a
full-probability intersection over all state/query cases.

For query \(j=(p,q)\) let its legal correction menu be
\[
 M_j=\{p+q+\ell:\ q+\ell\in U^\perp,\ 
                     \operatorname{wt}(\ell)\le r(q)+1\}.
\]
One correction in a known old linear subspace V suffices:
read the support of \(\ell\) and output
\[
       \ell\cdot y +(p+q+\ell)\cdot x +(q+\ell)\cdot a .
\]
The affine constant uses \(q+\ell\), not the old-mask term p.
A query with \(0\in M_j\) is **old-trivial** in this note:
it can still need genuine fresh evidence, but imposes no
old-cache requirement. Every menu is nonempty. The best
linear old budget is the minimum dimension of one subspace
V meeting all menus. This is exact even for adaptive readout
of a fixed linear code: conditionally on its label, the
pair variations \((d,h)\in V^\perp\times U\) form an
affine space, and each exact decision leaf must express the
target on that space as a linear combination of the live
coordinates actually read. This is the earlier fixed-linear
formula, not a conclusion about general old partitions.

## 2. Fixed pilot plans: one spare read never makes nonlinear old codes necessary

A **fixed plan** here may depend on the old label and the late
query; it may not choose an address from an earlier fresh
report. Let E be any old cache cell and I its chosen set of
distinct coordinate positions for a given query. Correctness
when x is held fixed and h varies requires \(q|_U\) to be
in the span of the restrictions of the read coordinates.
Their rank is at least \(r(q)\), and because
\(|I|\le r(q)+1\), the relation space on I has dimension
at most one.

Pick one \(\ell\) supported on I with \(q+\ell\in U^\perp\),
and put \(c=p+q+\ell\). If there is no relation, the
projection of U onto I is onto: all reports are attainable
at every x in E, so exactness forces \(c\cdot x\) constant
over E. If there is one relation, let s be its unique nonzero
mask supported inside I. Then \(s\in U^\perp\), and the
possible complete reports at any x are precisely the affine
hyperplane with sign \(s\cdot(x+a)\) on that relation.
Consequently two old states with the same \(s\cdot x\) have
identical possible report sets; exactness forces \(c\cdot x\)
to be a function of that one old contrast on E. Every
Boolean function of one bit is affine (extend arbitrarily
on an unattained value). Hence \(c\) or \(c+s\) is constant
over E. The latter is also a legal correction: replace
\(\ell\) by \(\ell+s\), supported inside the same I.

For a whole family, each cell's affine difference span D
therefore has \(D^\perp\) meeting all menus, so its size
is at most \(2^{n-b_{\rm lin}}\), where \(b_{\rm lin}\)
is the best shared linear width above. Counting labels
gives the same lower bound against arbitrary old encoders
using fixed plans. A linear basis cache meeting the menus
achieves it. The argument is not a claim that measuring
two independent old contrast bits would still force a
linear calculation on an arbitrary cell.

## 3. Adaptive plans: a half-cube cell still forces a common old bit

Assume a one-bit exact codec exists. Take a nonempty old
cell \(E\) with \(|E|\ge 2^{n-1}\). We will use only this
**one** cell to find a linear bit good for all tasks.
Ignore old-trivial queries; if all were old-trivial,
zero old bits already suffice.

### Normalize the path up to the only dependency

Fix a nontrivial query. Choose the all-zero transcript
as far as the selected restrictions on U are independent.
Each earlier report pattern remains possible for **every**
x in E because the restriction map to that prefix is onto.
The next action depends only on the common cache label and
the already fixed reports. Continue only while these are
feasible prefixes. At any reached terminal path, observations
must still span \(q|_U\) (hold x fixed and vary h).
So \(|I|\ge r(q)\) distinct independent directions are
needed and every real execution under the cap has at most
one dependent acquisition, counting a repeat as dependent.

- If the normalized path ends without a dependency,
  the same complete reports can be attained by every x
  separately using their own allowed h. Some supported
  mask \(\ell\) matches the target's U-restriction. Using
  the same report and final answer, \(c=p+q+\ell\)
  must be constant on all of E. For a nontrivial query
  \(c\ne0\), hence E is an affine hyperplane (it contains
  at least half the cube and lies inside that hyperplane).
- At the first dependent acquisition, the newly requested
  coordinate's restriction is a combination of the prior
  independent ones. Their dependency mask s is supported
  on the chosen prefix including that new coordinate,
  and \(s\in U^\perp\). If the new physical coordinate
  was repeated, s is zero (rather than a new stable bit):
  the report is already determined. There can be no
  second dependent action on any valid continuation, so
  each further independent response can again be forced
  to zero individually for each x and a shared leaf
  forces some nonzero global correction. This again
  gives an affine E.
- Otherwise \(s\ne0\). After the zero prefix the dependent
  report yields exactly \(s\cdot x+s\cdot a\); the second
  term is public. For each nonempty branch
  \(E_b=\{x\in E:s\cdot x=b\}\), continue by choosing
  zero for every **subsequent** report. This is an
  inductive construction of feasible prefixes, not a
  posthoc assumption that a branch agrees across x.
  Given any reached prefix on that branch, a valid
  completion needs rank at least \(r(q)\), so no further
  selected restriction can be dependent. Adding an
  independent row to the existing projection allows
  every requested new value for each old x separately;
  the earlier dependent row is then satisfied by its
  known branch relation. No same actual h is being
  assumed across different older states. Thus this
  branch's final transcript and chosen addresses can
  be shared across all its older x.

For each nonempty \(E_b\), take a matching live mask
\(\ell_b\) on that branch's positions. Exactness makes
\(c_b=p+q+\ell_b\) constant with value \(k_b\) on \(E_b\).
Both \(c_b\) and \(c_b+s\) are in \(M_j\): toggling by s
only changes whether to use already read coordinates,
not the read count or the requirement on U. Because
our task is nontrivial, neither is zero; therefore
\(c_b\notin\operatorname{span}\{s\}\).

### Near half, the cell shape is forced; polarization recovers the common coset

Each nonempty \(E_b\) lies in the intersection of the
two independent affine hyperplanes
\(s\cdot x=b,c_b\cdot x=k_b\), so it has at most
\(2^{n-2}\) elements. An empty branch obeys this bound
as well. Since \(|E|\ge 2^{n-1}\), both must be present
and exactly fill those intersections (for \(n=1\) the
independence case cannot occur). We have equality, not
merely containment in a set of good histories.
The indicator that is **zero on E**, and one elsewhere,
is therefore exactly the Boolean function
\[
 f_E(x)=c_0\cdot x+k_0+
           (s\cdot x)\big((c_0+c_1)\cdot x+k_0+k_1\big).
\]
If E is affine (whether from this formula or the common
path case), it is a half-space defined by one normal c.
For a fixed linear codec storing that c, any reached
leaf in this affine cell must admit a correction in
\(\operatorname{span}\{c\}\) by the affine-pair
readout argument in section 1. Therefore this line
meets all menus (zero serves the old-trivial ones),
and storing c works on both cosets.

If E is **not** affine, every nontrivial query must
have the nonzero s case, with
\(d=c_0+c_1\notin\operatorname{span}\{s\}\).
Polarize its indicator:
\[
 f_E(u+v)+f_E(u)+f_E(v)+f_E(0)
       =(s\cdot u)(d\cdot v)+(d\cdot u)(s\cdot v).
\]
Its radical is \(\operatorname{span}\{s,d\}^\perp\)
because s,d are independent. Thus the two-dimensional
plane \(L=\operatorname{span}\{s,d\}\) is determined
by the **same indicator f_E** for every task, even if
the actual dependent read and routing were different.
Each task's correction menu contains
\[
  \{c_0,c_0+s,c_1,c_1+s\}=c_0+L .
\]
On \(L^\perp\) the indicator restricts to \(c_0\cdot x+k_0\),
and \(k_0=f_E(0)\) is also fixed. Hence any two tasks'
choices of \(c_0\) agree as linear functions on
\(L^\perp\), so their difference lies in L. Their
affine cosets \(c_0+L\) are the **same**.
Choose any representative of this common coset; it is
nonzero since a task's menu excluded zero. Its single
linear parity is enough for every query. This proves
one-bit linear optimality without assuming nonlinearly
encoded cells never work.

## 4. What is proved, and what remains open here

- The fixed-plan result applies to **all** tasks and any
  old width under the one-spare-read cap.
- The adaptive result rules out a nonlinear improvement
  from zero or one old bit, for any such mixed family.
  With two tasks the best linear code needs at most two
  bits (store one eligible correction per task), so no
  separation is possible at all for two tasks here.
  More generally if the best linear code needs at most
  two bits, nonlinear cannot improve its width.
- If a counterexample exists in this regime, it must have
  at least **three tasks**, attain a smaller old width
  of at least **two bits**, and use genuine
  response-dependent routes. More specifically at least
  one relevant normalized route must use an early
  dependent observation to learn an old contrast
  **before** choosing a later pilot. If the dependency
  was always terminal on the normalized zero-prefix paths,
  the read set after its two outcomes would be the same,
  and the one-contrast fixed-plan argument on that shared
  set would force one global correction per cell.
- The half-cell proof **does not** extend merely by
  revising a bit count. At two bits the largest cell
  may be just one quarter of the cube. Each branch may
  now be a proper subset of its candidate affine
  quarter; E's indicator need not be the displayed
  quadratic, and different tasks' compatible quadratic
  supersets need not have the same polar plane or
  correction coset. E.g., the quarter cell on four
  coordinates with \(x_1=x_2=0\) lies in both zero sets
  of \(x_1+x_0x_2\) and \(x_2+x_0x_1\).
  The coincidence on E does not give equality of the
  two functions or their polarizations. This only
  illustrates where the proof fails, not an actual
  nonlinear cache separation. Larger adaptive widths
  remain unresolved by this work.

The [pinned coordinate-copy volume study](https://github.com/20171806011/EM-FloatFormer/blob/97bcd6dfe0c239fcc3e66b6762957433afa8cba3/research/dec08_parity_read_volume/README.md)
has a named linear-vs-arbitrary gap at eight bits / two reads
in its report. Physically no fresh innovation there means
\(r(q)=0\); two allowed reads are **two** spare reads, not a
counterexample to the present result. The earlier
[one-read parity results](https://github.com/20171806011/EM-FloatFormer/commit/8725b7d50b084e950d91bafeb8538b26a3595959)
study current/old-copy parities without arbitrary mixed
trusted affine U. The new result rules out nonlinear advantage
under the stated single-spare resource even with mixed queries;
it does not extend unrelated hardware or noisy-accuracy claims.

## 5. Discriminating control and actual replay

A genuinely nonaffine balanced code can solve queries in this
cap. Let four old signs have a single physical half-turn only
on coordinates 2 and 3, while coordinate 0 is a stable gate.
Cache \(f=x_2+x_0(x_2+x_3)\), the old value of coordinate 2
or 3 selected by that gate. The task asks either the true
half-turn or that half-turn XOR the old gate (separate mixed
query). First physically read the stable gate, then read the
selected affected coordinate. Subtract f and add the gate
only when requested. This is an adaptive exact nonlinear code,
yet **linear old bit \(x_2\)** suffices for both (from a fixed
read of coordinate 2 and, when needed, coordinate 0). Its
normalized common coset is the four masks \(\{4,5,8,9\}\)
in binary-mask integer notation, not evidence that a nonlinear
shortcut won. The executable records a matched
old/current offset as public; all dynamic programming checks
track the target over feasible paired (old,current) states,
not just a predicted line trace.

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true SurplusRead.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Ten Lean 4.19 declarations pass: Boolean one-contrast
linearity, quarter-size saturation algebra, branch-to-quadratic
form, polar identity and radical, reconstructing a linear form
from two separating contrasts, and the common correction
representative for equal indicators. Path normalization,
old affine counting, and the full inference theorem together
are written proofs, not end-to-end Lean formalization.
The independent exact replay checks 52,224 fixed-cell tests,
1,787,456 large-cell adaptive decisions, and 128 confirmed
nonaffine indicator coset witnesses across the stated three-
and four-coordinate instances. This is a bounded structural
oracle, not an exhaustive search at arbitrary cache widths
or a measured receiver result. No RF, host inference,
spending, or acquisition.

