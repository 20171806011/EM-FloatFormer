# Q12/Q16: all remaining imbalance ambiguities live in two small reciprocal blocks

**Decision.** A lossless reciprocal combiner with known wiring, exact
equal-amplitude phase-diverse power calibration at each output, and one
calibrated *complex* common-input response has a simple test for whether
that information can certify all future **indexed one-window attenuations**.
Only two kinds of isolated support block can still hide which indexed tap
carries the larger power: a fully occupied \(2\times2\) two-port block or
a loop-free four-port square \(K_{2,2}\). In either block the remaining
ambiguity exists exactly if the common response is the **same at all its
outputs** and the two tap powers are unequal. One sufficiently precise
imbalance intensity at one output of each such block is necessary and
sufficient within the declared additional read menu. No such block means
no additional observation is needed in this exact model.

This generalizes [the two-window balanced blind
example](https://github.com/20171806011/EM-FloatFormer/commit/657ab9e81e986ffc7218c430d0fbcb8235f159ff).
The classical ingredients are recovering products by
[polarization](https://arxiv.org/abs/1210.7752) and the no-singleton
intersection condition for [unitary support](https://arxiv.org/abs/math/0205187).
The actual calibration implication here is their combination with a
pinned coherent common response, reciprocal propagation of the
*uncertainty*, and independent cost of resolving each surviving block.
We do not claim a new general phase retrieval algorithm or a new
classification of arbitrary unitary zero patterns.

## Model and observable information

Calibrated coherent amplitudes of \(n\) original windows are registered
as distinct mode inputs \(z_1,\ldots,z_n\) to a stable scattering/
combining view \(U\). Mode IDs and wiring are fixed. The transfer is
complex symmetric \(U^T=U\) (reciprocal) and unitary (lossless). No full
exchange symmetry is assumed. The old receipt certifies its exact
zero/nonzero pattern, a shared phase reference for the labeled coherent
vector \(c=U\mathbf1\), and the exact individually measured port powers
\[
 P_i(e^{i\theta_1},\ldots,e^{i\theta_n})
\]
for all independent input phases. This is not the observation of
phase-diverse coherent complex outputs, or an allowed beam of arbitrary
cross-output mixes. Unknown wiring of singleton rows is excluded:
their flat phase-power law would not identify which input is wired to
the output. The coherent common-vector receipt requires known input
phase and a common output phase convention, not unrelated receiver
phase offsets. The result concerns the possible *power laws* and
their intervention contrasts, not complete recovery of the complex
matrix on every support.

For a row \(h\), the character at \(\theta_j-\theta_k\) is
\(p_{jk}=h_j\bar h_k\); the constant is \(\sum_j|h_j|^2=1\).
Thus two rows with the same balanced power law have the same
off-diagonal products. A row with at least three nonzero entries
has every nonzero power fixed by
\[
 |h_j|^2=\frac{|p_{jk}|\ |p_{j\ell}|}{|p_{k\ell}|}
\]
using any two other nonzero entries \(k,\ell\). A known singleton
has power 1 on its fixed support. With exactly two nonzero entries
\(j,k\), their powers \(\alpha,\beta\) are the unordered roots from
\(\alpha+\beta=1,\ \alpha\beta=|p_{jk}|^2\); the only remaining
possibility is to exchange \(\alpha,\beta\) if unequal. All row
powers off the balanced input set depend only on these squares
and the already fixed products.

The full sweep is a mathematical shorthand, not a continuum acquisition
requirement in the no-error model. One explicit finite balanced design is
the all-ones baseline, individual input changes to \(-1\) and \(i\), and
for each \(j<k\) the two joint changes \((-1,-1)\) and \((-1,i)\).
With \(D(\alpha,\gamma)\) denoting the joint power minus both single
powers plus baseline,
\[
 D(\alpha,\gamma)=
 2\Re[p_{jk}(\alpha-1)\overline{(\gamma-1)}].
\]
The first joint setting gives \(8\Re p_{jk}\), the second
\(4(\Re p_{jk}-\Im p_{jk})\). At most \(1+2n+2\binom{n}{2}\)
input settings, each can report every port, reproduce the same
invariants. This design is not claimed sample-optimal or stable
on unknown nearly zero taps. In particular we do not threshold
noisy estimated support into an exact claim here.

## Exact block criterion

Define a support edge \(i\leftrightarrow j\) for \(U_{ij}\ne0\);
self-loops are allowed and occupy one row position. A component
causes power-law ambiguity precisely when:

* Its support is either an isolated pair whose two rows are both
  supported on that pair (including their diagonals), or an isolated
  loop-free square with bipartition of size two on either side.
* Its exact coherent row sums \(c_i\) are equal throughout it.
* Some row in it has its two nonzero powers unequal.

Each qualifying component permits exactly two possible local power
tables, and those binary choices are independent across components.

**Necessity.** Consider two compatible matrices that differ in a
squared modulus. Any changed row has exactly two nonzero entries,
and *both* squared moduli change. On an off-diagonal edge,
reciprocity propagates the same change to the adjacent row.
Therefore the entire edge-connected component consists of
changed two-tap rows. Their supports cannot meet in a lone column:
the two rows' Hermitian inner product would then have exactly one
nonzero term. If there is a loop at \(i\), its row support is
\(\{i,j\}\), and the \(j\) row already meets it at \(i\). Orthogonality
forces the \(j\) row to have exactly \(\{i,j\}\) support too; no
other row can attach. Without loops, start at \(i\) with neighbors
\(j,k\). The \(j,k\) rows share \(i\), so their second neighbor is
the same fourth vertex \(\ell\ne i,j,k\) (otherwise a loop).
The \(\ell\) row already meets both \(j,k\); its two taps are
exactly those, closing the isolated square.

For a changed row with support \(j,k\),
\[
 U_{ij}\bar c_i=|U_{ij}|^2+U_{ij}\bar U_{ik}.
\]
The last product is fixed. For an edge across two changed rows,
subtract the equations in the two compatible worlds and interchange
\(i,j\). Reciprocity makes both the nonzero amplitude difference and
the nonzero squared-modulus difference the same in both rows;
hence \(c_i=c_j\). In particular a changed row cannot have \(c_i=0\).
The common value \(c_\star\) on the component has modulus 1, by
unitarity applied to its own all-ones input. A difference cannot
be confined to only selected edges of one connected qualifying block.

**Sufficiency and independence.** The two-port block has the form
\(A=\left(\begin{smallmatrix}x&y\\y&x\end{smallmatrix}\right)\)
because it is symmetric and both row sums are \(c_\star\).
The square block has form \(\left(\begin{smallmatrix}0&A\\A^T&0\end{smallmatrix}\right)\)
in its bipartition order. There too \(A\) has both row and both
column sums \(c_\star\), forcing the same form of \(A\).
In both cases \(A\) is unitary and \(x+y=c_\star\).
Its compatible mate is
\[
 A'=\frac{c_\star}{\bar c_\star}
       \begin{pmatrix}\bar y&\bar x\\\bar x&\bar y\end{pmatrix}.
\]
Conjugation, row swap, and the unit phase preserve unitarity.
The result remains symmetric and preserves \(c_\star\). The
first product \(\bar y x\) agrees with \(x\bar y\); the second
row and (on the square) transpose have the same respective
product invariances. Thus it preserves all the balanced power
reports while swapping squared magnitudes whenever
\(|x|\ne|y|\). With the common response fixed, exchanging the
ordered powers fixes the change along each edge, and that forces
the same binary orientation of the exchange at neighboring rows.
No third local power table is possible. Disjoint blocks can be
independently replaced without altering other parts of \(U\).
Other complex phases can be nonidentified even when all powers
are identified; this proof only counts power tables.

## Indexed intervention and minimum extra measurement

On a candidate output \(i\), define a legal W\(j\) edit to multiply
only that identified original input by a known \(0<\rho<1\), preserving
phase, registration, the other inputs and the transfer. Repeating
baseline/edited views in that held test requires the same independent
metrology contract as the two-window example. For a row of a qualifying
block, the original all-ones power is 1 and
\(\Re(x\bar y)=0\), since the row norm and common power both equal 1.
Thus the two power drops are
\((1-\rho^2)\alpha,\ (1-\rho^2)\beta\).
Declare decisive when the drop exceeds \((1-\rho^2)/2\);
it selects precisely the higher-power original input. The two
compatible calibrations reverse that indexed answer. Particular
other thresholds might not split the possible effects; the theorem
concerns being able to certify **all** such effects and threshold
questions, and the stated threshold is an explicit lower witness.

For an explicit four-window case take \(x=(4+2i)/5,\ y=(1-2i)/5\).
Use the square block above, \(c_\star=1\), and fixed original
mode IDs 1 through 4. On output 1 the nonzero inputs are W3,W4.
The nominal powers \(4/5,1/5\) swap, while the labeled coherent
common response and all balanced output powers stay fixed.
At \(\rho=1/2\), the drops \(3/5,3/20\) cross the threshold \(3/8\)
on different windows. IDs are never relabeled between these two
controlled worlds. A literal swapping of \(x,y\) alone *without*
conjugation would not preserve the original cross products in
this example.

For the exact old archive, one new calibrated power scalar on one
output of a qualifying block separates its orientations by
\[
 |\alpha-\beta|\ \big||z_j|^2-|z_k|^2\big|.
\]
If the new meter has absolute error at most \(\eta\), the necessary
and sufficient certificate for that scalar is that this gap exceed
\(2\eta\). Equality has a common midpoint. This is a **conditional**
meter bound after exact support and calibrated balanced/common
data, not a noise bound for the old sweep. A block with a weak
certified gap requires more imbalance or tighter metrology.
In the read menu where each additional scalar is the intensity
at one **individual registered output**, a read from outside the
block cannot observe its orientation. Independent flip choices
force at least one discriminating scalar in each surviving block
even if sites are selected adaptively, and one suffices under the
margin. An excitation may cover many blocks in one physical shot
if the instrument can read several selected outputs, but that
does not make the several scalar reports one. No lower bound
for arbitrary interferometric/aggregate cross-output readouts,
unverified support, or finite-error old balanced calibration is
claimed.

## Reproduction and Lean boundary

~~~sh
python verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true SweepBlocks.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The rational standard-library replay enumerates degree-two symmetric
supports through eight sites and verifies the no-singleton pattern
consequence, checks direct per-port powers across four compatible
matrices with two independent ambiguous blocks, and checks the
finite phase stencil, explicit reciprocal case, unequal coherent
common-response control, and dense three-tap control. No empirical
samples or floating tolerances are used. Lean 4.19 checks nine facts:
two graph helper lemmas, both support classifications for arbitrary
types under the shared-neighbor rule, two-root exchange algebra,
energy/symmetry/common response and indistinguishable cross-products
of the exact four-port witness, its two direct causal labels, and
scalar imbalance algebra. The complex Fourier extraction, inference
from physical reciprocity/unitarity to hypotheses, complex common
response argument and general intervention metrology are written
proofs, not end-to-end formal verification. No actual native fields,
measurements, device changes or host runs.
