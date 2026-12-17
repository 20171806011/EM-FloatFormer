# Coupled fresh innovations: what an archive can certify about future reads

Small archival projections can agree **exactly** even though the
minimum cost of answering the same future question from a real
acquisition is zero in one calibrated world and large in the other.
For uniform affine innovation support we characterize precisely which
couplings are visible to a given archive and give sharp best and
worst compatible fresh-read budgets. With trusted affine support,
allowing adaptive coordinate choices does not reduce the exact
worst-case read count. A nonaffine counterexample shows that this
conclusion is structural, not a general property of fresh reads.

## 1. Separate old prediction from which new worlds remain possible

Use the grouped coherent-sign model: a current, independently anchored
coordinate in group i equals its virtual baseline bit plus one true
group rotation \(Z_i\), over \(\mathbb F_2\). The old baseline is known
**in full** to this analysis. Subtract its value from one genuine
coordinate acquisition to read \(Z_i\). One read exposes one such bit;
a computational replay sees no residual. Duplicate reads of the
same group in one fixed epoch return the same residual; a new mixed
parity instrument, hardware phase calibration or label channel is
additional information and must be charged. There is no sensor noise
or reassignment of the physical lineage here.

An original question about current mode parity has a known old
contribution and a residual query \(u\cdot Z\), where \(u\) records
the groups occurring an odd number of times. We focus on the
minimum number of **true reads**, not the old cache needed to retain
the virtual contribution or the physical reading offsets. If old
data have instead been compressed, this result does not restore
old absolute signs; the same fresh acquisition can still be
insufficient without the proper baseline.

The new exact-support model is \(Z\in\Omega=a+H\), with
\(H\le\mathbb F_2^g\) a linear subspace and \(a+H\) a fixed
coset. The entire support is allowed for each fixed eligible old
state. Exact decisions must work on every support element; the
distribution within that support is irrelevant for section 2.
For **archive identification** in section 3 we impose a stronger,
explicit assumption: the archive and future eligible physical
epochs use the same conditional **uniform affine law**, with
independent eligible epochs when comparing multiple read schedules,
or equivalently exact marginal projections of that target law are
available. A view that merely looks similar is not a calibration of
this support or of the cross-epoch assumption.

## 2. With trusted support, exact read cost is a coset distance

Let \(J=H^\perp\); these are the parity constraints, whose
guaranteed values are \(j\cdot a\), possibly nonzero.
For one revealed query \(u\), the exact minimum number of true
coordinate reads, even adaptive, is
\[
                 \min_{j\in J}\operatorname{wt}(u+j).
\]
The old computation can answer without any fresh acquisition exactly
when \(u\in J\); it then needs the independently calibrated sign
\(u\cdot a\), not just the statement that some relation exists.

**Construction.** Read the coordinates of \(e=u+j\) attaining the
minimum; then \(u\cdot Z=e\cdot Z+j\cdot a\). Thus a dense requested
parity may need very few reads, and it may legally read a different
group than any group named in u. The authenticated support relation
is the justification for that substitution.

**Converse for every reached leaf.** Fix an admissible input \(z\)
and a finite adaptive decision tree. Let \(I\) be the set of distinct
read coordinates on its reached path. For any
\(h\in H\) with \(h_i=0\) on I, the state \(z+h\) is admissible
and has the same successive answers and choices. So correctness
requires \(u\cdot h=0\) for every such h. Hence
\[
   u\in (H\cap\ker \pi_I)^\perp
     = H^\perp+\operatorname{span}\{e_i:i\in I\},
\]
where \(\pi_I\) is coordinate projection. The equality follows by
taking the annihilator of the sum on the right, or ordinary
finite-dimensional duality. Thus the path has read a support of
some feasible representative \(u+j\). Since the argument holds
on every reached leaf, adaptivity and randomization with zero
error on the finite support do not save worst-case cost. For
randomized policies fix the tapes correct for all support elements
(restrict to the full-probability finite intersection).

If the fresh acquisitions must finish **before** learning which
future query \(u\in Q\) is asked, the exact shared number is
\[
      \min\{|I|:\ Q\subseteq J+\operatorname{span}\{e_i:i\in I\}\}.
\]
Each leaf has to determine every future parity, and an optimal
fixed subset gives all of them. This is generally larger than
the maximum individual read cost with q revealed first. The
fresh budget here is not silently amortized across additional
future physical reads, nor does it count compute time or the
bits needed to retain the resulting physical observations.

## 3. Exactly what a partially paired archive discloses

Let \(\mathcal A\) list the subsets of groups whose same-epoch
joint marginal laws are actually available. For a completely
covered r-probe archive these are all subsets of size at most r.
The relevant masks are
\[
B_{\mathcal A}=\{v:\operatorname{supp}(v)\subseteq I
                     \text{ for some }I\in\mathcal A\},
\]
including 0 even with no physical coverage. Repeating old subsets
or joining groups across independent acquisition epochs does not
add a same-epoch projection.

For \(Z\) uniform on \(a+H\),
\[
  \mathbb E[(-1)^{v\cdot Z}]=
   \begin{cases}
     (-1)^{v\cdot a}&v\in J,\\
     0&v\notin J.
   \end{cases}
\]
For the second line translate \(Z\) by a direction \(h\in H\)
with \(v\cdot h=1\); this is a probability-preserving involution
flipping the sign. For the first line the parity is constant.
All character expectations supported on I determine the entire
joint law on I: to recover probability mass at bit pattern b,
expand \(\prod_{i\in I}[1+(-1)^{Z_i+b_i}]/2\).
So exactly the **signed** relations in \(J\cap B_{\mathcal A}\)
are observed. Two uniform affine worlds agree on all the licensed
laws iff they have the same such mask constraints and signs.
This says more than comparing unconditional single-read accuracies
or recording counts; it does not infer an affine law from
one of its incomplete projections.

The result is unchanged for an adaptive archival policy for which
every attainable probe set is contained in an authorized aperture.
Fix its random tape. A particular path's probability in one epoch
is the probability of its specified observed coordinate values on
that path's set: the actions are determined by the preceding
values. Hence identical allowed marginal laws give identical full
transcript laws. With independent fresh epochs this persists when
choosing later policies from earlier epochs. In particular no
number of epochs at that same aperture budget distinguishes the
candidate couplings below. Inter-epoch correlation or identifying
metadata are not silently ruled out on a real instrument; this
is an equality result under the declared scope.

### Sharp compatible fresh-read bounds

Let \(K=\operatorname{span}(J\cap B_{\mathcal A})\) with the signs
of the observed relations extended linearly. The known signs are
consistent by the model. A compatible alternative dual \(J'\) is
precisely a subspace containing K with no new constraints supported
in \(B_{\mathcal A}\); its affine sign map extends the known signs.
Every such map is realized by some offset since a linear functional
on a subspace extends to the whole space. The largest compatible
support is the coset of \(K^\perp\) with those known signs. It is
one of the admissible worlds, and any compatible support is
contained in it. **No additional constraint on true rank is assumed**
in these extrema; a trusted independent rank bound may narrow the
compatible set.

- **Worst compatible and robustly certifiable cost:**
  \(d_{\rm Ham}(u,K)=\min_{v\in K}\operatorname{wt}(u+v)\).
  One can use a known signed relation from K and physically read
  the remaining modes, which works across all compatible models;
  the maximal compatible support proves the matching lower bound.
- **Best compatible cost, if the true model were later certified:**
  minimize \(\operatorname{wt}(e)\) over \(e\) such that
  \(h=u+e\) either lies in K or \((h+K)\cap B_{\mathcal A}=\varnothing\).
  Indeed an alternate dual can contain a new relation h iff the
  span of K and h introduces no forbidden observable parity.
  For \(h\notin K\) this span has exactly the two cosets K and
  \(h+K\); if the second does not meet the archive-visible masks
  it is itself a legal choice of new constraints. In a completely
  covered r-aperture archive this condition is exactly
  \(h\in K\) or \(d_{\rm Ham}(h,K)>r\). A relation with a high raw
  weight alone need not be invisible, because adding a known
  relation can lower its weight.
- These best compatible costs are per future query, and their
  unknown relation signs are not licensed by the archive alone.
  Simultaneously making an entire query family virtual in some
  compatible world requires
  \((K+\operatorname{span}Q)\cap B_{\mathcal A}\subseteq K\).
  Even independently plausible query relations can compose
  to a forbidden short one. This is a feasibility statement
  about support, not permission to assume the optimistic world
  instead of independently checking it.

Thus one can compute what is *already certified* and identify a
specific unresolved relation that would change the authentic
read budget. An archive-estimated distribution with finite
sampling error is not an exact marginal law. In particular, a
finite run with no observed failures does not establish that
an unrecorded parity is constant. A physics-based calibration
promise or a statistical result at its stated uncertainty is
a different kind of certificate.

## 4. Two paired experiments that distinguish plausible stories

**Same rank and identical shallow archives, costs zero or half the blocks.**
Partition \(2m\) groups into fixed halves A,B with \(m\ge2\).
Let one world have exactly the homogeneous constraint
\(\bigoplus_{i\in A}Z_i=0\); let the other impose only the
analogous constraint on B. Both are uniform of rank \(2m-1\),
and they agree on every same-epoch marginal supported on
at most \(m-1\) blocks. An \(m-1\)-read adaptive archive is no
better. Now ask the parity on A. The authenticated first
support needs zero reads; the second needs m, because the
only nonzero dual mask covers B and adding it only makes
the target mask larger (from m to \(2m\)). At \(m=4\)
both supports have 128 realizations and match every at-most-
three-read law. This ambiguity survives knowing that their
ranks coincide.

A targeted control is to read **all m groups of A in the
same valid new epoch** and compute their parity. The induced
distribution is constant zero versus a fair bit, and this
read threshold is exact for distinguishing the two laws:
no shallower licensed policy has different output
probabilities. One sample is not a certainty certificate of
which model is generating the experiment when the parity
is zero; their supports intersect. Under independent held
epochs, seeing any positive parity on this control refutes
the first point model. If using this fixed control across N
epochs, declaring the second model only on a positive parity
has zero false positive risk and \(2^{-N}\) miss under the second model.
This sample conclusion is conditional on their exact noiseless
laws; real instrument noise or selective delivery changes it.

**A genuinely low-rank coupled comparison.** Label \(g=2^m-1\)
groups by all distinct nonzero vectors \(v_i\in\mathbb F_2^m\)
(\(m\ge2\)). For a single uniform \(V\in\mathbb F_2^m\)
let \(Z_i=v_i\cdot V\). Distinct pairs of nonzero binary
vectors are linearly independent, so each single or paired
new-group marginal is identical to that of independent
fair group innovations. But a parity query reduces to
\((\sum_{i:u_i=1}v_i)\cdot V\), hence it needs zero reads
if the sum vanishes and **one** otherwise—the corresponding
group exists. Supporting *every* late parity before the
query reveals which one requires m true bits, because all
m latent degrees must be distinguished at every terminal
leaf. Under the full independent support each query needs
its original Hamming weight. For \(m=4,g=15\), the parity
of 14 groups needs 1 versus 14 reads, and the regular pair
archive sees no difference. A preregistered third group
whose label is the sum of two known labels gives a minimal
three-read distinguishing control in this explicit comparison.

## 5. Nonaffine caveat: why genuine coupling does not always remove adaptivity

With only an arbitrary known support, an adaptive leaf only
needs to exclude conflicting points in **that** fiber.
An observation set good on one leaf need not be good in every
fiber as it was for affine support. For a concrete exact
counterexample, let the fresh residual have m address bits
indicating \(A\in\{0,\ldots,2^m-1\}\), and \(2^m\) payload
coordinates. The only possible nonzero payload bit is at
address A and its value U is free. With the old baseline
known, the task is the parity of **all payload coordinates**,
namely U. These are actual fresh residuals: the address
here is not a pointer from the older cache or a reread of
old content.

The exact adaptive cost is \(m+1\): ask all m new
address bits followed by the selected payload. For the
lower bound consider a reached path with U=0. If k distinct
address bits were checked, \(2^{m-k}\) addresses remain
consistent with the same zero-payload responses; payload
zeros did not eliminate any real U=0 address. Each surviving
address's payload must have been read, otherwise changing U
at that address yields the same path and reverses the answer.
Thus the cost is at least \(k+2^{m-k}\ge m+1\).
A fixed selection must read all \(2^m\) payloads: for each
address two worlds with equal address bits differ only at
that payload. The exponential gap does not contradict
the affine result; the support of these mutually exclusive
defects is nonaffine for \(m\ge1\). This is the usual
address-tree mechanism, here illustrating the limit of a
trusted affine model rather than establishing a new general
decision-tree result.

## 6. Scientific scope and replay

- The [old/true fresh exact frontier](https://github.com/20171806011/EM-FloatFormer/commit/526e4c02803fdc08c314d6392fc2e866746b7e51)
  concerns all residual groups with full conditional support and a
  shared old cache. That full-support case has \(H=\mathbb F_2^g\),
  so the exact live read threshold reduces to \(\operatorname{wt}(u)\).
  We now separate the physical read threshold under partial support
  from the old compression; rigorous old-cache tradeoffs for every
  coupled H are not implied.
- [Common-noise parity](https://github.com/20171806011/EM-FloatFormer/blob/8c664c8e722dbf61bfaf5ffb9220c0f2245fb0f5/research/dec08_common_noise_parity/README.md)
  can cancel a shared measurement error when the target is an
  **old** contrast. Here the group rotations are the true new state;
  a calibrated high-order relation can substitute *only* where it
  really fixes that target. The [old address/content study](https://github.com/20171806011/EM-FloatFormer/commit/7d32de30163de3832a08eee85a1519e5cda7b8a6)
  exploits addressing externally retained old content, not a just
  acquired address and mutually constrained live payload.
- [M8 lineage-lifetime](https://github.com/20171806011/EM-FloatFormer/blob/2296b65f1fd2d7d7b90bcad921e129126e7757db/research/m8_lineage_lifetime/README.md)
  infers first failure using whole-lineage audits under corruption;
  this theorem conditions on a fixed transition law. Two shallow
  archival sampling schedules may not distinguish any high-order
  constraints without crossed calibration, even with perfect true
  timestamp, source IDs and known rank. The late forecast here is
  a binary coherent-state abstraction, not continuous A2 asymptotics.
- To test a coupling rather than guessing it, log the frozen
  virtual subtraction, epoch and physical group IDs, actually
  covered **same-epoch** aperture sets, query reveal time, and what
  action supplied the missing sign. Preregister one differentiating
  high-order observation and score it on held independently
  anchored epochs. No fresh RF, inference, quota, or external
  experimental result is claimed here.

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true PartialInnovation.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Sixteen Lean 4.19 declarations were checked in the kernel, including
adaptive-path invariance under affine directions, the necessary
annihilation condition at every leaf, the one-relation-visible
criterion, opposite-sign pairing, the nonlinear address-depth lower
inequality, and finite couplings. General vector-space dimensions,
probability-law identification, simultaneous budget formulas and
their interpretation are written proofs, not end-to-end formalized.
The independent exact replay examines 372 affine supports, 5,370
single-query decisions, 1,116 shared-query decisions, and 27,628
sharp archive-compatible extrema across 25 menus; also the equal-rank
aliased worlds, all simplex parities and the finite nonaffine
adaptive comparison.

