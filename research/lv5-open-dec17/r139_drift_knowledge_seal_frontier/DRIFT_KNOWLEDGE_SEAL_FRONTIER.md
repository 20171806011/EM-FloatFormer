# R139｜封存之前知道什么，封存之后还能补什么？
## One exact resource theorem
Fix a finite field of order Q. Payload is an arbitrary pair A,B∈F_Q^m,
unrelated to phase metadata. Declare the late receiver only after a common
archive M has been sealed with no raw rewind. Receiver A asks for A and
can observe only the named visible coordinates V of the opposite B,
masked as U=B_V+z_V; receiver B asks for B with an analogous mask of A.
The other stream's allowed ticket is NOT free. The case c announces the
legal task, V and residual phase family (not phase itself), and the
unknown phase is compatible with that case and the preseal certificate
h. A paid audit returns one matched coordinate of the **historical**
phase z at that case and costs one token; cap K throughout recovery.
No free source retrieval, truth, decoder replay, or audit channel carrying
more than one field word per response. Budget for ordinary side reads is
|V|; phase audit coordinates can be chosen adaptively from M, U and past
audit replies, but addresses/stop decisions themselves are determined by
these known values or fixed coins and add no incoming information.
Payload model is finite and worst-case zero-error, not Gaussian tails.

For a fixed h and each late case let the legal phase family be an affine
subspace a_c+W_c, e_c=m−|V_c| and r_c=dim(proj_{V_c} W_c). The exact
minimal common archive width in Q-ary words is
    m + max_c [e_c + (r_c−K)_+].
This holds including arbitrary nonlinear encoders/decoders and adaptive paid
audit choices in the converse; achievability is linear for sufficiently
large Q as specified below. The case budget K is per receiver, not the
union of both counterfactual tickets.

**Converse.** Fix a case for receiver A with outstanding e,r. Use independent
uniform A,B and z uniformly from the legal affine space. Condition on the
visible ticket U: the erased B coordinates are independent uniform and the
visible B ambiguity has r field words; hence H(A,B|U)=(m+e+r) log₂Q.
Any scheme must recover A from M and its K audit answers. Given A **and M**
one can run the other decoder on a synthetically chosen legal phase case:
its allowed opposite payload is now known A, and one fixed compatible phase
gives every subsequent audit reply. This is a proof of B's recoverability
from (A,M), not a real second ticket or pooling. Thus (U,M,audit answers)
identifies both payloads. A padded answer sequence carries ≤K log₂Q; the
choice transcript is determined by prior data and answers. This yields
m+e+r−K. An independent bound m+e comes from granting receiver A the full
phase free; knowing all masks never supplies the missing B coordinates.
Take the maximum over cases (and over the symmetric receiver). Zero-error
private/public randomization on the finite input family can be fixed on a
common full-probability event, so it does not lower the width.
For a non-affine legal set the same counting/entropy proof replaces r by
log_Q |proj_V legal phases|: adversarial exact recovery permits use of
a prior uniform on the distinct visible masks.

**Attainment.** Knowing the legal case at decode time, buy up to K
independent visible phase coordinate functionals of W_c (choose pivots of its
projected basis). The residual opposite payload is an affine translate of
a known linear space L_c of dimension e_c+(r_c−K)_+. Let k=max dim L_c;
pick a fixed k×m matrix H injective on every L_c. A random H fails for a
particular case with probability at most 1/(Q−1): union-bound all distinct
one-dimensional subspaces of L_c, each killed with probability Q^−k.
Consequently Q>1+#cases is sufficient for a simultaneous deterministic choice;
not claimed necessary. Store (A+B, HB). Receiver A uses HB and its own
candidate B affine family, solves for B then subtracts; receiver B computes
HA=H(A+B)−HB, solves for A then subtracts. Encoder/decoder agree on H and
field labels; controls include cases, pivot addresses, rank computations,
solver scratch, and transmission precision. The queries are nonadaptive
once case known and never request an original missing payload. This is a
finite static installed controller; matrix coefficients, case tables and
adjacent overhead not included in the archive count.

## One exact pre/post/change frontier, even with nonlinear certification
Set m=2t, visible V all m, old phase z0=(z1,z2) with two t-coordinate
halves. Before payload sealing a trusted certification process supplies
at most b field words of arbitrary function of z0, b∈[0,m]. It has no
payload. Hint h may be used by encoder **and** remains available to
decoders (charge its b-word side metadata/persistent state separately);
no free hidden access to old phase. After seal, one of the two halves of
the phase is overwritten by arbitrary new values; which half, c, is
announced only at recovery. The other half is unchanged. Exact worst-case
archive width, excluding the declared shared hint and paid audit results:
    m + (m − floor(b/2) − K)_+.
This is valid for every finite field, not contingent on a large-field
construction in this two-case family. In contrast if c is known **before**
the certification and sealing, exact width is
    m + (max(t,m−b) − K)_+.

**Nonlinear lower.** Some hint fiber S⊂F_Q^{2t} has |S|≥Q^{m−b}.
Its projections on the halves satisfy |proj1 S||proj2 S|≥|S|.
After one half is overwritten, its complete phase ambiguity is the new
F_Q^t times the old surviving projection of S. Hence a legal case at that
same hint has mask family cardinality ≥Q^{t+(m−b)/2}. Apply the counting
bound above (the hint is fixed payload-independent, choose a prior uniform
over compatible masks), subtract K, then round **archive words** up. The
baseline remains m. This does not restrict the prior certificate to literal
coordinate hints, to deterministic prechosen linear experiments, or to
a distribution over old phases; all such policies with at most Q^b certified
metadata values are covered at worst case. If c is known before hint
selection, the worst hint fiber's surviving projection has at least
max(1,Q^{t−b}) elements, because each surviving half value has at most Q^t
lifts; add t unrestricted new words.

**Achievability.** With late c, reveal floor(b/2) old coordinates in each
half; any extra odd coordinate may help one case but not the other.
Every case then has at most m−floor(b/2) unknown coordinates, and late tag
queries can remove K of them. If c is early, reveal old coordinates only
in its unaffected half up to t. After audits each of the two possible
ambiguity spaces is a coordinate subspace; construct common H over any
field by giving a separate unit row to common ambiguous coordinates,
then pairing exclusive coordinates of the two sets on the remaining rows.
Within each individual case all its unknown columns remain distinct
unit vectors. This attains the exact width and does not silently reserve
space for both audit outputs. To attain the “case known” bound, knowing which
half before sealing but **after** an already fixed pre-certificate is not
enough; changing the certificate's scope is part of the declared contrast.

This gives an explicit counterexample to diminishing returns in worst-case
preseal knowledge. For t=1,K=0, pinning one old phase bit from either half
alone saves nothing; pinning both saves one payload archive word. Opposite
late cases decide which single certificate went stale. More generally
two declared early knowledge words substitute for one late audit in the worst
case until the rate saturates, while full old-phase certification cannot
remove the rank t of fresh overwrite. If h cannot be kept independently
visible at the decoder, or if arbitrary emerging cases are not announced,
the quoted optimum is not a promised total physical memory or one fixed
protocol under unknown semantics. Changing to probabilistic risk would need
a new objective, not this zero-error bound.

## Prospective falsifier, not a capture claim
A future offline paired same-root I/Q test could attempt to validate the
finite sign abstraction at two calibrated, distinct reference lanes.
It would need independently logged target truth and reference/polarity
validity for each root, one held-out root split, fixed source/read budgets,
and matched same-root late reference queries. Before freezing an archive,
declare the field-symbol projection, confirm on a separate qualification
panel that all allowed clean sign reversals actually induce the stipulated
additive F2 masks, and that the overwrite leaves the opposite lane invariant.
Use separate paired strata for known old reference, one old-lane hint, two
old-lane hints, and a true paid surviving late audit. The t=1 prediction at
one late audit is required widths 3,3,2 bits; a legal protocol passing
all branches below this falsifies the declared side/independence contract,
while a certified projected-symbol model plus failure at the bound indicates
a codec/access implementation failure. A mismatched/wrong-root phase tag
and an off-grid phase perturbation are negative controls, not valid audit
successes or automatically additive sign flips. Compare actual read records
and no-match/abstain events, not aggregate pooled accuracy.
No actual waveform, phase ruler, source, instrument, host or native model was
used; the projection may fail, and this bound then cannot set device policy.
Physical energy, ADC precision, latency, transient working memory and indexing
are not predicted by counting field words.

The common-code comparison uses the classical idea of
[complementary delivery](https://arxiv.org/abs/0802.1567); the exact
robust metadata/audit exchange here conditions on explicit late disclosure
and worst affine drift sets, not a general stochastic many-decoder result.
