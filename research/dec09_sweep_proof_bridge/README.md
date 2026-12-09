# Formal coverage extension: the reciprocal two-tap bridge

This checks a previously written part of the
[balanced-sweep result at 9d6ae45b](https://github.com/20171806011/EM-FloatFormer/blob/9d6ae45b9396e4fafe21354be1cf8457f76a244a/research/dec09_balanced_sweep_localization/README.md).
It **does not** change the calibration assumptions, observation-count theorem,
or four-port fixture. The old Lean file proved the support shapes under a
stated overlap rule and particular integer identities. The new file checks
generic necessities and the simultaneous constructive switch on the reduced
two-tap region. No new numerical test or RF run is made.

## What the checked statements require and prove

**Scalar interface.** K is equipped with 0, 1, +, −, multiplication, and a
conjugation. The explicit fields of Scalar supply additive commutation,
left/right cancellation and elementary subtraction identities;
multiplicative commutation, association, distribution over addition and
subtraction, identity/zero and no zero divisors; conjugation preserves
0,1, addition and multiplication and is involutive. They are conventional
identities of complex arithmetic, not a hidden hypothesis about recovered
powers or changed entries. There is no formal Std/Mathlib complex
instance in this package. Define p(x)=x·conj(x) in the scalar domain.

**Necessity: each row has its own pin, not a common pin upfront.**
PairReceipt starts with two reciprocal matrices on supplied two-tap rows.
For any row i with taps a,b it assumes the same power sum, the same
offdiagonal product Uᵢₐ·conj(Uᵢᵦ), and the two rows' sums within U and V
equal the same given cᵢ. Distinct cᵢ across vertices are allowed.
Scalar.twoTapPowerChoices derives the two possible ordered power pairs
from scalar product and sum, without an exchange assumption.
Scalar.changedIdentity proves

~~~
(Vᵢⱼ − Uᵢⱼ) · conj(cᵢ) = p(Vᵢⱼ) − p(Uᵢⱼ).
~~~

changedForcesSameSum uses reciprocity to put the very same entry
difference in the neighboring row; a changed power forces a nonzero
difference, so its factor can be cancelled. It concludes cᵢ=cⱼ.
everyTapStatusOnWalk and changedWalkSameSum propagate the changed status
and, when changed, the pin equality along explicit support walks.
onePowerOrientationOnComponent gives one keep/swap power orientation
on every row reachable from the root. It does not assert a distinct
second table for balanced tap powers. stableTapAmplitude also checks
the unchanged-magnitude amplitude identity when the row pin is nonzero.

**Sufficiency: compatible independent flags in the supplied region.**
TwoTapNet specifies exact support, reciprocal symmetry, two taps per row,
the published overlap rule, normalized row power, and the actual
two-term orthogonality of distinct rows on a shared pair of columns.
GateCertificate permits arbitrary choices of switch flags on connected
components: flags must agree on every edge, and *enabled* edges must
have equal anchors, with p(cᵢ)=1 on enabled rows. It does not demand a
shared c between different components (or on inactive components).
The same formula simultaneously changes all selected nonzero entries:

~~~
Uᵢⱼ ↦ cᵢ² · conj(cᵢ − Uᵢⱼ).
~~~

This is the published conjugate swap: cᵢ−Uᵢⱼ is the other tap, and cᵢ²
equals cᵢ/conj(cᵢ) for a unit pin. arbitraryComponentSwitch proves that
for **any** flag function satisfying the certificate, this one
transformation preserves the reduced network and the paired receipt,
and realizes the flags in its power table. The preservation includes
reciprocity, exact support, each coherent anchor, row normalization,
and shared-support orthogonality, not just row-wise power exchange.
switchAllBalancedProducts also proves equal products for every pair
of distinct columns, including the zero terms. distinctEnabledOrientations
proves detectably different power tables whenever flags differ at
a witness with unequal old tap powers. Together these give the
at-most-two and simultaneous distinct-toggle parts of the orientation
argument in the explicitly supplied two-tap model. There is no
separate finite-cardinality theorem enumerating components.

## Limits and reproduction

The published reductions from full physical balanced phase sweeps to
invariant products, from arbitrary-support unitary rows to the changed
two-tap region and its support assumptions, and from full unitarity
to unit common anchor on that region are not verified here. The local
orthogonality predicate is **already** the reduced two-term condition;
there is no general finite-sum complex matrix equivalence declaration.
The outputs are generic algebraic logic and proofs over explicit
laws, not a complete certified reconstruction from measurements.
Metrology/noise assumptions and the claimed additional read minimum
are unchanged and outside this formalization.

The bundled SweepBlocks.lean is the unchanged source at the pinned
commit (Git blob 8465d8b9347cbb3dd2ef23529b65116f4f9bcf90;
SHA-256 cc6b7b42425a6cf8a5895e0aef6ce3caf523aaa3b08d76bd744c90493d8fa2af).
Only Lean 4.19.0 Std is needed. The 22 checked new declarations listed
in the axiom receipt use no sorryAx and nothing outside propext,
Classical.choice and Quot.sound.

~~~sh
set -euo pipefail
sha256sum -c SHA256SUMS
lean --trust=0 -DwarningAsError=true -o SweepBlocks.olean SweepBlocks.lean | diff - base-axioms.txt
LEAN_PATH=. lean --trust=0 -DwarningAsError=true SweepBridge.lean | diff - lean-axioms.txt
! grep -E 'sorryAx|error:|warning:' base-axioms.txt lean-axioms.txt
~~~
