# Four questions share algebraic addresses: coefficient 7/8

Fixed baseline: [f761f5c8e0ecb15fd78fe7bd715b94434355c1f5](https://github.com/20171806011/EM-FloatFormer/commit/f761f5c8e0ecb15fd78fe7bd715b94434355c1f5).
Independent branch: `research/phase2-redesigned-addresses`.

The changed intuition: a common small arithmetic period is NOT necessary
for four late questions to share cached bits. A bounded algebraic address
set supplies different well-separated projections; the one fresh sensor
reading selects the needed projected address. The cache keeps two small
offsets and the inherited coarse tangent information.

[Written proof](PROOF.md), with actually compiled core lemmas and an
explicit tested encoder/decoder, gives for the original questions
{0,1/2,1,sqrt(2)-1}, delta=1 and sigma=epsilon^(1/4),

    b_four(epsilon)=(7/8)log2(1/epsilon)+O(log log(1/epsilon)).

The inherited unrestricted endpoint converse supplies the matching leading
lower coefficient. Thus the four-query coefficient-1 conjecture is false;
the normalized four-query cost has limit 7/8. This is a written operational
theorem with partial formalization, NOT an end-to-end Lean coding theorem.
The full real-query continuum still has only lower coefficient 7/8 and
upper coefficient 1; its limit is not asserted.

The old-core repair lower bounds are unchanged: this is a NEW fine cache,
not a repair required to retain the old residues. The addresses are not
one equally spaced real lattice. No global aperiodicity is claimed: the
chosen offset map even repeats under x -> x+1. What matters is the finite
bounded two-embedding structure and its query projections.

[Independent audit of the parent's ideal-quotient alternative](ALTERNATIVE_QUOTIENT.md)
records the same norm mechanism, an explicit D-class canonical label map
with D=m^2-2n^2, and separate algebra/rounding checks. The main decoder does
not depend on that quotient-index argument.

[Verification and exact commands](VERIFICATION.md) distinguish kernel
proofs, written operational steps, numerical checks, failed build logs,
and unproved extensions. The finite matrix/period probe is exploratory;
it is neither a risk lower bound nor an exclusion of that encoder family.
Loose constants make the asymptotic code unattractive at some moderately
small precisions; no numerical fitted rate is substituted for the proof.

[Next falsifiable conjecture](NEXT_FIELD.md): fixed finite algebraic query
sets may all have coefficient 7/8, with field degree affecting constants.
The concrete next test uses cuberoot(2)-1, including its complex embeddings.
That general conjecture and the cubic candidate are not proved here.

Reproduce from the repository root with Lean 4.24.0 and pinned Mathlib:

```bash
bash research/redesigned_addresses/check.sh /path/to/pinned/mathlib4
python3 -B research/redesigned_addresses/check_code.py
python3 -B research/redesigned_addresses/check_quotient.py
python3 -B research/redesigned_addresses/probe_matrices.py
(cd research/redesigned_addresses && sha256sum -c SHA256SUMS)
```
