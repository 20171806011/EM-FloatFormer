# Four-query repair cost and retained-information obstruction

Baseline: [3637bf1bb6d3f6bf412e171023f99cbec2c6d4ff](https://github.com/20171806011/EM-FloatFormer/commit/3637bf1bb6d3f6bf412e171023f99cbec2c6d4ff).
New isolated branch: `research/phase2-four-query-repair-cost`.
The old cache failure is inherited; this stage solves its repair-cost question.
This is a research record with written proofs and partial formalization,
not a paper or an end-to-end Lean coding theorem.

## New facts and their exact scopes

| Model class | New result | Excluded intuition |
|---|---|---|
| ANY measurable label appended to the unchanged old cache; one freely chosen action per complete message | [Repair cost](REPAIR_COST_PROOF.md): w_add=(1/8)log2(1/epsilon)+O(log log(1/epsilon)) | Fixed, O(log log), or any sublogarithmic repair suffices if the colors/actions are clever enough |
| ANY complete message from which the old anchor and two residues can be recovered, with W freely discarded or redesigned | [Core retention](CORE_RETENTION.md): b_core=log2(1/epsilon)+O(1) | Repacking W alone yields a total coefficient below 1 |
| Unrestricted new encoders | Still only 7/8<=liminf<=limsup<=1 | No all-code coefficient or existence of its limit is claimed |

All coefficients refer to the original delta=1, sigma=epsilon^(1/4) path.
The extra-bit coefficient is now a genuine matching limit. Its log-log
correction is not matched. The broader retention class has matching O(1)
precision, using two full fine indices and one anchor-parity bit.

The main proof fixes an exact target and bounds its CONTINUOUS source
fiber. Label constraints are dropped inside a nonnegative integral, so
no pairing is assumed to preserve the new labels. The stronger extension
integrates the actual Gaussian density over nuisance v, after bounding the
original source density. It does not change the compact source model.

[Next encoder task](NEXT_ENCODER.md): replace the fine residue coordinate
system rather than append labels or preserve its information. The explicit
precision-dependent matrix/period family is a test of the unproved
four-question coefficient-1 conjecture, not a proposed normal form.
Any sample-specific weight choice remains part of the finite message.

## Actual verification and reproduction

[Verification](VERIFICATION.md) records 20 new compiled declarations,
73 inherited ones, full successful/failed logs, all axiom lists, source
hashes, and the exact remaining measure/probability steps. The first
milestone was published before the stronger extension as
[ad685f4](https://github.com/20171806011/EM-FloatFormer/commit/ad685f4ee280428c5d6fe52356644c8ff42a1b19).
[Publication record](PUBLICATION.md).

With Lean 4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```bash
bash research/four_query_repair_cost/check.sh /path/to/pinned/mathlib4
python3 -B research/four_query_repair_cost/check_core_code.py
python3 -B research/four_query_rigidity/check_repairs.py
(cd research/four_query_repair_cost && sha256sum -c SHA256SUMS)
```

The Python checks use standard-library Decimal at 100 digits and test
explicit upper codes. No numerical lower-bound extrapolation is used.
The earlier source/model/recording audit is inherited through
[four_query_rigidity](../four_query_rigidity/README.md) and the
[long-term plan](../../docs/LONG_TERM_RESEARCH_PLAN.md); no new GPU or
real-recording experiment is claimed.
