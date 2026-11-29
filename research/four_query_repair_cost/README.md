# Four-query repair cost

Fixed baseline: 3637bf1bb6d3f6bf412e171023f99cbec2c6d4ff.
New isolated branch: `research/phase2-four-query-repair-cost`.
The old three-query cache failure is inherited, not reproved.

[New written theorem](REPAIR_COST_PROOF.md): keeping that cache unchanged,
ALL measurable appended labels require

    w_add = (1/8)log2(1/epsilon)+O(log log(1/epsilon))

at sigma=epsilon^(1/4), even though each complete message can choose its
own action and arbitrary measurable reader. The matching upper coefficient
comes from the parent's refined-anchor label. Fixed and sublogarithmic
repairs are therefore impossible. The result concerns refinements of the
specified cache, not unrestricted encoders for four or continuous queries.

The key change is a uniform continuous target-fiber bound, followed by a
Gaussian envelope and a sum over complete messages. The label restriction
is dropped in a nonnegative integral; no map is assumed to preserve labels.
The full measure/probability assembly remains written, with its checked
kernels and [actual build evidence](VERIFICATION.md).

```bash
bash research/four_query_repair_cost/check.sh /path/to/pinned/mathlib4
```
