# Lean scope and replay

Run with Lean 4.19.0 (commit 6caaee842e94) and Std:

```sh
set -eu
lean --trust=0 -DwarningAsError=true AdaptivePilot.lean > two-channel.replay
diff -u two-channel.axioms.txt two-channel.replay
lean --trust=0 -DwarningAsError=true Frontier.lean > frontier.replay
diff -u frontier.axioms.txt frontier.replay
python3 verify_grid.py | diff - grid.tsv
python3 verify_frontier.py | diff - frontier-results.json
```

- **AdaptivePilot.lean (21 declarations with printed axioms).** The exact two-channel optimum is checked end to end for nonnegative integer amplitude ticks with signed polarity, integer local error / bias / reports, and nonnegative integer prices per tick. The report-indexed decision tree may choose any future action, stop and predict, without an imposed uniform-depth cap. `exact_integer_adaptive_budget` and `exact_integer_unbounded_zero` prove existence iff the pathwise budget is at least `(T+1)(p+q)` for finite and unbounded per-shot bias respectively, with the cheaper channel named first. These are not assertions about integer sampling of the real reports. The real interval argument uses the same adversarial construction but is written rather than kernel-compiled. The exact-grid Python check additionally allows continuous reports and continuous errors, including boundary reports.
- **Frontier.lean (13 declarations with printed axioms).** Checks admissible zero-bias paths and exact single-flip witnesses, separation of opposite signs in the ranked observations, a monotone rank cutoff, correctness on a power-of-two binary-search interval, direct and dark-reference decoders, and the numerical strict comparison for seven channels. The general real-valued asymptotic bound, aggregation of price across an arbitrary real adaptive path, actual sorting step, and arbitrary-`n` probe count are composed in the written proof, not asserted as full Lean theorems.
- All printed axiom dependencies are drawn from `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. The scripts are finite reproducibility diagnostics, not physical data or replacements for the written proofs.
