# Q14: When do wrong pairings make a training objective retain the wrong mode?

A cross-view objective can prefer the wrong physical mode even with infinite data and the best possible one-bit encoder. In this controlled two-mode example, it can become impossible to tell the two receiver mechanisms apart once the **pooled fraction of wrongly linked training examples reaches Δ/[2(1+Δ)]**, where Δ is the signed loading contrast. Slightly above that threshold, both masked reconstruction and the logged cross-view objective strictly keep the wrong bit in one compatible world. The true matched cross-view objective would keep the other one.

The threshold depends on **when pairing failures are selected**. If the linker uses the target reply itself, a smaller wrong fraction Δ/4 suffices. If an audit certifies a cap separately in every state, the pre-reply threshold is Δ/(1+Δ) for that stronger per-state cap, not for the pooled budget.

The most efficient new matched measurements deliberately make the two predicted physical mechanisms disagree. Measuring agreement cases adds no information about which mechanism is real. These claims concern a finite synthetic, coherent hard-limited receiver contract. They are not training results or claims about a specific existing RF corpus.

[Model, bounds, and audit](THEOREM.md) · [Lean scope](COVERAGE.md) · [independent arithmetic replay](CHECK.json)

## Relation to the existing research

- [U5 deconfounded SSL](https://github.com/20171806011/EM-FloatFormer/tree/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer) suppresses session proxies with same-session and action controls. Here even the full logged joint law, with neither filename nor timing as an encoder feature, can be identical across two candidate *true* matched-view mechanisms. It asks which pairing audit is needed before trusting such an objective.
- [Predictive sufficiency](https://github.com/20171806011/EM-FloatFormer/tree/29307fa7d2587597a5f5ddfee646ee0d7b9229a9/research/dec09_q14_predictive_sufficiency) studies a **known** measurement kernel and examples where an unlogged reference blinds it. [Near-optimal transfer](https://github.com/20171806011/EM-FloatFormer/tree/6ed1c4e9bb365309828a2a64cad4fb2e625beb58/research/dec09_q14_near_optimal_transfer) studies a **certified** view orientation and bottleneck margin. Here the matched kernel is unknown because lineage is wrong, and we obtain exact thresholds from budgets on those errors.
- [Different waveform objectives](https://github.com/20171806011/EM-FloatFormer/tree/28ff6e5f7dd446b9dfba4460d8b5eebc801a502d/research/dec09_q14_ssl_conflict) and [reconstruction versus decision change](https://github.com/20171806011/EM-FloatFormer/tree/89f1f7d11236e7a8ee933ae2f5547fcc3774fd44/research/dec09_q14_reconstruction_vs_evidence) already show objective conflicts with clean target generation; this construction isolates a pairing failure that reverses a clean cross-view objective.
- [DICHASUS offset arm](https://github.com/20171806011/EM-FloatFormer/tree/f267b215d9d3d2f6b3cba090fcb9a06ba5372c56/research/dec06_dichasus_cross_view) is an empirical offline offset comparison, not the contamination law below. No recording is downloaded or relabeled here.

The contamination interval is the conditional finite-alphabet form of [Huber's classical contamination model](https://doi.org/10.1214/aoms/1177703732). The contribution here is the exact contrast-specific pooled and conditional budgets at a matched one-bit bottleneck, their order-of-selection distinction, and the corresponding independently matched calibration design.

## Reproduce

With Lean 4.36.0 and built mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH, run:

    set -o pipefail
    ./replay.sh | diff -u LEAN_CHECK.txt -

Python 3 requires only the standard library. No model training or instrument access is needed.
