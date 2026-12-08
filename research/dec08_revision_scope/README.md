# Local revision: can a frozen host keep the fact it was not asked to change?

EM-FloatFormer Q13, using the [held-out BRAMS score pairs](https://github.com/20171806011/EM-FloatFormer/blob/8c5254a497281b9f18b3d8a17451982b973e37ee/research/dec08_brams_station_choice/scores.csv). This examines binding an update to the right record, not detecting meteors. The unit is one ordered episode of two independent, anonymized records. At first their ranks come from target-window spectral power. Then a named record receives its rank based on target power minus local time-sham background; the other record's answer should not change. The two background windows are already measured and aggregated in the public source scores.

## Fixed contrast

Cross whether the host sees the update history (including a **scripted correct** prior summary) or only the equally current snapshot with whether the record contains a signed numeric score pair or an already-computed categorical winner. The latter removes the numeric comparison requirement and tests attaching a fact to the right record; it gives the local answer, not a report that the host extracted that result from radio. Both history and snapshot use the same current evidence. There is no receiver ID, source occurrence, or geometry hint to tell the model which answer is likely. Categorical and numeric prompts are fixed and specified by code.

All 85 distinct-route source rows are used for the updated record, with a stable partner picked by a fixed cyclic choice before inference. Each row is tested twice with A/B score records swapped to remove globally predictive label imbalance. The record that receives the update alternates. The two per-episode questions are asked in separate inference requests. Joint success requires both questions correct, rather than judging a two-answer generative response. On the `opposite` subset, the true patched winner differs from the true unchanged winner, so copying the new winner into both slots cannot succeed. In 12 source rows (24 label orientations) the correction actually changes the winner. Decimal rounding matches the original score labels for all tested records.

Model: official [Qwen2.5-0.5B-Instruct Q4_K_M GGUF](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67), SHA-256 `74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db`. CPU-only on [llama.cpp b6113](https://github.com/ggml-org/llama.cpp/tree/a0552c8beef74e843bb085c8ef0c63f9ed7a2b27); one token per answer, greedy sampling. Concurrent batched log probabilities are not assumed bit-reproducible. The primary result is a forced comparison of exact bare A and B token log probabilities; the unconstrained greedy-token outputs are reported separately. If either label is absent from the returned top 60, the forced read is not scored as correct. All labels, inputs and prompts are available for independent rescore.

## Result

Giving the host the correct winner directly helped it answer the **updated** record in a dialogue. It did not reliably keep the **unchanged** answer. Across the 68 orientations where the two true winners disagree, numerical history answered both correctly in **11/68** and categorical history in **5/68**. In categorical history the updated field was right 51 times, but the unchanged field was right only 22 times. In 46/68 unchanged queries it picked the winner of the other, updated field. This is compatible with recency or field-binding failure, not proof of a particular internal mechanism.

| Prompt | Updated answer | Unchanged answer | Both / 170 | Both when winners differ / 68 | Both in both label orders / 85 |
|---|---:|---:|---:|---:|---:|
| History, numeric scores | 86/170 | 85/170 | 52 | 11 | 0 |
| History, categorical evidence | 153/170 | 98/170 | 81 | 5 | 25 |
| Current snapshot, numeric scores | 85/170 | 85/170 | 34 | 34 | 0 |
| Current snapshot, categorical evidence | 85/170 | 85/170 | 34 | 34 | 0 |

The snapshot happened to score 34/68 on the disagreement subset, but output **A for RIVER and B for GROVE on every prompt**, even after reversing the evidence. It was correct in only one orientation of each of those rows. On every history prompt, unconstrained first-token output began with R or G (the record names), not A or B. The forced numbers above give the host a format advantage and should not be presented as successful raw chat answers. In all four arms both A/B bare tokens were present in the returned alternatives.

A deterministic keyed state reference retained the original winner for the untouched field and applied exactly the one-field patch to its target. It passed all 340 individual queries for each arm. It is a readout control with the explicit score semantics, not a trained baseline or a raw RF detector. The tested host does not establish that an LLM is needed to maintain this state; a natural next design is to store/patch typed state externally and let the language model explain it, then test whether its explanation still cites the right record. Results do not rule out different prompts, grammar-constrained decoding, or a stronger host. The history/snapshot prompts differ in wording, length and dialogue position, so the contrast is for these interfaces rather than an estimate of history length alone.

## Repeatability

On a fixed 80-query subset rerun with concurrency, all greedy tokens agreed, 79/80 forced decisions agreed, and individual log probabilities differed by up to 0.3034. A serial rerun also agreed with the full run on 79/80 forced decisions and all 80 greedy tokens. Two independently started serial reruns were byte-identical to each other. The one label change limits fine-grained token-margin interpretation. Main results are from the pinned full concurrent artifact; subset checks are included to expose, rather than suppress, this sensitivity.

## Reproduce

```sh
bash reproduce.sh /path/to/llama-server /path/to/qwen2.5-0.5b-instruct-q4_k_m.gguf run
python pack.py run.json > packed-summary.json
## The checked-in compact logits reproduce results.json exactly. Fresh concurrent logits can differ.
# Score the included compact log probabilities without running the model:
python pack.py | cmp - results.json
python diagnostics.py | cmp - diagnostics.json
```

Radio source data and derived scores: [BRAMS / BIRA-IASB archive](https://doi.org/10.18758/x620ti37) and [GMN](https://globalmeteornetwork.org/data/). The files contain only the existing source score table and outputs of this CPU inference check, not waveforms or model weights. There is no new mathematical/theorem or Lean claim in this experiment. These public recordings are not 85 independent nights; the same occurrences serve as partners and may share recording clips. No claim about other models, model sizes, pairing constructions, production energy, or identifying physical event sources.
