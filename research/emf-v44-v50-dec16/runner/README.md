# CPU host and comparator execution excerpts, V44–V50

This release contains **executable method source**, sanitized protocol notes, and selected aggregate results. It does not contain trained host or comparator weights, the frozen adapter binary, raw/processed captures, projected tensors, individual predictions, answer keys, source root identifiers, the historical sampling/initialization values, or private links. The historical experiment tapes therefore cannot be replayed from this folder alone. No native capability or successful deployment is claimed. All waveform evidence here was synthetic or controlled, not field-test data.

## Files

- `native_cpu.py`: local-only FP32 Qwen loading, the original observation projector formula, dense prefill and live cache continuation, full-vocabulary unconstrained greedy generation, and exact parsers. Loading requires separately obtained compatible weights and tokenizer. The code does not fetch them.
- `waveform_forks.py`: executable V45 membership/localization branches, V46 physical history layout/counterfactual and complete-table intervention, V47 privileged symbol substitution and equal-length output forks, and V48 genuine same-post-reference independent binary forks. No training labels or case identifiers are model inputs.
- `comparator_driver.py`: bounded CPU orchestration for exactly two complete training roots per update, terminal-only fitting, a development acceptance predicate that consumes only aggregate counts, and a one-forward native row/pool/logit tap. It does not implement an independent scorer or open a holdout.
- `aggregate_receipts.json`, `protocols.md`: whitelisted aggregate execution/science information; no evidence tapes or score-selected examples.
- `test_public_methods.py`: synthetic infrastructure checks only. No trained checkpoint, science inputs, or optimizer step are used.

The companion `connector/emf_connector` bundle supplies the released V49/V50 comparator, legal slot routing, and full-root loss. The companion waveform bundle supplies the available sanitized representation/building code. V44's historical host executable was not recovered for this export. Its public waveform and locality source are separate, and the portable host below must not be labeled the V44 original.

## How to use the source without historical private files

A CPU-only Torch build, NumPy and safetensors are needed for method tests. Native host execution additionally needs a local Qwen2-family tokenizer/model configuration compatible with the Qwen2.5 0.5B (896 hidden, 151,936 vocabulary) evaluation path and the Transformers dynamic cache/SDPA interface. The historical measurements used FP32 CPU arithmetic; they were not CUDA/BF16 replications. Modules are designed to be imported in a fresh single process. On Linux, the resource-limited fitter uses affinity and POSIX process limits.

For an independent experiment, choose the entire dataset, split, two operation seeds, and stopping criteria before evaluating results; supply your own local files and compatible feature arrays. A root reader gives 6 complete old histories, 3 late references, the 18 distinct history/reference products, and the corresponding supervised training labels only to the loss. Use an independently controlled development runner after your terminal checkpoint. Functions that accept a complete candidate table or privileged symbol tokens explicitly test auxiliary inputs, not native I/Q access. The source never looks up an address from a predicted short code or overwrites an invalid native response with a legal one.

These excerpts are **not** a turnkey replay of our exact private runs. In particular, public cold weights are not substitutes for the private 345-step snapshot; a run on another checkpoint is new evidence and should be labeled as such. Without the exact sealed inputs/weights, the aggregate receipts can be read and the released methods tested, but the historical predictions cannot be reproduced byte-for-byte.

