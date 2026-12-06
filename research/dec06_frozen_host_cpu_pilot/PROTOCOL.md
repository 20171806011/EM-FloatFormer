# Pre-run protocol: zero-cost frozen CPU host smoke test

Run one frozen compact instruct model with no finetuning. Preset model:
SmolLM2-135M-Instruct QuantFactory Q4_K_M. Use exact binary hashes and
version in the result. This is not the project's 4B host and is not a
test of neural embeddings: inputs are text renderings of the 34-byte
masked-reference benchmark.

Select 12 of its 56 matched groups by ascending SHA-256 of the fixed
domain string and base group index, not by labels or margins. Each
selected group supplies all four counterfactual versions and all six
arms, 288 rows per template. Use two fixed phrasings without examples
or tuned prompts. Compare three levels of arithmetic supplied by
the harness:
- coordinates: eight exact round-tripping float32 text values, plus
  reference if available; reader must sum and correct the sign;
- sign: supply only the sign of the sum (not the physical choice), and
  preserve reference. Reader must combine sign and polarity;
- decoded: supply sign already corrected by the reference iff both
  are present, otherwise unknown. Reader only maps sign to A/B.

Independently submit fresh prompts, one output, no trial ID, source,
arm, order, teacher output, label, neighboring context or tool.
Constrain output to A, B, or ? for every arm including missing ones.
No threshold selection on outcomes. Score unconditional correctness
against the unmasked comparator and actual geometry separately, plus
abstentions. Also score response distributions and per-group agreement
between prompt styles. Arm totals count 12 independent *base groups*
at most; the four versions share their physical source. This is a
diagnostic, not a model ranking or RF benchmark resampling from new
measurements. No claim of energy savings.
