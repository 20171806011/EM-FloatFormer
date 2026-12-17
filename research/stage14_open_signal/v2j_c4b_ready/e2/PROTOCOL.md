# E2 preregistered checks (before first output)

This is an offline CPU test of the actual Transformers 5.24.0
`Qwen3_5ForConditionalGeneration` class, **not** a trained 4B model or real C25.
Seed 613, CPU PyTorch 2.14.1, bfloat16 parameters, 4 thin layers
(linear ×3, full ×1), width 2560, vocabulary 2048. Deterministic shape-only
synthetic front end. T = [1,…,4], A = [5,…,9], B = [10,…,19], fixed tokens
799 then 1330. True tokenizer IDs belong to the native ABI only.

1. Pure T against absent and all-dark (NaN/Inf payload), four steps each,
   no slots and zero encoder calls; independently visible zeros must occupy 116 slots.
   Exactly one active signal encoding for the paired block. Each root has 116 slots
   per page, without template or extra rows. For one page the three fixed cursors
   must be A 121,122,123 and B 126,127,128.
2. R is a fresh, independent same-partition host call path with separately built
   clock and mask; R′ from empty, S single clone, AB and BA, ATB (two unrelated
   text steps in between), and N from empty all match R by question. Every
   paired order prefills once and simultaneously clones both siblings. Record
   question terminal, two fixed feedback steps and two free greedy steps. No
   cursor increment for a token only selected but not consumed.
3. O requires exact evidence at every boundary: schema, lengths, shapes, flags,
   finite values, bytes of logits/K/V/conv/recurrent/positions/masks and inputs,
   distinct branch objects and non-overlapping live storage, stable roots, unread
   and completed siblings. No numeric tolerance on O; incomplete is not passed.
4. N compares split to fresh whole and no-cache whole on matched contexts.
   Fixed and free separated; stop cross-comparison at the first differing free
   selection. Record first differing byte and full-tensor diagnostics by role.
   Preserve legacy warnings: relative L2, cosine and peak/reference-RMS limits
   (1/32, .999, .5) for logits with same argmax; (1/16, .998, 1) for state.
   For reference RMS below 2^-16 use absolute peak <=2^-16 instead of these
   amplitude tests. Report strict top-two gap > 2*peak independently. This is
   **not** a numerical acceptance rule; no new threshold and no C decision.
5. Faults must be refused, including shared masks/aliases, wrong cursor,
   common-mode mask/read and hidden state changes. Carry, key/value, position,
   endpoint cursor, transient and completed sibling cases are distinct.
   Extra masked probe is off the normal dense schedule, not an ABI extension.
6. E3 controls W, timing ledger and source binding. An injected native object
   is architecture-checked, never loaded by E2; the CLI cannot launch it.
   No approval, billing session, private data, weights, GPU, training or release.
