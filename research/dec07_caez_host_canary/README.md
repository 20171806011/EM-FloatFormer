# The four bytes held evidence. Two small language hosts mostly did not use it.

We separated **information in the record** from **the host's ability to use it**. The same four-byte relative-strength representation supported direct cross-week positioning in [the earlier CAEZ experiment](https://github.com/20171806011/EM-FloatFormer/blob/93dc65767f6e434c67e2acdf240952a902fc334f/research/dec07_caez_relative_gain/README.md). Here, ask a much easier late question of the physical representation itself: of two named receivers, which has the higher or lower signed level? The exact answer is defined by the stored values, not an uncalibrated RF truth claim.

| Diagnostic | Direct integer comparison | SmolLM2-135M-Instruct Q4 | Qwen2.5-0.5B-Instruct Q4 |
|---|---:|---:|---:|
| Complete record correct | 96/96 | 48/96 | 50/96 |
| Both answers correct before/after swapping requested coordinates | 96/96 | 0/96 | 6/96 |
| Response changes when requested coordinates swap (should change) | 96/96 | 0/96 | 9/96 |
| Response changes when irrelevant coordinates swap (should stay the same) | 0/96 | 0/96 | 11/96 |
| Presence-only control correct | unanswerable | 96/192 | 96/192 |
| Erased control correct | unanswerable | 96/192 | 96/192 |

The larger of the two hosts shows occasional sensitivity, but is not reliably binding the **requested** pair: irrelevant values flip its forced answer at least as often as the relevant ones on this fixture. The smaller host never flips on a relevant swap. Its mean oracle-signed first-token log-odds is +0.0032 on complete records; Qwen's is +0.0225. Neither supports a coordinate-reading claim. A design to test next would have a small explicit comparator return the named evidence and sign, then ask a host to explain that result; this benchmark did not evaluate that design or assign it credit.

## What the canary does and does not test

- 12 deterministically selected Week 2 acquisition windows from the earlier timing test block, once the first packet from each receiver has been reduced to four signed byte coordinates. The physical data block is not a new capture. The late comparison and swap labels are new counterfactual canaries; swaps themselves are not physical experiments. For each record use two disjoint pairs and counterbalance higher/lower plus A/B option assignment. The 96 rows are not 96 independent recordings.
- Scoring is a two-choice comparison of **raw first-token** log probabilities on CPU, not a constrained generation success metric. Both label token IDs are checked as single-token appends at the exact prompt boundary. The unconstrained next token was literally A/B on 83/96 of the smaller host's complete prompts and 96/96 of Qwen's. Models get matched ChatML framing with their templates' system/user/assistant markers.
- In each information-erased condition the original and swapped latent outcomes render exactly the same input text. Labels are balanced **within text**, not just overall: with consistent two-choice answers, no language shortcut can beat 50%. A first implementation's check exposed that overall balance alone was insufficient (some receiver pairs may have a typical ordering), so exact text balance was enforced before any metrics were emitted.
- This is a direct causal check of whether changing physical-input fields predictably changes choices under one fixed prompt. It does not test semantic understanding of position, larger hosts, a trained adapter, or a different rendering. A zero response count on the smaller host is not a general statement of zero sensitivity.
- Lean verifies the non-tie swap and question-reversal identities and preservation under changing other coordinates. It does not verify empirical RF data, tokenizer mechanics, or model behavior.

See [reproduction and provenance](REPRODUCE.md), [protocol](PROTOCOL.md), and the aggregate model outputs. No real prompts or per-record radio data are included.
