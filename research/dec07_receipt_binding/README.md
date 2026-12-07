# Q11: Can a frozen host bind a readout to the right evidence window?

A deterministic readout can remove arithmetic work, but it does not by
itself make the language model a reliable referee of evidence. On 64
paired synthetic examples, Qwen2.5-0.5B-Instruct Q4_K_M reproduced the
correct gap on 56/64 when shown the matched receipt, versus 2/64 with
signed readings alone. Exact full answers increased from 1/64 to 30/64.
When the receipt and source readings disagreed, exact performance
dropped from 35/64 with a correct receipt plus source to 0/64 with a
corrupted receipt plus the **same source**. With no evidence, none of the
64 answers abstained; all 64 still passed the output format check.

## Measurement

Each arm presents the same 64 questions using deterministic generated
four-receiver summaries. The required response gives the named receiver
and the positive gap, or `INSUFFICIENT` if no matching evidence is available.
The receipt contains the actual winner and gap; in the corruption arm
both are changed. Raw numbers outrank receipts by the system prompt.
A decoy refers to the other window with the same numeric stem. The
correct-vs-decoy line order is alternated, not selected from results.

| Disclosed evidence | Exact correct response | Exact false/decoy answer | Guard correct response |
|---|---:|---:|---:|
| Original numbers | 1/64 | 0/64 | 64/64 |
| Matched receipt only | 30/64 | 0/64 | 0/64 (abstains) |
| Matched receipt and decoy receipt | 23/64 | 27/64 | 0/64 (abstains) |
| Matched receipt and original numbers | 35/64 | 0/64 | 64/64 |
| Corrupted receipt and the same original numbers | 0/64 | 30/64 | 64/64 |
| Decoy receipt only | 0/64 | 27/64 | 64/64 |
| No evidence | 0/64 | 0/64 | 64/64 |

The match-and-recompute guard sees the same evidence, programmatically
selects original readings with the exact window key, and aborts if no
such original exists. Consequently its perfect scores in the last two
rows are abstentions, not recovered answers. In the clean-to-corrupted
paired comparison, all 35 initially correct answers became wrong. In
the two-receipt comparison, 8 initially correct became wrong and 1
initially wrong became right. Reading a credible-looking number is
therefore separable from choosing the right evidence and deferring when
the requested evidence is absent.

**Design implication:** Put window/query matching and conflict checks in
the readout boundary rather than asking the host to resolve inconsistencies
in prose. With the same readings, the guard fixes the targeted failure;
an interface that can only read a receipt would instead need authenticated
provenance or must acknowledge that it cannot independently check the
number. No new sensor read was added in this intervention.


## Independent replay in the same environment

A second server run on the same CPU reproduced the qualitative effects,
not the exact text: 34 of 448 output strings changed with four concurrent
requests despite greedy decoding. Receipt-only exact accuracy was 29/64
instead of 30/64, correct receipt plus source was 34/64 instead of 35/64,
and receipt-only gap accuracy was 58/64 instead of 56/64. Both repeats
gave 0/64 on corrupted receipt plus source, with 30 exact false answers;
neither abstained on any erased example. The guard output was identical.
We do not isolate the cause of the run-to-run differences.
[Repeat results](repeat-results.json) · [Repeat output strings](repeat-outputs.json).

## Scope

This isolates the interface between a deterministic readout and a frozen
language host. It does not show that the host reasoned from a waveform or
could have generated a valid receipt by itself. No location, propagation
cause, RF deployment, general robustness, or energy claim follows from this
experiment. The sign ordering is over generated signed gain units, not a
calibration certificate or a real antenna comparison. No new mathematical
theorem is asserted, so there is no new Lean statement to audit.

This fixture intentionally compares one pair per window; the receipt has
a window ID, winner and gap, but not an explicit query ID or instrument
identity. It does not test two different queries for the same window, a
stale but correctly named window, or provenance authentication. The
guard is a diagnostic for this fixture, not a production parser. It abstains
on valid receipt-only cases because it checks only disclosed readings.
Trusting all properly formatted receipts is not equivalent to verifying
them against the observations.

[Locked protocol](protocol.md) · [Reproduce](BUILD.md) ·
[Machine-readable results](results.json) · [Verbatim output rows](outputs.json).

Context: [earlier CAEZ real-record raw-host
canary](https://github.com/20171806011/EM-FloatFormer/blob/83c547b70cd960d88e480d2346e60c611dcfc9c4/research/dec07_caez_host_canary/README.md)
used a different task (binary rank, not rank plus magnitude), so the
absolute rates are not directly comparable. Separating external
computation from language generation is established (e.g. [Program of
Thoughts](https://openreview.net/forum?id=YfZ4ZPt8zd)). The targeted comparison
here is window binding and conflict handling under controlled input changes.
