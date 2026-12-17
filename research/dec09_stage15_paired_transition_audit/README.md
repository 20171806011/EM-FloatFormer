# Stage 15 public curve audit: 28/200 is not the same result twice

## What was checked

The newest inspectable Stage 14/Antigravity line with relevant released
outputs was the completed Stage 15 Path B curve. The later visible
[Phase 1 work](https://github.com/20171806011/EM-FloatFormer/commit/885bf2fc18aa84f5c473c08e10c306af6419f3ed)
and [host-boundary memo](https://github.com/20171806011/EM-FloatFormer/commit/5a73777a1ac82ff27bb56eb192b21d3f889c2e50)
are design/theory deliverables, not a new public scored run.
The examined Antigravity
[discovery](https://github.com/20171806011/EM-FloatFormer/commit/3b43e7d46a92cad49659cb1dd7f275ad02b5db10)
and [attribution](https://github.com/20171806011/EM-FloatFormer/commit/e5f63b5de7bc89be6b58672ea5d52919f3617019)
heads are different estimands, not the same frozen late-query test.
Scope is the public refs/source trees inspected, not private queues
or unpublished artifacts.

Pin the Phase 0 source at `51bf031b44ea2054afb2f67a49a4c967644511fc`
and its [250k arm-B curve JSON](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/results_stage15/m3b_curve_arm_b_tok250000.json)
at Git blob `64c4c6a8862ac830f9000759c6ddd67f3389759e`.
This is the highest intact **amplitude** score among the six
already-reported Phase 0 curve entries, selected as a diagnostic,
not a new candidate-selection or qualification claim. Archived run
date December 8, 09:26 UTC; NVIDIA L4, `B=8` equal-length bucket
scoring; checkpoint digest is in `exact-check.json`.
[The official closure](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/results_stage15/M3B_PHASE0_NEGATIVE_CLOSURE.md)
remains negative and both qualification panels are recorded as unopened.

## What changed at equal aggregate score

The amplitude denominator is **200 synthetic balanced twin pairs**,
not 200 recordings or 400 unrelated questions. The two members
share a prompt and nuisance construction but have opposite
stronger-burst answers; a pair is scored 1 only if **both**
members pass the structured correctness check. The comparison
keeps recipient truth. It is not a rescore where the answer is
relabeled to the swapped donor. We joined the original recipient
`pair_id` order in the public released arrays, checked unique
IDs, 10 strata of 20 pairs, and reproduced every marginal sum.

| `amplitude_ordering`, 250k arm B | After donor I/Q swap: both correct | After donor I/Q swap: not both correct |
|---|---:|---:|
| Intact: both correct | **2** | **26** |
| Intact: not both correct | **26** | **146** |

Both conditions are **28/200**, but only **2** successes coincide.
**52/200** recipient pairs change the score flag. This is zero
**net** change in one fixed panel, not equality of cases, a bound
on transfer, or population equivalence. The frozen Stage 14B
comparator passes 3/200; switching to the arm-B intact run yields
27 newly passing and 2 no longer passing pairs, for a net +25.
There is still no intact advantage over the donor-swap in this
panel. Frequency and C5 phase pass 0/200 both ways.

What the code held fixed: [swap construction](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/atomic_suite.py#L2063-L2148)
makes a within-stratum donor derangement, preserving the recipient
prompt, full acquisition metadata, required slots, evidence windows,
target and sample bounds; only the input I/Q pages are intentionally
replaced. IDs are evaluation bookkeeping, not appended to the
host text. [The decode path](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/stage14b_align.py#L543-L586)
combines prompt, frontend embeddings from those pages/metadata and
post-prompt; it selects tokens greedily. The two inference conditions
were generated separately, so this retrospective audit does not
independently rule out implementation, numerical-batch or run-to-run
effects. The released evidence shows **changed scored outputs** at
fixed designated recipients, not exclusive I/Q causality, correct
physical-feature attribution, or “the model ignores the input.” A score
flip can reflect format as well as a changed physical answer.

**Donor copying is not donor correctness.** The
[release scorer](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/stage15_train.py#L4305-L4365)
separately re-scores against donor truth and counts exact stripped
string equality with the donor's intact output. Under the emitted
complete within-panel pairing, the amplitude aggregates imply 396/400
string matches but only 204/400 donor-correct target rows. At least
**192/400** are both a donor-string match and donor-incorrect
(the intersection bound, not a directly released rowwise join).
For C5 it is 400/400 matching and 0/400 donor-correct. None of
these matching-string figures should be called calibrated physical
reading. The producer builds per-member raw/parse/provenance rows in
memory, but its [curve writer](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/stage15_train.py#L7167-L7187)
releases paired flags and aggregate donor counts, not those full rows.
We do not infer which semantic error is responsible for each flip.

## Why this still does not establish the central goal

The [public panel generator](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/atomic_suite.py#L1686-L1808)
synthesizes a separate family waveform and scoring task for each
example; [curve seeds](https://github.com/20171806011/EM-FloatFormer/blob/51bf031b44ea2054afb2f67a49a4c967644511fc/research/stage14_open_signal/atomic_suite.py#L2223-L2241)
are 152100/152200/152300. The exported pair IDs are disjoint across
families, and the producer regenerates distinct physics and prompts,
not just names. The amplitude question already supplies both candidate
evidence intervals, so these results are not an independent localization
test. Synthetic matched perturbations and training that also uses real
assets do not certify reuse of one frozen code across changed questions
on an unfamiliar real acquisition.

The narrow missing artifact is a public, **non-qualification** paired
ledger binding an independent acquisition parent and one pre-reveal
frozen-state digest to at least two later distinct task IDs, with the
correct physical targets, controlled I/Q/metadata conditions and
member output or separate format/physics flags. It would allow a
common-cache contrast without opening confidential test data or
confusing prompt-supplied evidence windows, independent groups and
within-family duplicate examples.

## Reproduce

~~~sh
python3 -B audit.py --download | cmp - exact-check.json
# Or, when the seven permitted commit-pinned public files are already in sources/:
python3 -B audit.py | cmp - exact-check.json
sha256sum -c SHA256SUMS
~~~

The standard-library script verifies Git blob IDs and source assignment/
scoring structure (static AST, no imports of producer code), reconstructs
2×2 scored transitions, and records the donor-count lower bounds.
Only published curve/closure files, scripts and an opened-panels
**status receipt** were read. No saved model state, raw RF traces,
qualification panel content, hardware run, new inference, or push.
No new theorem or Lean claim accompanies this empirical audit.
