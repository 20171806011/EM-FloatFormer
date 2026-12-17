# Can a frozen host revise one radio record without losing the other?
We joined the [fixed BRAMS evidence selector](https://github.com/20171806011/EM-FloatFormer/blob/274cdd6dd73b19f0ecd0a23b8a3f1213bc942858/research/dec09_brams_localizer_holdout/README.md) and the [frozen-host emission study](https://github.com/20171806011/EM-FloatFormer/tree/25539eb39a8142f953b6f9fec0c0f1054fee12b8) in one controlled chain. On the four new parent recordings, **16/32 directed changes had correct labels and evidence positions on both sides with an exact reader; neither way of presenting the state to Qwen retained that full correctness on any change**. Scoring relative to what the detector actually emitted, the exact reader achieved 32/32 and both host arms 2/32. These are two separate losses, not one end-to-end “model accuracy.”

## What was measured
Four 5-minute WAVs from the [Belgian RAdio Meteor Stations archive](https://doi.org/10.18758/x620ti37): 2026-08-16 and 17, 02:10 UTC, stations BEGENT and BEHASS; 6048 Hz each. All four preselected slots were available. Sixteen digital worlds (four per parent) are not sixteen independent recordings. In each 64-tile excerpt, two digital tones at −18 dB excerpt-relative RMS carry the two answers; their positions supply evidence citations. A change in one half removes its old tone and inserts the new tone at another tile of that half; the unedited half remains byte-identical. The exact front end selects the maximal raw spectral power among two candidate bins and 32 candidate tiles in each half. Its query-independent logical state is 12 bits packed in 2 bytes. A separately encoded replacement half yields the same state as the full post-change re-encode on all 32 transitions. In 8/32 cases the *waveform* changed but the selected record did not.

* **Exact typed reader:** look up each requested record from the patched dictionary, never from planted truth.
* **Qwen snapshot:** same current two records rendered as a resolved snapshot.
* **Qwen history:** same prior two records plus the addressed replacement; current records must be derived by the host. No generated answers are carried forward. Before-state queries are shared. Native history is textual, not an actual RF or persistent weights update. The snapshot and history have the same target and source records but differ in context length/recency and preprocessing.
* Ask once separately for each half; strict full-string parse of a letter and absolute two-digit tile (e.g. B@53). No syntax enforcement, reprompt or partial credit for malformed text. Distinct byte-identical prompts are evaluated only once: 78 unique greedy generations, all ended normally; 8 invalid. Edge-level denominators reuse prompts at shared vertices. [Local protocol fixed before downloading](PROTOCOL.md).

## Results
Before any change, two detector records were jointly correct against the planted labels on 11/16 worlds, and on both labels and citations on 9/16. Qwen with both records visible matched the detector on both complete records on 6/16, and the planted records on 5/16.

**After an edit** (each column denominator 32 directed changes):

| Target | Reader | Both labels | Both citations | Both complete records | Edited complete | Unedited complete | Both complete before **and** after |
|---|---|---:|---:|---:|---:|---:|---:|
| Digital planting | Exact typed | 22 | 18 | 18 | 20 | 20 | **16** |
| Digital planting | Qwen snapshot | 12 | 10 | 10 | 16 | 16 | **0** |
| Digital planting | Qwen history | 9 | 4 | 4 | 5 | 17 | **0** |
| Emitted state | Exact typed | 32 | 32 | 32 | 32 | 32 | **32** |
| Emitted state | Qwen snapshot | 12 | 12 | 12 | 22 | 22 | **2** |
| Emitted state | Qwen history | 15 | 10 | 10 | 10 | 29 | **2** |

Label-only scoring can change even the direction of the comparison: on the emitted state history gets both *labels* right on 15 vs 12 changes, but both complete records on 10 vs 12. Snapshot does not dominate every score: history more often kept the untouched record correct after the edit (29 vs 22); requiring it to be correct **before and after** gives 19 vs 18. These are exact fixture counts, not significance or independent trials. False/true labels use different hidden positions within a half, so this test separates **readout score components** but not two statistically independent latent capabilities.

**Where front-end failures occurred:** with exact typed lookup, both records matched the planting *before and after* for 8/8 edges at BEGENT on Aug 16, 0/8 at BEHASS, 8/8 at BEGENT on Aug 17, and 0/8 at BEHASS. Two dates do not establish a station effect. On the 24 transitions where the selector's edited record actually changed, an exploratory decomposition found history returned the new edited record 6 times, still returned the old record 8 times and emitted malformed answers 6 times; snapshot returned the correct new record on 18. The remaining 4 history responses were well formed but matched neither the new nor old edited record. Keeping a correct current fact addressable and emitting a faithful revision are distinct in this pipeline.

## Reproduction
Run from this directory. The sources in fixtures.json include exact URLs and WAV SHA-256s. No recordings, model weights, server executable or private accounts are needed to replay the retained generations; no new mathematical theorem is asserted and Lean was not used.
```bash
# stdlib-only recount of committed responses
python3 score.py
python3 breakdown.py

# Raw public-source replay (Python 3 + NumPy + curl):
python3 fetch_sources.py
python3 prepare.py                  # regenerate fixtures.json
# If comparing to a committed copy after replacement: git diff --exit-code -- fixtures.json

# Optional native inference, in an isolated working copy; Linux x86-64 CPU and ~469 MB model.
curl -fLsS -o model.gguf https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/resolve/9217f5db79a29953eb74d5343926648285ec7e67/qwen2.5-0.5b-instruct-q4_k_m.gguf
curl -fLsS -o llama.zip https://github.com/ggml-org/llama.cpp/releases/download/b6113/llama-b6113-bin-ubuntu-x64.zip
printf '%s  %s\n' 89fb505b9c8fc3e99e41ece50eeec651ec0ebc57b4e8e269373615405540029e llama.zip | sha256sum -c -
unzip -q llama.zip -d runtime
bash run_host.sh model.gguf runtime/build/bin/llama-server # verifies model and binary SHA-256
python3 score.py && python3 breakdown.py
```
Scores, responses, prompts, per-parent breakdowns, and the four source hashes are retained. Exact generation is conditioned on weights, binary, CPU and prompts. The seeding formula and seeded positions are in prepare.py and fixtures.json. This is not blind natural-event labeling or RF interpretation by a language model: the host sees only textual typed records, knows the two legal labels and requested region, and performs a constrained reporting task. It does not consume raw samples, discover the task, choose a new sensor, or learn a general theory of evidence. The 2-byte budget is for the front end; prompt/context bytes and model weights are not included. No real-world transmitter moved. No training/test population inference.

## Independent replay and format sensitivity
A second clean score and CPU-generation run using the same pinned binary/weights independently reproduced the fixture, raw generations, scores, and exploratory breakdown byte-for-byte. A separate [post-hoc format check](FORMAT_SENSITIVITY.md) recovered all 11 after-edit history formatting rejects by allowing exactly the requested key prefix, yet matched both planted records with both citations before and after only 1/32 edits. The locked strict scores above are unchanged.
