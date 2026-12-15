# EMF V40 | Native text positive control was formatted but failed open-set binding
V39 is pinned at [06be6178](https://github.com/20171806011/EM-FloatFormer/commit/06be6178504c352b6d85d63031f4c687ec468a6c). The R_CLOCKMIX representation was not changed or rerun. No waveform, continuous-evidence training, or recorded RF was used in V40 A. Here the same frozen Qwen2.5-0.5B base saw plain ordered text listing both packet identities, classes and regions, then got native questions. The measurement was unconstrained full-vocabulary greedy with a prelocked seven-token horizon, format-only answer prefill, and exact short multi-token grammar. Revision resumed the actual earlier text/KV fork before appending the new reference.

Stage A official **NO_GO**; 0/64 strict. Eight development mothers (512 outputs) and 64 different held mothers (4,096 outputs), eight roles × four layouts × two equivalent wordings; paired rows do not enlarge the independent denominator. Each child answered in valid syntax; held false admits 512/512 actual absences, all 64 mothers affected. Atomic counts:

| Role | Correct/512 |
| --- | ---: |
| Earlier class |454|
| Later class |512|
| Earlier region |512|
| Later region |512|
| Target 0 true reference |512|
| Target 1 true reference |512|
| Absent reference |0|
| End-to-end same-fork revision |0|

Actual switch 512/512, physical swap 256/256, move plus stationary sibling 512/512 paired checks. Earlier-class wording 0 was 256/256; wording 1 was 198/256. All 0/512 absent answers had valid region syntax; 507/512 returned a listed region and 5 another region. A descriptive endpoint-only count of 497/512 correct revised target locations is not end-to-end correction: the preceding negative reply was already wrong. Entire responses and generated token IDs are included. First-token diagnostic is a separate scoring protocol, not a rerun of V39.

Decision: the text-interface gate halts B, but the failure is not a simple formatting failure. It is an open-set rejection/grounding failure of this protocol, with verified positive lookup and a wording effect. H_COMPRESS, H_CAUSAL, and end-to-end H_PASS are not adjudicated by a text-only experiment. The prepared B source is cold only: 24 ordered main tokens, 12 tokens per independent late reference, one 75,264-parameter projection, no training/inference/adapter/cache materialized. Not admitted to an independent recording. Follow-up should separate positive identity lookup, a genuinely balanced membership test, and same-fork correction before the next continuous run.

Prelock check: 61/64 correct in every atomic role×layout×wording cell, at least 58/64 wholly correct mothers (including required pairs), and zero valid false admissions. Pointwise exact binomial intervals and caveats are in the audit. Independent static and held audits used a standard-library scorer with fixed raw grammar. 3-core CPU affinity and ≤3 numerical threads: dev 124.992s, held 1031.103s, peak 3,292,610,560 bytes (successful held guard), 0 GPU, 0 CU, 0 fees. No repair was triggered: dev syntax was 512/512. The strongest falsification was independently pre-specified and occurred on the fresh blind set.

## Reproduce the released measurements offline
```sh
sha256sum -c SHA256SUMS
tar -xJf v40-execution.tar.xz
cd v40-execution
sha256sum -c SHA256SUMS
python3 -B test_audit40.py
python3 -B replay40.py
python3 -B describe40.py a-run | cmp - A-SECONDARY-DESCRIPTIVE.json
```
The replay validates prediction/truth/receipt SHA-256 anchors and re-scores the sealed outputs; it does not run the model. ROOT-GATES.md, A.lock.json, A-AUDIT-CONTRACT.md, the native output receipts and the independent replay are included. This export contains no weights, projection tensors, private salts, KV caches, hidden states, raw I/Q, or credentials.
