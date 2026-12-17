# Can two published OTA splits serve as independent confirmation?

**No.** Both studies use the same 742 source records. Of study B's 240 nominal test frames, 100 are train frames in A, 92 are also test frames in A, and 48 are guard frames in A. In the other direction, 46 of A's 138 test frames are in B's train. The number of distinct test frames across the two is **286, not 378**. This is reuse *across* two analysis protocols. It neither establishes within-study leakage nor refutes the per-study receiver comparisons. No error rates were recomputed, and there is no evidence here of models, parameters, or labels crossing studies.

| A (rows) / B (columns) | train | dev | test | guard | total |
|---|---:|---:|---:|---:|---:|
| train | 145 | 87 | 100 | 4 | 336 |
| dev | 69 | 3 | 0 | 20 | 92 |
| test | 46 | 0 | 92 | 0 | 138 |
| guard | 80 | 32 | 48 | 16 | 176 |
| total | 340 | 122 | 240 | 40 | 742 |

## Why this is an exact join

- The [public source at 6f9821d6](https://github.com/rikluost/sdr_ofdm_dataset_v1/tree/6f9821d6390d212884fea3d6621267ebe70c7246) supplies synchronized, post-DFT IQ and transmitter-provided payload bits; it does not supply reference clocks, file-level session IDs for the TTIs, or independently timestamped capture boundaries. We identify **released records**, not independently recorded sessions, by source hash and zero-based list position. No absolute chronology or device history beyond the source is assumed.
- Study A: [adapter](https://github.com/20171806011/EM-FloatFormer/blob/ba39dd5968dbaee7b7a226a9bc78d536278fdee8/research/realdata_sdr_ofdm/adapters/sdr_ofdm_adapter.py#L315-L364) iterates source lists at index i before assigning frame_id=i (lines 849–861); the [manifest](https://github.com/20171806011/EM-FloatFormer/blob/ba39dd5968dbaee7b7a226a9bc78d536278fdee8/research/realdata_sdr_ofdm/manifests/splits.json) lists the original index of every frame. Blocks are stratified by median SINR, but **source frame IDs are not re-sorted or renumbered**. Eleven block boundaries each discard 16 frames; the measured minimum distance in release indices between retained frames of different roles is 17.
- Study B: [reader](https://github.com/20171806011/EM-FloatFormer/blob/5f88a5be984493bcb6aa164d84253b6f29876eef/research/realdata_ofdm_stress_and_theory/ofdm_data.py#L146-L178) stacks ds[i] for i in range(n); half-open split ranges and block membership are [materialized in the manifest](https://github.com/20171806011/EM-FloatFormer/blob/5f88a5be984493bcb6aa164d84253b6f29876eef/research/realdata_ofdm_stress_and_theory/results/splits.json). B discards 340–359 and 482–501 inclusive; minimum retained cross-role distance is 21.
- Independently, this audit hash-checks the raw release, enumerates metadata opcodes *without unpickling*, verifies the storage IDs, offsets, shapes and contiguous strides in source order, and hashes each corresponding raw IQ tensor and float-encoded TX payload. All 742 IQ hashes are distinct, and all 742 TX hashes are distinct. The intersections are **the very same received grids and bitstreams**, not similar waveforms or coincident payloads from separate captures. Generated CSV gives both hashes and both roles per frame.
- Roles in the ledger are the **focal received records**, not sets of model input dependencies or time windows. There is no offset for a lookback. A's [protocol](https://github.com/20171806011/EM-FloatFormer/blob/ba39dd5968dbaee7b7a226a9bc78d536278fdee8/research/realdata_sdr_ofdm/PROTOCOL.md) permits a train reference bank and explicitly declared causal, observable context; B's [protocol](https://github.com/20171806011/EM-FloatFormer/blob/5f88a5be984493bcb6aa164d84253b6f29876eef/research/realdata_ofdm_stress_and_theory/PROTOCOL.md) uses a 16-reference train bank. The table is not a dynamic taint trace of what each receiver read, and guard width is not an independence test.

## Interpreting the result

We did not find a scientific conclusion in these two reports that requires the *other* study's holdout to be untouched. Their within-study paired results remain interpretable on their stated splits. This audit is a safeguard against a **new** mistaken interpretation: do not pool them as independent evidence or call one a replication on a new capture. Guard/guard is indices 486–501 (16 frames); those are neither a second recording nor a new blind holdout. A's report [already states a 742-frame full-archive LS/ZF BER](https://github.com/20171806011/EM-FloatFormer/blob/ba39dd5968dbaee7b7a226a9bc78d536278fdee8/research/realdata_sdr_ofdm/REPORT.md). Reusing this source under a new intervention can test a mechanism, not establish new-session transfer. A new independent-replication claim needs a new, provenance-tracked, previously sealed capture, and the receiver and scoring rule fixed before revealing transmitter truth.

## Reproduce (Python 3, standard library only)

From this directory:

~~~sh
curl -fL https://raw.githubusercontent.com/rikluost/sdr_ofdm_dataset_v1/6f9821d6390d212884fea3d6621267ebe70c7246/ofdm_valset_4_8_sdr.pth -o capture.pth
python3 audit.py capture.pth replay
cmp generated/overlap.json replay/overlap.json
cmp generated/records.csv replay/records.csv
~~~

Exactly pinned public manifests are included and byte-checked on every run. Do not use Python -O (verification uses asserts). Raw capture SHA-256: e760079a888f37d8c33b21f327646930b4f2cb4511e8a309bcde22c6b1332058. Neither torch.load nor pickle.load is used. No external code, receiver or serialized object is executed. No waveform or TX payload is redistributed; identifiers are hashes.
