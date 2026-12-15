# EM-FloatFormer: V42, V43 and finite I/Q review (15 December 2026)

This archive preserves positive results, technical failures, and explicit scope limits. It does not change the main branch, propose merging, or claim measured physical RF, energy savings, or a universal theorem.

## Native host V42: completed training, failed the scientific criterion

The first local CPU attempt was unresolved after a process kill without a verified completed update. A subsequent hosted preflight dispatched the deferred data callback incorrectly; the recorded repair changes only that handoff. The admitted retry completed 345 optimizer steps on an L4 with native BF16 compute, and the final audit found changes in all 27 parameter blocks. Two native output tapes contain 49,536 responses each.

The frozen scorer originally reported **UNRESOLVED** because its shape validator accepted eight spaced letters while the frozen generator emitted six. The single-literal [compatibility replay](v42/scoring/SCHEMA6-ONLY.patch) retained the frozen inputs, model, labels, metrics, thresholds and tapes. This separately scoped evaluation reported **NO_GO**. Text A1 after fitting: 2,046/2,048; strict A1: 6/64. Text A2: 1,806/2,048; 239 malformed and three false accepts. The synthetic I/Q path passed **0/32** strict groups across its nine conditions, located 837/4,608 true cases, and produced `PRESENT R26` on every one of 576 zeroed-input queries. This is not evidence of reliable waveform use by the 0.5B host. See the [aggregate scorer output](v42/scoring/SCHEMA6-DESCRIPTIVE-SUMMARY.json), [initial CPU failure](v42/CPU-ATTEMPT.md), and [postconnector checks](v42/diagnostics/V42-POSTCONNECTOR-DIAGNOSTICS.md).

The archive keeps the original and compatibility scorer sources plus aggregate counts. Replaying the exact native trial also requires the sealed input/output banks and original checkpoints, which are deliberately **not** in this public repository. Synthetic controls below are separately replayable; they are not a substitute for such a native replay.

## V43: evidence survived in a restricted subset; the ambiguity gate did not pass

The same-input fixed likelihood reader recovered 288/288 positives and rejected 1,152/1,152 foils before projection. On the analytically invertible single-active subset (29/144 layouts), the synthetic CPU reader recovered 58/58 positives and rejected 232/232 negatives in FP32 and on direct BF16 output rounding; on those native examples the host localized only 10/116 across two phrasings despite all 580 answers being formatted. These results do not prove mixture invertibility, measured RF reliability or general identifiability.

The separate pre-registered low-confidence intake enrolled only 1/192 and 4/192 roots, both below the minimum 16: neither head-to-head representation fitting nor a new host training was run. An earlier tiny confirmation had four eligible 8/12-clock roots, mixture 4/4 versus hard 3/4 (not a reliable ranking). See [qualification records and sources](v43/qualification), [common-grid construction](v43/clock-coexistence), and [independent admission tool](v43/clock-admission).

## Scoped Codex/independent I/Q proofs

For synchronized, known-phase, ideal 0 dB QPSK (192 symbols, six independent noisy old observations), the confirmed lexicographic results are **(7 old bits, 4 fresh observations)** for random two-edit miss and false-alarm limits of 1%, and **(10 old bits, 6 fresh observations per branch)** for ≥99% simultaneous correctness across the positive and all 165,024 two-edit alternatives with fresh decision noise independent between branches. Those are distinct scoring contracts. The [independent exact proof and replay](iq/independent) verify the one-fewer-fresh-read obstructions. [The fixed eleven-bit receiver controls](iq/receiver-controls) replay hard and analog-margin variants and their limited converse. [The Codex shared-adjacency report](iq/CODEX-SHARED-ADJACENCY.zh.md) contains rational support/reconstruction data and a small independent check, but is not an impossibility theorem for the entire (11,5) case. In particular, minimum symbol distance three is an extra premise; high-success general classes need not satisfy it. General **(11,5) remains open**. The [complete Codex source export](iq/codex-source-replays) now contains 188 original public-version files across nine research groups. A [downloadable ZIP](iq/EMF_IQ_public_source_replays_20261215.zip) has identical extracted contents. See [archive and replay status](iq/PACKAGE-STATUS.md).

## Earlier archived runs

- [V37 initial](https://github.com/20171806011/EM-FloatFormer/commit/6c04b886fad45a02925844605046c963c9cd1513) and [independent reconstruction](https://github.com/20171806011/EM-FloatFormer/commit/13c721c7bcebf4bb930c480199ad68f7f42ebd28).
- [V38 repair comparator](https://github.com/20171806011/EM-FloatFormer/commit/e01727a00068938deb2e124c9284df69b7c03e6f), [V39 package](https://github.com/20171806011/EM-FloatFormer/commit/06be6178504c352b6d85d63031f4c687ec468a6c), [V40 package](https://github.com/20171806011/EM-FloatFormer/commit/8b04483c00f23fe9347967afe490813fa49bc789).

- [V41 orthogonal frozen-host gate and full replay archive](https://github.com/20171806011/EM-FloatFormer/tree/00c7d0cefd079d0273605ebf3b72db4c67e6a3d8/research/stage14_open_signal/v41-orthogonal-text-dec15).
