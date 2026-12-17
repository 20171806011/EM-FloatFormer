# Phase 2 V2-J A | Historical replay and input check

Base `1619bded35762e98aa66f8712908e0dc6be211cf`. Independent analysis of already exposed V2-I outputs. No new fits, no independent parent sets, no hardware or model run, no candidate selection. Historical V2-I remains NO_GO. [Proposed fit protocol](A_protocol.md) is a planning document. The execution owner must freeze the actual run manifest before fitting.

## What the replay found

- [Role replay](replay_a_result.txt) reclassifies 163,840 member decisions from the saved floating outputs and targets. All 160 directional pair vectors, 80 worst-orientation vectors and eight five-seed summaries match. These are repeated evaluations of the same historical examples.
- C25 loses 24 pairs on held-out amplitude relative to S3. Its held-out C5 BF16 intersection gains 150 pairs, with 156 unique wins and six unique losses. The single FP32-to-BF16 loss is on seed 2245900, forward member 973 of zero-based parent pair 461. The angular error crosses the fixed 45° threshold from 44.998279° to 45.013880°. The hypothetical reverse comparison therefore has deficits even before the missing fits.
- [Timing and frequency preflight](phase2_v2j_preflight.json) reproduces 56 of 56 historical comparisons over 14 cells, including all eight S3 failures. The two highest historical reference scores imply full-packet timing minima of 465/502/444 on P/ID/H in each precision. Frequency P requires 512. No historical frequency ID threshold exists.
- The first pass found no external checkpoints. After retrieving the four original files into a separate external cache, the [second pass](phase2_v2j_inputs_verified.json) verified 4/4 SHA-256 digests and exited 0. The 56 historical comparisons and all thresholds are unchanged. No model was loaded. Run this check again on the fitting machine before use. No weights or credentials are included here.

## Reproduction

From this directory in a checkout containing the five archived JSON files, run with Python 3.11+ using only the standard library.

```sh
python3 -B replay_a.py
python3 -B phase2_v2j_preflight.py
python3 -B check_preflight.py
```

Set `STAGE14_PUBLIC_CACHE_DIR` to the existing external cache root on the fitting machine. The preflight reads bytes without deserializing any checkpoint. Exit code 2 means missing or incompatible checkpoint inputs, 1 means an archive or validation error and 0 means all four inputs match. The test script uses synthetic files and checks the archived report. Its symlink test needs an OS that permits symlink creation. The scripts print results to standard output and never start training.
