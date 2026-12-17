# Reproduce CPU receipts and Lean 4 verification

[Cube.lean](Cube.lean) compiled in Lean **4.36.0** and pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with warnings as errors. The external checker replays the object. The [actual log](LEAN_CHECK.txt) contains **13 audited declarations**. The kernel checks nuisance cancellation, the exact converse in an arbitrary abelian group and explicitly through the multiplicative theorem (e.g. the nonzero complex group), the signed differential-delay cube formula, independent same-drift cube cancellation, the old-and-one-anchor observation alias and circular-loss lower bound. These are exact math statements. There is no Lean theorem about propagation, synchronization jitter or the measured pilot's predictive fit. The independent Gaussian-rational fixture matches 720 cubes and the explicit matched single-anchor alias [EXACT.json](EXACT.json).

Run from this directory:

~~~sh
lake exe cache get
sh replay_lean.sh | cmp - LEAN_CHECK.txt
python3 -B exact_fixture.py | cmp - EXACT.json
python3 -B fetch_ranges.py
OPENBLAS_NUM_THREADS=1 sh replay.sh | cmp - RESULT.json
~~~

For the Lean check alone, `MATHLIB_DIR` may point to a separate matching mathlib checkout with its dependency cache. No TensorFlow, GPU, model service, or training is needed. NumPy 2.3.5 was used for the CPU replay.

The fetcher downloads only 12 public HTTP 206 ranges from the publisher, 24,827,328 bytes before the small calibration JSON. Expired/changing ranges, wrong size/ETag, or a server ignoring Range fail closed. The ETag and complete object sizes are version metadata, not independent whole-file hashes. Range SHA-256s and both TFRecord CRC32C checks are evaluated on actual received bytes. `raw/` is scratch and never included in the report. The pre-score predictor receives only the exported visible arrays and the allowed old calibration. Reproduction matches [PREDICTIONS.json](PREDICTIONS.json) before the separate held-D reduction; published prediction and referee-manifest digests correspond to ordered execution. Low-energy guards and all policy choices were locked before decoding numeric part-2 records. The entire parent files were excluded from fit; only fixed excerpts, not all per-file frames, were scored.
