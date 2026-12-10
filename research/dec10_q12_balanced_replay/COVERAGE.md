# Kernel and physical replay coverage

Lean **4.36.0** and pinned mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` compile [ReplayAudit.lean](ReplayAudit.lean) with warnings as errors, and `leanchecker -v` independently replays the generated object. The [actual log](LEAN_CHECK.txt) records 13 audited declarations (none relies on a nonstandard axiom or contains `sorry`).

Lean verifies the finite three-event Fréchet inequalities, the bound restricted to a known factual-success stratum, two exact same-marginal witnesses (fair and 80% accurate), a pairwise-laws-equal witness with different triple successes, signed balanced foil cancellation (including abstention), the pointwise signed-to-changed bound, and the sharp finite nuisance-stratum imbalance inequality with an attaining answer. Sharpness of the Fréchet bounds for arbitrary probabilities via complements on a circle and grouping into physical projected strata are written; the exact finite-circle check covers 18,495 margin triples. No continuous RF data or model behavior was “verified by Lean.” The reversible DFT construction's algebra, paired tests, NumPy tolerances and reported physical counts are separate in [REPLAY.md](REPLAY.md) and [RESULT.json](RESULT.json).

Reproduce the formal check from this directory:
~~~sh
lake exe cache get
sh replay_lean.sh | cmp - LEAN_CHECK.txt
~~~
For a separate mathlib checkout of the pinned revision with its dependency cache, set `MATHLIB_DIR` to that directory. For the physical replay (NumPy 2.3.5 in this run):
~~~sh
python3 -B fetch_sources.py
OPENBLAS_NUM_THREADS=1 python3 -B replay.py | cmp - RESULT.json
~~~
Only the 24 sources requested in the published attribution manifest are fetched (permits their hashes but does not republish PCM). SHA mismatch halts. Keep any local `wav/` out of Git. Native Stage 10 states and language-model outputs are not part of this replay.
