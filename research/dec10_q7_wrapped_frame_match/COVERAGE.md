# Lean 4 and exact CPU replay

Use Lean 4.36.0 and the prebuilt Mathlib revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Both checks below use only
the files in this directory and preinstalled tools; no RF datasets,
web requests, measurements, host model or paid calls.

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py | cmp - EXACT.json
PATH=path_to_lean_bin:$PATH MATHLIB_DIR=path_to_pinned_mathlib sh replay_lean.sh | cmp - LEAN_CHECK.txt
~~~

The Lean script compiles warnings-as-errors to a fresh .olean and
independently replays it with leanchecker; all named axioms are printed.
Core statements checked: real lower time envelope and the full
anchor/receipt box iff for bounded-slope clocks; forward and reverse
strip conditions; signed ceil/floor conversion; normalized integer
potential witnessing every possible pair difference; absolute two-point
projection with a root; exact observed two-label displacement and
the weaker equality-only predicate; tag alphabet collision counting;
single-box unique epoch and two drift-clock witnesses. The label
theorem covers the full observed values of the *queried* two labels.

Standard shortest-path existence and Floyd–Warshall composition with
the certified primitives, representation of an entire multi-receiver
log by its finite graph, and realizing the worst-case tag clique by
a bounded periodic source are assembled in the written proof. The
Python audit checks that reconstruction in a genuinely separate way:
it exhaustively enumerates epoch tuples, enforces true ordering and
independent external equality, and tests each clock by forward
propagation of reachable continuous time intervals, not the graph
reduction's all-pair inequalities. It checks each attained difference
and each projected pair by reconstructing integer potentials and
feeding them back through this chronological physical oracle. One
and multiple anchors, different clock rates and bounded jitter,
invalid whole tracks, exact-boundary examples and all actual
tag pairs for K=1 through 4 appear. These are deterministic synthetic
checks, not independent field trials, and assumption verification in
a particular unlogged apparatus is not formalized.
