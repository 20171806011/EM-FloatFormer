# Kernel and exact replay

Use Python 3.12 (standard library only), Lean 4.36.0, and an already built
Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The math scripts need
no data download. No native model files, instrument records, network calls,
paid resources or lockbox mutation are required.

~~~sh
sha256sum -c SHA256SUMS
sh replay_cpu.sh | cmp - EXACT.json
PATH=path_to_lean_bin:$PATH MATHLIB_DIR=path_to_pinned_mathlib sh replay_lean.sh | cmp - LEAN_CHECK.txt
~~~

The Lean command compiles the named file in warnings-as-errors mode into
a fresh directory and then invokes leanchecker to replay the module
declarations in the kernel. The archived log explicitly prints the axioms
of all 22 named results. It contains only propext, Classical.choice and
Quot.sound where needed, or no axioms.

| Formal part | Checked statement |
|---|---|
| Finite products over independent binary fields | Existence of a consistent completion, coverage sufficiency, nonzero product, single-unseen-field alternative of opposite sign; updating outside support is irrelevant; determinacy iff coverage; exactly how one new read extends coverage. |
| Versioned two-side contract | One known side is enough for its single target; no other side or relation is certified if its needed field is absent; another version is not a substitute; there is no common Boolean gate implementing exact single and relation availability. |
| Probability and entry point | Closed-form equally weighted opposite-world Brier and minimax optimum for rational scores; retained vs erased four-bit old input, and invariance for any reader of the erased input. |

The CPU replay also rejects uncommitted changes to either the sealed truth or a response log, tested without changing their JSON meaning. No formal claim that real instruments have independent sign alternatives,
that source labels are authenticated, that CPython or the replay implementation
is verified in Lean, or that a frozen host used the evidence. The stage
ordering and I/Q arithmetic are separate exact CPU checks. Written assembly
interprets the finite indicator type as a version-side catalogue; the exact
compatible-world oracle separately recomputes all possible direct-target signs
for each distinct visible transcript. Neither exercise creates independent
field truth or system-level confidence bounds.
