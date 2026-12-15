# Selected nulls for finite online evidence searches
PROOF.md gives the conditional-exchangeability criterion, three-state falsifier, a sharp partial-eligibility envelope, acceptance-mass correction, and bounded online extension. The exchangeability, weighted interpretation and online arguments are proofs in text. SelectedNull.lean checks only exact finite list/count, algebra and counterexample statements, not physical assumptions, probability-law formalizations, or inferential transfer.

Replay:
1. python3 -B verify.py | cmp - REPLAY.json
2. Put the pinned official Lean 4.36.0 Linux x86-64 binaries on PATH and run python3 -B kernel_verify.py. This compiles with kernel trust zero, checks all 13 theorem dependencies, and runs ordinary and fresh leanchecker.
3. sha256sum -c SHA256SUMS

No model, waveforms, measurements, private inputs or external dependencies were used. This is a reusable certificate and falsifier for a restricted problem, not a claim of new fundamental probability theory or universal LV5 resolution.
