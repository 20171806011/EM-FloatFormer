# Verification coverage

## Reproduction

* Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).
* mathlib4 commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with its built dependencies on LEAN_PATH.
* Python 3 standard library, assertions enabled. No data, model, network, GPU or sensor required.

From this directory, with the above Lean binaries on PATH and a populated absolute LEAN_PATH (or under the corresponding mathlib Lake environment), run:

    sha256sum -c SHA256SUMS
    bash replay.sh

The script runs these checks in a temporary output directory and compares all three logs:

    python3 verify.py
    lean --trust=0 -DwarningAsError=true -o "$tmp/ClockGeometry.olean" ClockGeometry.lean
    (cd "$tmp"; LEAN_PATH=".:$LEAN_PATH" leanchecker ClockGeometry)

The checker is silent on success; its log records the shell's zero-status confirmation. The 30 axiom reports are the actual Lean output. Their only dependencies are subsets of propext, Classical.choice and Quot.sound. No proof holes or custom axioms are used.

## What Lean checked

The module uses a linearly ordered field, so its inequalities specialize to real lifts without requiring a formal Haar measure.

* **Dynamics and lifts:** orbit_formula, orbit_add, alias_term, add_bound, grow_step, grow, no_wrap, unwrap_later, normalize. These establish the exact lifted iterates, the integer-period cancellation, sup-norm propagation, and the forced real lift after grouping.
* **Codec:** recover_left, recover_right, adjacent_index, modular_lift, noisy_transfer. In particular noisy_transfer handles arbitrary lifted perturbations. response_box, early_budget and late_budget check the pointwise algebraic bounds given the stipulated scale and residue inequalities.
* **Separation and counting:** two_dates, sliced, three_dates, twice_choose, second_difference, quadratic_width, short_residue, grid_count. The sliced lemma takes one same-tag early bound, a later circular bound, and smallness hypotheses; it deduces the thin-coordinate and conditional x bounds. The finite injection grid_count turns per-message tag counts and spans into a cardinal lower bound; it does not assume equal-sized cells. The polynomial second difference checks a separate three-coordinate width identity.
* **Four-state model:** toy_zero_bits constructs a one-read no-memory prediction for every nonnegative integer date. incompatible, toy_unique, toy_no_read and toy_fixed_read establish the test separation and alphabet lower bounds. toy_fixed_read allows even an arbitrary fixed single-bit side symbol. The trivial matching upper bounds (send both bits, or send y and read z) are written.

## What remains written

The bridge from the measurement protocol to the choice of grids, tags and lifts, constants in the date and cardinal asymptotics, the full arbitrary-dimension inner/outer box comparison, interpolation, cyclic bin coloring, oracle simulations, translation averaging, union/Markov and RMS inequalities, and the final asymptotic optima are mathematical proofs in the note, **not** end-to-end Lean theorems. In particular the count of 30 is not a count of fully formalized resource frontiers.

## What the finite replay checks

The loop uses integer modular dynamics, independent of the binomial expansion. It stresses all quarter-bin offsets in small tests, both ends of the circular seam, larger tolerances at multiple powers of two, and outlying sensor errors. Two deliberately incorrect changes (switch a date early, or double the modulus factor P) give antipodal failures, not just a small numerical drift. It checks the three-date accounting, small lifted differences and the exact optimal number of messages on the four-state problem by exhaustive cell feasibility and set partitioning. The toy arc intersection checks are exact because all endpoints lie on the 128-point grid. The finite replay is not the proof of the continuous or randomized conclusions.
