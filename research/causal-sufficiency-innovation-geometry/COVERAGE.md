# Replaying the evidence

Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Python 3.10+ standard library, assertions enabled. No network, GPU, trained model or data files.

With these Lean binaries on PATH and absolute paths to built mathlib and dependencies on LEAN_PATH, run from this directory:

    sha256sum -c SHA256SUMS
    bash replay.sh

The script writes all outputs under a temporary directory and compares them against the checked-in logs. Its substantive checks are:

    python3 verify.py
    lean --trust=0 -DwarningAsError=true -o "$tmp/Innovation.olean" Innovation.lean
    (cd "$tmp"; LEAN_PATH=".:$LEAN_PATH" leanchecker Innovation)

The checker is silent on success; the recorded line is the shell's successful exit confirmation. LEAN.txt contains the actual output of 34 axiom checks. Only subsets of propext, Classical.choice and Quot.sound occur. No custom axioms, proof holes or native decision procedure are used.

## Coverage of the proof

* **Exact single transition.** The Lean theorem exact_family is the scalar one-step iff for a nonempty family of arbitrary fibers supplied with their sharp closed hulls and an attained largest diameter. It quantifies over one common output table and one update rule of the old label and raw report. It includes gain zero, saturation and possibly unattained endpoints. Key supporting results are shift_witness, causal_cover, segment_sum, placement_sum, fanout_bound, causal_lower, choose_cell and causal_upper. The ambient type is a linearly ordered field. The elementary existence of real infima and suprema for the actual bounded nonempty fibers is supplied in the written interpretation.
* **Trajectory.** trajectory_lower proves the comparison induction given the stage inequalities. stationary_test, one_step_growth and integrator check the threshold, drift and special time-dependent arithmetic. The full assembly of arbitrary stage-indexed policies from reachable supports, the infinite-horizon argument, observation bypass, and the abstract controlled extension are written.
* **Writes.** every_child, pressure_slack, distinct_colors and coloring_from_markers check the local regular-graph pressure and coloring arguments. endpoint_classes, two_bit_growth, two_bit_stable and endpoint_lower check the four-word combinatorial obstruction and its width consequence. syndrome_step proves the single-toggle implementation for an exponent-two abelian group. Propagation through the graph diameter, the infinite-time passage, the hypercube specialization and the asymptotic bit-cost inequalities are written.
* **Joint labels.** joint_drift proves the two-coordinate normalized drift inequality. six_bound checks the exact rationals in the six-label example. The general d-dimensional product-volume argument, extraction of a sequence of allocations, AM–GM for arbitrary d and policy assembly are written, not certified end to end. There is no general assertion that independent integer allocations are optimal.

## Independent finite checks

The replay optimizes 81 one-step rational lattice fixtures, including noninterval old encoders. For each old-label/report row a single next action must cover all compatible hidden outputs. Candidate terminal intervals are checked by finite set cover; closed interval endpoints can be placed on the integer lattice for a lattice diameter test. The three-stage integrator separately enumerates all reachable support pairs under successive deterministic updates. The remaining checks exercise report placements and endpoint limits, canonical interval assignments, joint drift, the two-bit endpoint proof, small full-neighborhood colorings, actual syndrome writes, and the quantitative slack identities. Counts in EXACT.txt are test cases or support counts, not hardware measurements or substitutes for the continuous proofs.
