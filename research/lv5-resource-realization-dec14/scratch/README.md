# Masked scratch composition

**Exact conclusion:** On separated masked sensing bursts, the minimum number of old cache words equals total packets minus the smaller of the shared read budget and the sum of the per-burst Hall/scratch capacities. Optimizing independently read budgets without accounting for the shared start slots or for pads alive through the same return barrier does not justify substitution. Scratch and persistent context are explicitly counted, and the same block parity cache and autonomous controller realize all admissible scenarios, even when no scenario has all the worst cuts.

| Same four old packets, four reads permitted | Minimum cache | Scratch |
|---|---:|---:|
| Two disjoint returns, each with two reads | 0 | 2 words |
| One common return, four starts fit | 2 | 2 words |
| One common return, starts collide in two slots | 2 | 4 words |

The return geometry can also help: for two one-packet tasks with mutually exclusive read opportunities, separate deadlines force two cached packets, whereas a shared delayed query needs one parity packet plus whichever read exists. Changing the deadline is part of that example.

**Fixed-cache theorem:** Exact scratch at a fixed conditional cut is a graph-coloring problem on the pad vectors. For affine cache fibers the bound is attained as the pads stream by an additive projection. A linear and a nonlinear one-bit cache on four binary packets both have two size-eight fibers. The former compiles with 3 reads / 8 scratch states; the latter needs 4 reads / 16 scratch states. Equal independent endpoint capacities or entropy cannot substitute for joint causal compilation.

See [PROOF.md](PROOF.md) for the all-controller necessity using two conditional couplings, the hard adaptive-read fiber tree, Hall cuts, the constructive Vandermonde controller, exact hardware-word rounding and sharp scope failures. This is a finite scoped theorem about state labels and sensing starts, not runtime, energy, arbitrary approximate observations or computational cost within a tick.

## Reproduction

Standard-library Python; Lean 4.36.0 Linux x86-64 binaries first on PATH. No network calls or dependencies beyond those. From this directory:

```sh
sha256sum -c SHA256SUMS
python3 -B frontier.py | cmp frontier.json -
python3 -B packed.py | cmp packed.json -
python3 -B verify.py | cmp verify.log -
```

- **Exact CPU.** Both JSON outputs matched repeat runs byte for byte. `frontier.py` compares augmenting matchings against 5,036 Hall cuts in 682 graphs, tests 304 adaptive read-cost trees, and enumerates the two balanced cache graphs and their valid restriction plans. `packed.py` constructs an explicitly packed and clock-counted GF(2^128) controller for nine old packets across three nonproduct availability scenarios. It uses five persistent 134-bit words, two scratch 134-bit words including the 44 control modes, and four reads. It verifies 192 arrays, 576 bursts, 1,728 late answers, and 20 exact Vandermonde basis checks. These are synthetic exact checks, not training or measured results.
- **Lean.** The verifier rebuilt four modules under `--trust=0` with warnings as errors, audited 32 named theorems, ran ordinary kernel replay on each module, and checked the transitive closure via `leanchecker --fresh -v PacketGraph`. All 11 commands passed. Named theorem dependencies use only a subset of standard logical axioms `propext`, `Classical.choice`, `Quot.sound`. The verifier checks Lean/LeanChecker executable hashes and exact source hashes, not every shared system library.

| Lean module | Kernel-checked |
|---|---|
| Branch | Arbitrary locally bounded adaptive read trees, hard cumulative cost, per-layer product caps and root sum |
| Cut | Exact mask/read collision maps into finite labels, two-packet necessary scratch peak, concrete XOR realization |
| WordBudget | Counted phase packing, integer word rounding with spare-bit lower bound, capacity-respecting integer allocation |
| PacketGraph | General conflict exclusion, exact balanced nonlinear four-bit graph witnesses, affine cache and bit-packet comparisons |

**Written bridges:** The full physical interface to cache-fiber tree construction, finite-field Vandermonde theory, Hall alternating paths, controller glue, and general affine coloring/streaming projection. The optional runtime contexts excluded from the proof are listed explicitly. No priority, generic memory equivalence, or asynchronous physical deployment claim.

