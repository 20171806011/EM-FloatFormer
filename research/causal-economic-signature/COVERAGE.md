# Scope, comparisons and verification

## Comparisons

The intended synthesis is for a particular exact test family. It does not assert novelty of dynamic programming, state abstraction or compatible covers.

- [Conditional freshness](https://github.com/20171806011/EM-FloatFormer/blob/5b39dfc9f7dd18b6eacc229d279fc1a75d8067c2/research/causal-freshness-depth/README.md) compares normalized answers along common future words. Here such agreement is necessary by forced stop, but active prices can expose additional labelled probabilities. No finite-depth bound on the active problem is imported.
- [Active shareability](https://github.com/20171806011/EM-FloatFormer/blob/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification/README.md) uses a common policy on hidden members and proves the sufficiency of complete labelled interventional laws. We do not contradict that sufficiency. The aim here is a necessary **and** sufficient economic summary for common optimal stopping under an explicit range of prices, plus simultaneous verification.
- [Finite sequential composition](https://github.com/20171806011/EM-FloatFormer/blob/baa0a50c9f85a32f969edce2000cbd4f22b71e6b/research/causal-module-composition/README.md) carries joint tagged exits and pathwise hard costs for richer continuation tests. Here purchase bills enter an expected scalar cost. We take a fixed finite tree and put a smaller summary at its entrance for use by earlier nodes. Appending a new experiment at the far end can invalidate that summary. No arbitrary-substitution or approximate-composition theorem is claimed.
- [Traceable proof memory](https://github.com/20171806011/EM-FloatFormer/blob/0c5effd6b618043e8245bc9a2c0d2292e2356c6b/research/causal-traceable-proof-memory/README.md), [one revision](https://github.com/20171806011/EM-FloatFormer/blob/6d2d9b7ad0ba3548ba47330dc18bf9dcb03d3d8d/research/causal-revocable-witness-update/README.md) and [repeated witness selection](https://github.com/20171806011/EM-FloatFormer/blob/d393730b96e84d042c2569f2840c8c13d5073682/research/causal-live-witness-selector/README.md) motivate authentic response intersections. Our application has a final external challenge, not a write-radius or repeated-update claim. The additional effect is the pairing between **economic** types and the full witness obligation.
- Related perspectives include Li, Walsh and Littman on [state abstractions](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/camera-ready-9.pdf) and Grimm et al. on [value equivalence](https://proceedings.neurips.cc/paper_files/paper/2020/hash/3bb585ea00014b0e3ebe4c6dd165a358-Abstract.html). Preserving what planning needs rather than all state transitions is an established theme. The concrete objects evaluated here are the clipped thresholds, active child weights, finite price tests and their interaction with independently valid witnesses.

## Lean replay map

Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Namespace `Recovery`. Files form a single import chain ending at `Replay.lean`. A history group is a set, not a prior. Common finite action and observation types are used at all non-leaves. Scripts are functions on public traces, evaluated only on the finite tree. Quotes are real functions with negative inputs clipped to zero; thus every nonnegative schedule is included and no subsidy is possible.

| Files | Named theorems | Formal scope |
|---|---:|---|
| Peak, Market, Bounds | 26 | Choice with stop, strict Brier identity, positive normalized receipt rows, nonnegative optimal costs, maximal free saving and uniform price shift. |
| Policy, Actions | 8 | Actual public policies, admissibility and recursive loss, bound for every policy, optimal first move, forced reporting and construction from common choices. |
| Threshold, Perturb | 12 | Isolation, strict buy and stop thresholds, single-child perturbation and identification of active weights. |
| Profile, Pricing | 10 | Signature evaluator, clipped recovery including zero-activity cases, equal attained values and common action choice. |
| Sharing, Codebook | 9 | `sharing` iff on arbitrary groups, `attainable` for individuals, `codebook` and `covering`, fixed predecessor graft and certificate congruence. |
| Revocation, Bundle, Population | 16 | Exact challenge capacity `rule_iff`; combining economic and proof constraints; cardinality and constructive widths for dense and sparse supports. |
| Wake, Extension, Reference | 16 | Zero-cost resolution, `complete_after` recovery of all original tagged laws, explicit full-support terminal reference with unchanged input mean. |
| Packet, Hardware | 19 | Positive packet rows, all nine forecasts distinct, paired marginals, free value; `before_ref` / `after_ref` signature split for arbitrary real parameters in range. |
| QuoteTest, Regret, Marginals | 20 | Explicit price, deterministic excess lower bound, summed excess lower bound for any pure plan, legal skip/buy constructions and half mixture arithmetic. Bit-first physical calibration, field/target marginals and two-row obstruction. |
| Archive, SharpCounts, Statistics | 13 | Injective finite calibration codes, exact pre/post write criteria, explicit optimal encoders and arbitrary-encoder lower bounds for both populations, equality of separately normalized statistics. |
| AuditPrices, FiniteBasis | 5 | `finite_basis` iff: the finite price tests replace the entire quote family. |
| **Total** | **154** | Counts named theorems with axiom reports, not definitions or imported lemmas. |

`--trust=0 -DwarningAsError=true` rebuilds each local source in a temporary directory. Every module is replayed by `leanchecker -v`, and every theorem's axiom report is restricted to `propext`, `Classical.choice` and `Quot.sound`. [LEAN.txt](LEAN.txt) records the ordinary pass. `--fresh` additionally runs `leanchecker --fresh -v Replay` over transitive imports.

**Written reductions.** Interpreting the calibrated finite tree as conditional experiments with controlled tests, summing the class-specific cover minima, counting the price battery, averaging the deterministic inequalities over arbitrary independent tapes, the extension to heterogeneous finite menus, and interpreting the cover as a one-address late response are written arguments. The formal reference implementation uses one purchase label and nine receipts; the restoration theorem is generic under the stated extension hypotheses. The initial and terminal calibration identities are formalized algebraically, not via a probability-space library. The theorem is not about limited-price reachability, in-place updates, empirical confidence intervals or physically measured costs.

## Exact CPU record

[oracle.py](oracle.py) uses standard-library rational arithmetic and does not read Lean outputs.

1. Six small two-stage families, 18 histories per family, include negative, zero and strictly positive free values and inactive children. In each family every labelled forecast agrees so terminal estimates can be fixed at their unique optima. The code enumerates 19 pure contingent action plans per root. It compares the price tests computed from literal plan costs with signature equality on 1,026 unordered pairs including the diagonal. A separate grid of 8,640 history/quote checks compares the signature evaluator with full-plan minima and verifies common minimizing plans within each class. The grid includes stop/purchase ties. It is not a proof over real prices.
2. Five rational packet parameters are checked from the bit-first conditional law. At the two endpoints, all $1+2^9=513$ distinct buy/stop plans are evaluated with their optimal common reports. A half-sum lower certificate and an attaining two-plan mixture give the exact randomized regret. A small independent scalar inversion test covers 5,832 ordered mass pairs across distinct two-row forecasts.
3. For $(g,b)=(2,2),(2,3),(3,2),(4,2)$ the program constructs actual allowed deletions and tests every subset of possible missing addresses. It checks pairwise economic separation by literal midpoint purchase tests. Exact set-cover recursion over the resulting service sets finds minimum widths for each support before and after adding the reference. This does not use the cardinality formula as its optimizer.

The standard replay checks the file manifest and byte-compares [EXACT.json](EXACT.json) and [LEAN.txt](LEAN.txt) against the rebuilt records.
