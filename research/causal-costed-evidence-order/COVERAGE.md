# Scope and verification

## What this adds

* [Prospective lineage](https://github.com/20171806011/EM-FloatFormer/commit/4045bd76a3af00517bd55d5086910fbae8e4e1d2) asks how to authenticate the temporal arrow. Here correct pass/fail semantics are an input, not a conclusion. We use **paired** error-and-report tables under the same old/target identity. We do not change the earlier [locked public-data audit](https://github.com/20171806011/EM-FloatFormer/commit/46df25b01665ed0277a5a5719f215b8020db5d79) or infer that any dataset passes it.
* [Causal active evidence](https://github.com/20171806011/EM-FloatFormer/commit/b58ea39b663e0f4e091f55098d44ae30c7ecda95) gives general controlled-kernel and policy-sharing criteria, including distinctions about retained seeds. Here the ambiguity is which joint coupling of *two individually audited instruments* a single passive experiment realizes. The compressed simultaneous cap, all-price saddle, paid stopping and bit-retention frontier exploit that structure. The price is per attempt; the allowed private lottery is not a physical memory-cost claim.
* [Crossed truth](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66) bounds a fixed update; [agreement calibration](https://github.com/20171806011/EM-FloatFormer/commit/b293898d2e69ab0eba0be1384af1310a47ce6b3a) studies missing truth needed for a single recalibrated choice. Here both single-source conditional laws are already identified. [Q8 randomized overrides](https://github.com/20171806011/EM-FloatFormer/commit/f335e37869ae17058bd402734809c07cc842e9f4) evaluate frozen one-read policies; [Q9 physical switch](https://github.com/20171806011/EM-FloatFormer/commit/67ddc59975f6f5f7331d95475d677ec0471cb5f9) uses a common physical squared-loss target. Neither archived reports nor cross-trial agreement serve here as fresh observations.
* [Q19 resource certificate](https://github.com/20171806011/EM-FloatFormer/commit/59aed813784beb13b9216dd387342944006fa0da) changes task mixtures and shared encoding, and [fallible referee calibration](https://github.com/20171806011/EM-FloatFormer/commit/935fa94b042f15419bcd864735498779ee6ad591) changes the truth-reference assumptions. Our old source is just one bit. This does not solve a compression problem over larger old records. [Noisy polarity choices](https://github.com/20171806011/EM-FloatFormer/commit/aed2af6d6cce4bea4f52ee30a5d3176e7b5c36c7) instead allow independent repeated measurements with a fixed count.
* Binary Blackwell order and unrestricted-correlation aggregation themselves are established. In particular, the zero-price split of terminal decisions among specialized sources belongs to the setting of de Oliveira, Ishii and Lin, [*Robust Aggregation of Correlated Information*](https://doi.org/10.1093/restud/rdag117), also available as a [preprint](https://arxiv.org/abs/2106.00088). Our specific comparison is about **paying along a realized path**, optimizing over orders under a common adverse table, and retaining or deleting the earlier sign. No claim of literature priority.

## Replay

Run with standard-library Python 3.12 (tested 3.12.16) and a prepared Lean 4.36.0 installation at `611c117` with [mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Set `M2_TOOLS` to the absolute parent of `lean-4.36.0-linux` and `mathlib4`, or supply binaries and absolute dependency paths in `PATH` and `LEAN_PATH`. No network requests or dependency installation.

```sh
bash verify.sh --cpu       # hashes plus independent finite oracle
bash verify.sh             # plus Lean rebuild and each kernel replay
bash verify.sh --fresh     # additionally replay the full import closure
```

The default compares generated outputs byte-for-byte against [EXACT.json](EXACT.json) and [LEAN.txt](LEAN.txt). Sources are compiled in a temporary directory with `--trust=0 -DwarningAsError=true` and checked by `leanchecker -v`. Each theorem must have a matching `#print axioms` record with at most `propext`, `Classical.choice` and `Quot.sound`. The extra `leanchecker --fresh -v Replay` run is outside the byte-stable log. All modules including this import closure were run successfully.

## Lean map: 67 named declarations

| Source | Count | Checked boundary |
|---|---:|---|
| [Atom](Atom.lean) | 7 | Three-action gain, hinge identity, exact four-knot split of a cell and reverse Jensen bound |
| [Assembly](Assembly.lean) | 8 | Reduction and simultaneous reconstruction for arbitrary finite margins; `paid_equiv` proves existence of the same two order caps iff four-knot caps exist |
| [Gates](Gates.lean) | 6 | One-shot gain with/without abstention, direction of overlap, binary-only order and all-scale scalar price comparison |
| [Shape](Shape.lean) | 4 | Conditional tent comparison at every threshold and scale, with price |
| [Lottery](Lottery.lean) | 2 | Pointwise mismatch guarantee and sum over arbitrary audited three-by-three joint tables |
| [Example](Example.lean) | 7 | Concrete panel, explicit policy guarantees, feasible synchronized knot weights and compressed order scores |
| [Caps](Caps.lean) | 7 | Existence of physical least-favorable bounds for every nonnegative price, premium interval, strict single-price arithmetic |
| [Policy](Policy.lean) | 8 | Arbitrary stochastic terminal rows, stop/continue rules, known-law upper bound, concrete ordered policies |
| [Saddle](Saddle.lean) | 11 | Retained-bit game: for each order permission, a legal controller guaranteeing the value against **all** admissible tables and one table simultaneously bounding **all** legal controllers |
| [Blind](Blind.lean) | 7 | Zero-bit mixture of both old-sign orientations, absolute signed reports, explicit joint adverse law, no-read/one-read optimality against the entire two-read menu, and piecewise value difference |

In `Plan.run` the baseline is always keeping the known sign; `Plan.raw` instead uses the unobserved-sign problem's always-zero baseline, so the zero-bit game reports gain over $1/2$, not over $1/4$. The subtraction in `bitValue` converts both to risks first. `solved_A`, `solved_B`, `solved_mixed` and `solved_blind` are all-price saddle guarantees for the stated finite **tables**. They do not assume the answer follows from a grid or a numerical optimizer. Legal rules explicitly allow arbitrary private real probabilities and perfect recall of acquired reports. The equivalence to arbitrary pre-drawn random tapes follows in writing by conditioning on each realized action/receipt path: its physical likelihood factors out of the controller lottery.

The identification of the data interface, restricted minimality, interpretation of the sign symmetry, general finite minimax argument, second-source hinge compression, family-level slope and capacity formulas, finite loss-envelope argument and garbling constructions, and example with a known common later source are written, not all formalized end to end. The numeric panel's prices, upper and lower laws and retention subtraction do not depend on the general family proof.

## Independent CPU route

[oracle.py](oracle.py) never constructs the knot variables or uses the analytic policy to solve the game. It checks the proposed answers **after** solving.

1. Conditional on the old sign, keep two separate $3\times3$ transports, one each for “old right” and “old wrong”. Every extreme transport has acyclic support: a positive cycle allows opposite alternating perturbations. A forest extends to a spanning tree; enumerate all five-edge supports and solve by leaf elimination, allowing zero edges. This finds 12 and 15 distinct vertices, so 180 independent joint pairs. No integrality restriction is imposed on the ambiguity set; every linear response is extremized at these vertices.
2. With a fixed first receipt there are three stop reports or $3^3$ ways to answer after the second receipt. The full game covers $2(3+27)^3+1=54{,}001$ undominated-or-candidate pure plans including skip. Two worse terminal choices without reading are omitted because keeping is then optimal. Pricing the best plan against a nature lottery is separable across the three first-result rows. A rational double oracle adds best responses on both sides; its simplex step checks restricted primal and dual payoffs exactly. Acceptance also requires zero full-game best-response gap. This is **not** a claim of allocating the full payoff matrix.
3. Thirteen prices including all breakpoints and $1/60$ give 78 retained-bit games (A, B, each order, private order, and either skip or always buy both). The exact record includes the full solver's supported policies and adverse vertex weights at $1/60$. In the notation `A:kk-/kk-/f`, slash-separated rows refer to first-result erasure/agreement/challenge. A single character means stop, three characters mean buy the other source and respond in that same order. `k` means keep, `-` decline, `f` flip. The stable vertex hash is over the sorted Cartesian product of the integer transports, indexed from zero.
4. With no old bit, a separate game lets the decoder see both absolute signed receipts for free. It optimizes over all $3^9$ terminal tables by independent cellwise pricing against symmetric nature laws, a permitted subset sufficient for the upper bound. The A-only strategy attaining this bound uses fixed marginal evidence under every allowed pair of old-sign laws. The explicit physical adverse table is also checked cell by cell.
5. Further checks cover 224 direct single-source optimizations, 24,336 paid tent comparisons on 52 informative fixtures with nine price pairs, 749 explicit unpriced simulations, and a separate known-law common-future counterexample. These finite calculations complement rather than replace the continuous proofs.
