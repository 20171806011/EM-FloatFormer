# Scope, provenance and replay

## Relation to existing work

* [Retention–recomputation manuscript, f6c12a4](https://github.com/20171806011/EM-FloatFormer/tree/f6c12a4eb6380e817a70ed5b64900b1d27c2016d/research/reversible-clock/paper-en) supplies the normalized switching-plus-holding accounting. Here neither a pebbling path nor recomputation changes. The realized report changes which *future clock* is useful. Holding is constant across paths in the three-slot tight-deadline construction; in the two-slot construction earlier release is essential.
* [Calibrated computation geometry, 793bd20](https://github.com/20171806011/EM-FloatFormer/tree/793bd20eb3702989bd7a93e3646a65399da549f9/research/reversible-clock/info-geometry) separates path resources and distinguishes hard feasibility from scalarized relaxations. We enforce time on each path and never replace it with an average-time price. Supporting prices below are for an **expected miss constraint** only, and are accompanied by feasible policies. Neither these slopes nor the assumed clock law identify physical kinetics.
* [Causal active evidence, b58ea39](https://github.com/20171806011/EM-FloatFormer/tree/b58ea39b663e0f4e091f55098d44ae30c7ecda95/research/causal-active-evidence-amplification) supplies the controlled-kernel and common-policy perspective. The present compiler depends on the unique unresolved receipt and a hit settling the target; it is not a general substitute for a controlled experiment or a sufficient-statistic theorem.
* [Evidence order and retained information, e5d6d8a](https://github.com/20171806011/EM-FloatFormer/tree/e5d6d8a6ad508229652fff37712fa2cccedec0b1/research/causal-costed-evidence-order) uses paid attempts, uncertain coupling and a possible retained answer. Here all read counts are fixed, sensors are identical, target and conditional law are fixed, and evidence quality depends on time. Changing the order of sensor names is not the resource. Neither the [lineage criterion](https://github.com/20171806011/EM-FloatFormer/commit/4045bd76a3af00517bd55d5086910fbae8e4e1d2) nor the [locked dataset audit](https://github.com/20171806011/EM-FloatFormer/commit/46df25b01665ed0277a5a5719f215b8020db5d79) has been relaxed.
* Online energy optimization under a hard deadline is not new. For example, Anselmi, Gaujal and Gottlieb, [*Time-Constrained Energy Minimization for Online Execution of a Stochastic DAG Task*](https://polaris.imag.fr/jonatha.anselmi/AOR.pdf), study stochastic workloads and revealed scheduling information. Here no branch changes the mandatory workload count; duration itself controls observation success, and the objective includes a selective-decision risk constraint. No claim of priority over the broader scheduling or sequential-experiment literature.

## Reproduction

Using Python 3.12 (tested 3.12.16), standard library only:

```sh
bash verify.sh --cpu
```

For the proofs use Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and the prepared [mathlib snapshot](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). No network fetch or toolchain installation is performed. If `M2_TOOLS` points to the absolute parent of `lean-4.36.0-linux` and `mathlib4` with built dependency packages, use:

```sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh
M2_TOOLS=/absolute/path/to/tools bash verify.sh --fresh
```

Alternatively supply absolute `PATH` and `LEAN_PATH` entries for the binaries and dependencies. The script checks the SHA-256 manifest, recomputes the entire deterministic `EXACT.json`, copies only proof sources into a fresh temporary directory, compiles each with `--trust=0 -DwarningAsError=true`, checks every named theorem's printed dependencies against `propext`, `Classical.choice`, `Quot.sound`, and replays each module with `leanchecker -v`. It compares the version, axiom and replay record to `LEAN.txt`. The additional `--fresh` run recursively rechecks the imports of `Replay`, which imports both proof branches. `--emit-lean` is the record-generation mode, not a replacement for verification. No compiled project objects are needed in this directory.

### What the 93 named Lean theorems cover

| Source | Count | Scope |
|---|---:|---|
| `Word.lean` | 9 | Tight-region monotonicity, equal-time lower bound and construction, reciprocal dispersion. |
| `Prefix.lean` | 17 | Binary receipt trees at a fixed truth, exact full-path slot/time compatibility, all-miss failure, legal replay and compiled plans, minimum mean cost for each full word, peak, exact saving recursion, two/three slots. |
| `Reorder.lean` | 5 | Unequal-pair permutation and strict improvement of any finite full-word lottery beating uniform when every positive duration has positive chance of a hit. |
| `Static.lean` | 11 | Three-slot parametrization, global preallocation support, rational witness. |
| `Center.lean` | 6 | Sign change, IVT, root-to-center map, feasible positive pair, rational energy enclosure. |
| `Tangent.lean` | 6 | Global causal supporting inequality, its equality case and uniqueness of the center. |
| `Pad.lean` | 5 | Pathwise upper deadline semantics, extension of the final slot at the unit clock, preservation of fixed plans. |
| `Frontier.lean` | 10 | Three-slot duals and attainment, finite-lottery lower bounds, strict separation and noisy arithmetic. |
| `Hold.lean` | 11 | Special holding power $784/225$, preallocation support, deterministic floor, supporting chord. |
| `LowCap.lean` | 4 | Small-cap support for the lower curved segment at this holding power. |
| `Two.lean` | 9 | Exact two-slot tree reduction, finite randomized lower bounds, both curve constructions and exact lottery-only witness. |

`Replay.lean` is import-only. The kernel checks these definitions and implications, not the external meaning of the observations. The fair-bit risk interpretation, general holding-power phase boundary in TWO section 1, compactness/two-point reduction for arbitrary initial seeds, slack-deadline compiler in general dimension, comments about early stopping and sign noise are written arguments. The tree proofs evaluate a binary hit/miss branch for each fixed truth; the common all-miss word and the interpretation of true or noisy signs come from the stated experiment. The formal specialized bounds do not assume numerical optimization. See the exact values in `EXACT.json` for the independent calculations.

## Independent exact CPU checks

`oracle.py` reads no proof output. It does not sample paths or invoke floating point. Probabilities, costs and supports are rational. Three different checks are included.

**1. Continuous three-slot lower and upper enclosure.** This does **not** reuse the degree-eight center equation or the tangent proof. Take the rational price $k=58.599198932095$ and proposed lower bound $B=11.5069466150119$. For $t\in(0,1)$ and $b\in(0,t^2/4]$ consider
$$
1+a(t,b)+k(m(t,b)-p_*)-B
$$
in [THREE.md](THREE.md). If $kt^3\le16$, the equality constraint $b=t^2/4$ minimizes the expression. Multiply its value by $t(1-t)$, obtaining the polynomial
$$
t+4(1-t)+t(1-t)[1-B+k(t(1-t+t^2/4)-p_*)].
$$
If $kt^3\ge16$, AM–GM gives $t^2/b+ktb\ge2t\sqrt{kt}$. Set $u=\sqrt{kt}$, $t=u^2/k$. Then $6\le u\le8$ since $u^6\ge16k^2$, $54<k<64$. The lower-bound polynomial is
$$
t+4(1-t)+t(1-t)[-3-B+2ut+k(t(1-t)-p_*)].
$$
For either polynomial $g$ of degree $d$ the verifier recursively subdivides its interval, stopping at $[l,h]$ only if every coefficient of $(1+w)^d g((l+hw)/(1+w))$ is positive and the degree is still $d$. This proves positivity on that closed interval, including the right endpoint by the leading coefficient. The two complete covers use 3 and 23 leaves. No approximate root test is used. For the upper bound an all-rational word is constructed by 70 dyadic bisections of the smaller pair root, rounding down to respect the cap. Both truths and all positive-probability branches are expanded explicitly. Its mean cost is below $11.5069466150120$. The same expansion checks the simpler word and noisy witness. The separate preallocation factorization is checked by rational polynomial coefficients.

**2. Two-slot tick oracle.** At $N=84$ and $H=784/225$ the code checks 3,486 ordered preallocations and 194,054 feedback triples, with integer-scaled energies. Independent final choices for the two hit signs have identical minima, so the common-$z$ enumeration is lossless for the lower frontier. The larger signed-tree count is a combinatorial count, not a claim of enumerating each tree. Convexification is applied to pairs of expectations, not to durations. The records include both deterministic and randomized optima at the stated cap, all 42 full-pair grid caps and all 35 lower-curve supporting slopes. A separate rational comparison checks 1,330 price slacks against the general transition formula, including 16 strictly negative ones. These finite checks do not by themselves prove continuum assertions.

**3. From-scratch dynamic programming on integer clocks.** The oracle enumerates every preallocated positive integer word of sum at most $N$. Independently a receipt-state recursion explores every next legal integer duration, including slack, using remaining slots, remaining time and posterior sign count. Terminal choices minimize among both guesses and abstention. At each action it combines outcome-specific continuation frontiers with their exact probabilities. Conditional mixtures are independent choices at observable histories; at a fixed action the weighted sum of their convex hulls is the hull of their weighted sums. Thus removing dominated points and retaining lower convex vertices at each stage is exact for expected risk and energy. For a peak budget it instead takes the maximum branch charge and retains all nondominated deterministic points: a lottery cannot improve minimum risk under a per-seed peak cap. The noiseless post-hit posterior requires only the sign. The separate noisy run relaxes memory to a full sign-count posterior on both sides.

For the noiseless cases the program checks each complete dynamic frontier against a separate all-miss word enumeration with an integer-balanced tail after success. The equal split rounds to neighboring ticks by the exchange inequality for a convex clock. Tests cover one through four mandatory reads, 9/18/36/54 ticks at three reads, a peak-energy control, an optional stop-on-hit control and a reciprocal-erasure control. The totals in `counts` span these and the noisy run and exclude the distinct 84-tick oracle: 38,099 preallocated words, 3,018 full words for compiler comparison, 3,011 memoized states, and 24,010 action/continuation combinations. The counts are not independent trials or hardware measurements. Recorded frontier abscissae are loss divided by $r=1/3$ (equal to failure probability only for noiseless optimal reports).
