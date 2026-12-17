# Exact retained state with late side observations

This note extends the [conditional erasure ledger](https://github.com/20171806011/EM-FloatFormer/blob/793bd20eb3702989bd7a93e3646a65399da549f9/research/reversible-clock/info-geometry/erasure-ledger/README.md). It is a separate result from [predicting route energy under late tasks](https://github.com/20171806011/EM-FloatFormer/tree/331c0e49981cc23f19098a8b60993c19960106a1/research/reversible-clock/retained-state): the objective here is *ideal logical conditional-entropy surcharge*. Physical heat, time to obtain an observation, and memory/power costs to implement the code are not modeled by this surcharge.

## One shared register, multiple late observers

Let B range over a finite positive support. Before query j is revealed, the encoder draws C from a declared channel K(C|B), independent of all pairs (A_j,Z_j) conditional on B. Later query j specifies a target A_j to reset, and the controller observes (C,Z_j), not B. The observation Z_j can be a deterministic function of B or a noisy observation consistent with the declared joint law. The ideal excess from limiting access to (C,Z_j), relative to access to both B and Z_j, is
```
S_j = H(A_j | C,Z_j) − H(A_j | B,Z_j)
    = I(A_j ; B | C,Z_j)
    = Σ_b,c,z Pr(b,c,z) KL(law(A_j | b,z) || law(A_j | c,z)).
```
Conditional independence gives the equality to conditional mutual information; expand the Shannon chain rule to obtain the weighted KL formula. We use nats. This budget does not allow access to a separate copy of the old state, a source-correlated seed, or the results of other late questions unless explicitly included.

Create the conflict graph on the positive B atoms. Join distinct b,b′ if some query j and common observation z both have positive mass at those atoms and their posteriors law(A_j|b,z) and law(A_j|b′,z) differ. Then the **minimum alphabet for zero surcharge simultaneously for all queries is exactly its chromatic number**, even allowing private random encoding. Indeed, zero KL in every occupied (j,c,z) cell means all its constituent posteriors agree. Thus two conflicting atoms cannot have any code symbol in common support. Choosing one supported code symbol per atom induces a proper coloring. Conversely, storing a deterministic color gives equal posteriors in every occupied cell and zero surcharge. This is a conditional-posterior instance of the characteristic-graph idea for coding with side information, not a new claim about graph coloring or optimal asymptotic rates. See [Orlitsky and Roche](https://doi.org/10.1109/18.915643) and [later characteristic-graph work](https://www.mdpi.com/1099-4300/26/4/338).

**Finite nonzero gap below the threshold.** Let p_min be the least positive Pr(B=b,Z_j=z) in the finite query bank, and δ the least positive total variation between the conflicting posteriors in the graph's generating triples. If fewer than χ colors are available, round each encoder row to a most-probable output symbol; its probability is ≥1/K. A conflict edge then shares a rounded symbol. At the corresponding (j,c,z), the two source weights u,v are both ≥p_min/K. For any output posterior Q in the cell, let a=TV(P,Q), b=TV(P′,Q); then a+b≥δ. Pinsker (in nats) and the weighted square inequality give
```
u KL(P||Q)+v KL(P′||Q)
    ≥ 2(u a²+v b²) ≥ 2uv δ²/(u+v) ≥ p_min δ²/K .
```
All other terms are nonnegative, so **some** query incurs at least that surcharge under any K-symbol encoder. This is not a tight estimate or a worst-case rank assertion. If future reads cost heat or delay, they require independent resource accounting.

## Sharp joint-query obstruction, even though each side read is useful

Let B be uniform on F_q², q any prime power. Use the q+1 pairwise nonparallel linear forms consisting of X and Y+aX for a in F_q. Each query reveals one form and needs to reset the value of a different fixed form (for instance the next one in an arbitrary cyclic list). The revealed form and target are linearly independent, so the target distinguishes every point in any fiber of the revealed value. Thus conflicts for one query consist exactly of all pairs in each revealed fiber.

- For any nonempty proper subset of queries, store the value of an omitted form, an alphabet of q symbols. It is independent of each included revealed form, so together the two determine B and hence the target. At least q symbols are necessary because each included query has q mutually conflicting states in each fiber.
- For all q+1 queries, every two distinct old states share a revealed value in exactly one direction: if their X values agree, use X; otherwise use a=(Y′−Y)/(X−X′). The conflict graph is complete on q² states, and exactly q² code symbols are required. The conclusion holds for private random codes by the support argument.

At q=2, the forms are X, Y and X xor Y: any two of the three possible queries share a single bit, but all three together require two bits. This example is about one shared pre-query record. Permitting a different encoder after disclosure, or omitting the cost of a needed physical read, would be a different contract. No ensemble gate, thermodynamic efficiency or hardware measurement is inferred.

## Reproduction and scope

Run `bash reproduce.sh` with Python 3, Lean 4.36.0, matching built mathlib on LEAN_PATH (fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and leanchecker. Seven named Lean assertions cover support-conflict coloring in both directions, the two parity claims, finite-field slope covering and separating two forms algebraically, and the weighted square used for the two-atom gap. They do not formalize Shannon identities, Pinsker's inequality, or the entire entropy-to-coloring correspondence. The exact CPU script checks affine fibers for small prime fields and all truncated private supports for the parity fixture. The arbitrary-prime-power result is a written proof, not a prime-only extrapolation.

Nonzero-surcharge minimax tasks with an oblivious or adaptive chooser are a different extension; this pack makes no claim that deterministic and random encoders agree there.
