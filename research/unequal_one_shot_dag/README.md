# Unequal one-shot pilot noise: the exact pilot cost is a shortest path

**Result.** In the one-shot ordinary-register model with heterogeneous known local error radii, the optimal strict pilot budget for identifying all independent signs can be computed by a directed acyclic shortest path, including arbitrary gain weights, equal-radius ties, noiseless registered channels and an unbounded shared zero. The minimizing strategy may require a chain spanning three different noise radii: choosing one high contrast or two levels can be strictly worse. This concerns one preselected simultaneous shot, not an adaptive read, a circuit measurement, or a wall-plug energy estimate.

## Model and exact test for a proposed calibration

There are n≥2 independent signs sᵢ∈{−1,+1}; all sign vectors are possible. The one shot assigns amplitude aᵢ and registers the ordinary channel output

    yᵢ = sᵢ aᵢ + b + eᵢ,    |eᵢ| ≤ ηᵢ,    |b| ≤ B.

The ηᵢ≥0 are known and not required equal. B is nonnegative or ∞. Local errors can be chosen independently anywhere in their closed intervals. Measuring each channel costs one simultaneous output; with fewer than n ordinary outputs one shot cannot identify all signs. There is no complementary read, independent external reference, sum, modulation across rounds or data-dependent action. Gains κᵢ>0 mean an amplitude of magnitude aᵢ costs aᵢwᵢ, wᵢ=1/κᵢ. We take aᵢ≥0: in a fixed single shot, changing its sign merely renames the two states of that bit. Any unregistered channel, or any registered sign channel driven at amplitude zero, leaves its sign unresolved, even if its report can act as a reference. In contrast, a channel not used in the optimal *contrast chain below* is fully registered and positively driven.

By the [ordinary-register intersection criterion](https://github.com/20171806011/EM-FloatFormer/tree/3d3e7ec5ac8a48a70611f47da30023db0d3620be/research/dec10_joint_pilot_budget), two worlds can alias iff some u∈[−B,B] is within ηᵢ of their half-difference dᵢ∈{0,±aᵢ} on every channel. This can be realized physically in the model by opposite biases and opposite admissible local errors. Define e=minᵢηᵢ, Lᵢ=aᵢ−ηᵢ, Hᵢ=Lᵢ+2ηᵢ.

* **If B≤e:** exactness iff Lᵢ>B for every i. For necessity a single flip with Lᵢ≤B can alias at u=max(0,Lᵢ): changed and unchanged reports are compatible; for sufficiency every nonzero difference is larger than its local radius plus the shared bound. Thus the infimum is Σᵢwᵢ(ηᵢ+B).
* **If B>e:** exactness first requires Lᵢ>e for every i, by the same singleton argument at u=max(0,Lᵢ)≤e. Under that necessary hypothesis, any collision can be assumed to have u≥0 by jointly reversing the worlds; at least one flip is present and no negative dᵢ can occur because Lᵢ>0. If u≤e, no flip is possible. For u>e, a minimum-noise channel **must** flip; every other channel may stay unchanged when u≤ηᵢ or flip when Lᵢ≤u≤Hᵢ. These are independent choices of the two sign worlds, not an assumption that all channels actually flipped. A shift above any Hᵢ is impossible: since Hᵢ>ηᵢ, that channel can neither flip nor stay. Consequently the full all-world criterion is exactly

      (e, C] is covered by ⋃ᵢ (ηᵢ, Lᵢ),    C=min(B, minᵢ Hᵢ).

  Indeed a shift in (e,C] fails to be a collision if and only if some channel permits neither option; this is precisely its open interval (ηᵢ,Lᵢ). Open interval endpoints cannot themselves be used to veto a collision. If two such intervals only touch at an interior point of (e,C], that point needs separate coverage. This worked without requiring positive ηᵢ, distinct ηᵢ, or finite B.

## Exact minimum over marked chains

For B>e, let a chain γ=(i₀,…,iₘ=t) start with η_{i₀}=e and have strictly increasing η along its entries. Set

    δ_i(γ) = η_next − e if i is an internal vertex of γ; 0 otherwise.
    D(γ,t) = min(B−e, min_{j≠t}(2η_j + δ_j(γ))).

For B=∞ omit the B−e option. Then the energy infimum is

    Σᵢ wᵢ(ηᵢ+e) + min_{γ with terminal t} [ Σ_internal wᵢ δᵢ(γ) + w_t D(γ,t) ].

This formula is strict: a budget E **strictly greater** permits identification, at or below the infimum it does not. The low-B expression above is likewise strict. These are not the values of a menu rounded to discrete amplitudes.

**Necessity.** For any exact assignment, start a covering chain with the interval of largest right endpoint among those starting at e. An interval starting at e with positive width must exist: the family is finite, so no starts strictly above e could cover points arbitrarily close to e. If the current longest covered right boundary R is ≤C, the point R needs an interval with start strictly below R and end strictly above R. Choose among all starts strictly below R the largest right endpoint; it extends the frontier. After the first extension, any strictly improving next interval must start at or above the preceding frontier (else the prior maximal-end selection would already have considered it). Consequently its start is strictly larger than the previous selected start; ties never need more than one vertex at the same radius. This process terminates with terminal L_t>C because endpoints strictly increase in a finite family. At each internal link we have L_i>η_next. At the terminal, the cap witness is either the finite B or another channel j≠t: η_t≥0 gives H_t≥L_t>C, so even when η_t=0 the terminal **cannot** supply its own cap. Internal excesses L_i−e strictly exceed δ_i; all other bases L_i−e are positive. Hence the cap C−e is at least D(γ,t), and the terminal L_t−e is strictly larger. Multiplying by positive gain reciprocals gives a strict lower bound for every exact shot.

**Sufficiency.** Choose a chain and one cap witness attaining its D: a finite B or some j≠t. Give every noninternal, nonterminal channel L_i=e+ε, so these channels remain positively driven even though outside the chain. Give each internal L_i=η_next+ε. If B is the selected cap let R=B; otherwise let R=H_j of that chosen channel with its stated nonterminal amplitude. Give the terminal L_t=max(e,R)+ε. The union of the internal intervals covers (e,η_t+ε) if there is an internal vertex: consecutive intervals overlap strictly, and the common margin means the constructed internal right endpoints increase. If an admissible u lies within that prefix, it is already ruled out; if its u≥η_t+ε, then u>η_t and u≤C≤R<L_t, so the terminal rules it out. For a single-vertex chain η_t=e and the terminal alone covers (e,C]. If R≤η_t the proof uses the prefix and does **not** claim an empty terminal interval covers anything. The real cap is allowed to shrink below R, and no optimizer needs to enforce that the chosen witness is the unique minimum. The energy tends to the chain formula as ε→0 while preserving all strict inequalities.

## Polynomial shortest path implementation

Fix terminal t, and choose a single marked witness j≠t, or the instrument bound B if finite. Make one vertex per channel and a source with zero-cost edges to all vertices of radius e. Between distinct radii use edges i→v exactly when ηᵢ<ηᵥ. Edge cost is

    (w_i + [i=j] w_t) (η_v−e).

For the instrument witness the indicator term is always zero. Add the terminal charge (B−e)w_t for the instrument witness or 2η_j w_t for a channel witness. This transfers the marked channel's excess into the unique outgoing edge if it is an internal vertex; it automatically charges zero such excess if the witness is outside the chain. It is allowed to have multiple vertices of the same radius, but there are **no equal-radius edges**. The minimum over terminals and witnesses plus the fixed base is the formula above. A topological relaxation is O(n²) per (t,witness), thus O(n⁴) arithmetic operations here; no enumeration of sign patterns or chains is needed to compute the continuous optimum. If all radii equal η the chain has one vertex and gives the earlier one-shot surcharge on the best gain, exactly. Two noiseless channels with unbounded B have infimum zero, approached by distinct positive amplitudes; equal zero limiting amplitudes do not identify the signs.

**A multilevel example.** With η=(2,3,4), κ=(1,2,4), B=15, the common base is 8. The four possible strictly increasing chains from channel 1 give total infima:

| Chain (1-based) | Total infimum |
|---|---:|
| 1 | 14 |
| 1→2 | 11.5 |
| 1→3 | 11.5 |
| 1→2→3 | 11.25 |

The optimum uses channel 1 as cap for terminal channel 3: amplitudes (5+ε,7+ε,11+2ε). On the limiting vector (5,7,11), u=3 gives a collision by flipping only channel 1 (channel 2 can remain unchanged at its endpoint). Thus the exact optimum is the strict lower bound 45/4, not a working amplitude vector at that cost.

## Scope and independent checks

The pinned [earlier finite-width fixed-round result](https://github.com/20171806011/EM-FloatFormer/tree/733b26f99754194c2e84dc924345380c24dbce7a/research/fixed_shot_registered_budget) required common η and varied k and M. The heterogeneous section of the earlier joint-register baseline supplied a **feasibility test** for an already proposed amplitude vector, not this continuous minimization or the shortest path. We make no multi-shot or adaptive theorem here. Zero local radii, ties, general gains and finite/infinite B are properties of this precise calibration model. If error radii depend on chosen power, error boxes are correlated, output gains are not calibrated, or a hardware setup charges other costs, the formula need not hold.

```sh
export MATHLIB_DIR=/absolute/path/to/built/mathlib4
bash reproduce.sh | cmp - LEAN_CHECK.txt
```

Lean 4.36.0; mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Ten declarations verify pointwise existence of a nonempty same-sign flip set when no interval excludes u, impossibility above a right cap, the opposite-sign obstruction, open overlap and equal-start replacement, the terminal versus its own cap, strict prefix/terminal coverage, weighted transfer of the marked excess, and exact rational example arithmetic. Greedy extraction for arbitrary finite interval families, physical interpretation, existence of a strict optimum-approaching shot and continuous overall optimality are written bridges rather than one exported Lean theorem. No custom axioms or native solver. The independent Python checker compares direct all-sign-pair interval intersections with greedy coverage on every capped lattice panel in twelve fixtures, independently exhausts chains to check the DAG, tests rational positive-margin upper constructions, and checks three-channel ties and zero-noise cases. None of these CPU checks substitutes for the continuous proof or any hardware measurement.
