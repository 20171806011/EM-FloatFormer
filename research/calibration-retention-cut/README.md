# Switching a readout off is not forgetting its calibration record

In a synthetic binary calibration ledger, one enable-bit edit makes a deployed display abstain on every question. Re-enable it and every answer returns, without another observation. Even making **each named answer individually unpredictable** need not remove most of the joint information. And the cheapest real deletion that loses one bit need not be part of any cheapest deletion that loses four.

## Observation and edit contract

Let independent, uniform bits X_v mark the fixed old polarities of a finite set of registers. A comparison record for edge ij stores the noiseless XOR X_i ⊕ X_j. Edges are physical *slots in this model*, possibly multiple copies. One reference 0 and k designated terminals 1,…,k define the named questions Y_i = X_0 ⊕ X_i. Other vertices may be nuisance registers. The original graph connects every terminal to the reference. The k answers are initially independent, fair and recoverable together. Absolute vertex polarities are neither needed nor identifiable.

Three operations must not be conflated:

1. Disable one public presentation gate: the deployed renderer abstains regardless of the record. A re-enabled valid decoder still has the old information. This costs one changed gate value, not one lost bit of calibration information. Known XOR flips of retained coordinates are invertible as well; the locked old renderer can fail even as a decoder apprised of the flips loses nothing.
2. Remove selected comparison slots from **all** allowed readers, recording an explicit erasure symbol or discarding the slot. The erased indices are chosen without inspecting the old values and are public. Count removed slots with unit costs. A data-dependent public erasure pattern, an unknown random mask, an editable decoder or a separate backup is a different contract.
3. Supply one permitted additional receipt of an *old* pair parity, from retained independent access to that same state, not from its deleted local contents. Each returns one binary value. A new independent state with no correlation to the old one does not supply such a receipt. If a new physical measurement observes persistent old polarities, that persistence must be justified.

No trained weights, learning dynamics, security system, thermodynamic erasure measurement or hardware energy is modeled. These are counts of different resources, not a universal ratio for learning versus forgetting.

## Posterior theorem: one fair bit per unanchored terminal component

Write O for the complete surviving record, including the fixed slot pattern. If c surviving connected components meet the reference or at least one terminal, let h = c−1; ignore other components in this count. For **every feasible value** of O, exactly 2^h complete named-answer vectors Y remain possible and equiprobable. Hence
- H(Y | O) = h bits; I(Y; O) = k−h; the optimum probability of recovering the whole vector without further receipts is 2^(−h).
- A named Y_i is determined iff i remains connected to 0. Otherwise it is exactly fair conditional on O. But Y_i ⊕ Y_j is determined whenever i and j remain in the same component. More generally an XOR of named bits is determined exactly if its selection contains an even number of terminals from each **nonreference** component; there is no restriction on the component of 0. These form k−h linearly independent dimensions.
- All information about the entire target disappears iff the k+1 designated vertices are in pairwise distinct components. Requiring only that no individual Y_i is predictable asks that none lie with 0, a weaker condition.

**Proof.** Two old assignments give the same O precisely when their coordinatewise XOR is constant on every connected component: this follows first on each edge and then along paths. Conversely flip any union of components; every surviving comparison is unchanged. Relative to one compatible assignment, flipping all vertices globally does not change Y, so set the reference component's relative flip to zero. Every other terminal component then independently controls one mask bit in the projected Y. Each has a terminal witnessing its effect, giving exactly 2^h different Y. Components containing no terminal can vary freely. The mask map has equally large fibers under the uniform source; the k target bits were fair independent before observing O. The linear functionals either cancel all h free flips or toggle under at least one of them. Fixed graph weights can change removal cost, not this posterior. Uniformity is needed for the numerical entropy/accuracy claims; the feasible-set result requires the whole old cube to be possible.

**What sample is needed to restore it?** Any exact adaptive decoder using at most q binary receipts for a fixed transcript O has at most 2^q leaves, so q ≥ h. If any direct old terminal-to-reference comparison is available, choose one from each nonreference terminal component: h is tight. Learning the full initial vector from no observations under that menu needs k receipts; undoing a presentation gate needs none. If only specific old pair comparisons are available, contract the surviving connected components, keep the permitted new edges, and mark the c components that meet designated vertices. The exact required number is the smallest edge count of a connected subgraph spanning all marked vertices (zero for one, impossible if disconnected); unmarked vertices can be intermediates. A fixed tree attaining this count suffices. On any alleged successful adaptive leaf, the surviving edges plus the comparisons actually read must connect the marked vertices. Otherwise a component flip preserves O, every successive returned value and hence the query path, but changes Y. No worst-case adaptive saving is possible for this particular noiseless menu. For a path of length d from 0 to a single terminal through d−1 nuisance vertices, with all edges absent and only old path-edge reads allowed, one bit is missing but d reads are necessary. Missing bits and measurement actions are not interchangeable units.

## Sharp slot-deletion frontier, with nonnested optima

There are k ≥ 2 terminal vertices in a unit-cost clique and w ≥ 1 copies of the reference-to-terminal-1 comparison outside it. These repeated records are *not independent physical evidence*, just distinct removable stored slots. With the clique intact and at least one bridge copy present, all answers can be read; even if clique records are removed, any surviving bridge copy still gives Y_1. Erasing all w and nothing else leaves **all k named answers individually fair** while retaining **k−1 exact independent parity bits**. Thus w is the exact cost to make every named answer fair. To remove all information about the joint Y under this architecture requires all w + k(k−1)/2 slots. In particular a known gate flip, a missing absolute orientation, and removal of all joint information have three different operational signatures.

Let F(h) denote the least edits that lose at least h independent bits of the originally recoverable Y, i.e. H(Y|O) ≥ h. Write C(k,j) = j(2k−j−1)/2 for 0 ≤ j ≤ k−1. Then

    F(0) = 0;
    F(h) = min{ C(k,h), w + C(k,h−1) },  1 ≤ h ≤ k−1;
    F(k) = w + C(k,k−1).

The first option keeps **all** bridge copies; the second erases **all**. Partial bridge removal brings no information benefit. To split the clique into j+1 nonempty components, all cross-component edges must go and internal edges need not go. For given sizes, write their excess above 1 as a_1,…,a_(j+1), summing to k−j−1. The number of internal pairs is largest when all excess is in one component: merging two positive excesses increases twice this count by 2a_i a_l. So the cheapest partition costs C(k,j), realized by j singletons and one remaining part. C(k,j) increases strictly up to j=k−1; losing more than required cannot improve the minimum in either bridge regime. Keeping the bridge requires j=h; deleting it requires j=h−1. This proves both optimality and attainment.

The keep-minus-delete cost at intermediate h is k−h−w. For h < k−w the strict optimum removes the bridges; for h > k−w the strict optimum keeps them; at equality both are possible. **Increasing the desired loss of information can make previously optimal edits wrong to retain.** For k=6,w=3:

| Missing joint bits h | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum erased slots | 0 | 3 | 8 | 12 | 14 | 15 | 18 |

The sole h=1 minimizing mask erases all three bridge copies. All fifteen h=4 minimizing masks keep all three bridge copies, retain one clique edge, and erase the other fourteen. Continuing irreversibly from the h=1 minimizer therefore costs at least fifteen slots for h=4. The reversal concerns optimal *sets*, not monotonicity of F. It does not mean any particular extra deletion restores information. In this example complete suppression of named answers and removal of all mutual information cost 3 and 18 slot deletions, respectively; re-enabling a gate only helps if the records it exposes still exist.

## Relation and reproduction

Recovering relative labels up to a connected-component gauge is standard in synchronization (see [Singer](https://arxiv.org/abs/0905.3174)); separating designated terminals is the classical [multiterminal cut problem of Dahlhaus et al.](https://doi.org/10.1137/S0097539792225297). The repository's [late calibration cut](https://github.com/20171806011/EM-FloatFormer/commit/709a3ce2ca0a0214c09673104dba42ac0bb3f6f3) already characterizes identifiability of one late comparison under sparse faults; its noiseless single-query connectivity condition is not a new claim here. [Matched BPSK edits](https://github.com/20171806011/EM-FloatFormer/commit/7c92798802353ed6b1e58f3379c33d8a34d17d21) treat gauge consistency of a changed trace, not posterior retention after suppressing a display. Our contribution is the joint/individual/gate and receipt-menu comparison together with the exact nonnested storage-edit frontier for the reference-plus-clique architecture. No priority claim about graph theory, nor any inference here about a general neural network.

Use Python 3, Lean 4.36.0 (611c117), and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH:

    python3 -B replay.py | cmp - EXACT.json
    lean --trust=0 -DwarningAsError=true -o Retention.olean Retention.lean > actual-axioms.txt
    cmp actual-axioms.txt LEAN.txt
    LEAN_PATH=".:$LEAN_PATH" leanchecker Retention
    sha256sum -c SHA256SUMS

**Formal scope.** Twenty declarations compiled and batch kernel-checked. These include same edge values iff assignment differences are constant on the equivalence closure of edges, invariance and reversibility identities, exact number of projected vectors for a given terminal-component labeling hitting every free mask label, binary receipt capacity, partition concentration, cut arithmetic and strict switching inequalities. The identification of the abstract terminal labeling with all attainable graph posteriors and their equal probabilities, the Steiner/adaptive decision assembly, and the end-to-end optimized frontier are written proofs; they are not one fully mechanized theorem. LEAN.txt gives the exact axiom output.

**Independent finite check.** Python enumerates source assignments for all 1,024 simple five-vertex graphs and all 15 nonempty subsets of rooted targets: 205,935 posterior groups checked, including nuisance vertices. It enumerates all 262,144 removal masks in the 6+1 graph with three bridge copies, detects all optimizer masks by information loss and checks nonnesting. A full decision-tree recursion using old-world bit responses agrees with minimum menu-connection counts on 5,103 four-vertex problems, including 537 impossible cases. The oracle checks 682 integer partitions across clique sizes 2–15 separately. All counts are exact; no real signal was used.
