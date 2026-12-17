# A trusted timestamp may reveal nothing, or expose a quadratic memory requirement

Consider a sealed record that specifies bounds between event times. Before a trusted clock receipt arrives, every record in our family gives **exactly the same** answers to all single-event deadline questions, and even to all pairwise order questions. Is it enough to store those present answers? No. With n named events and three clock ticks, one late timestamp followed by one deadline question can require exactly **n(n−1) bits**. Restricting the receipt to the middle tick instead requires **zero**. What matters is not just that a read is exact, but which value it can establish and which event it can name.

## Contract

Let n≥2, h≥1 be integers. The time of event i is an unknown integer x_i in [0,2h]. The encoder reads a directed *constraint record* U, not the hidden time vector: U_ii=0, and every U_ij (i≠j) is chosen independently in {h,…,2h}. Compatible worlds satisfy x_j−x_i≤U_ij for every i,j. Flattening these into n independent marginal intervals is not permissible; it forgets the dependencies. We place no distribution on U or x.

The encoder freezes one fixed-length message. A genuine clock then identifies a and reports x_a=s. The nonempty sets A of permitted identities and S of permitted values are known to the encoder; the actual pair (a,s) is revealed only afterward. Every (a,s) is feasible in every record (use the constant s world), so a receipt cannot distinguish records merely by being infeasible. Then ask one query: is x_b≤d, for any named b and d∈{0,…,2h}? Return **certain yes**, **certain no**, or **ambiguous** across all worlds consistent with U and that receipt. This is a logical entailment task, not guessing the true answer. Querying b=a is free. No raw reread, probabilistic confidence, uncertain receipt, dynamic timing, physical measurement, or claim about how this record was obtained.

## Exact result and proof

All constant vectors in the time window are feasible: without the receipt every coordinate has the full range. All strict orderings of each distinct pair are possible too: swapping 0 and 1 at a named pair, and using 0 elsewhere, satisfies every positive off-diagonal cap. A question with both possibilities is answered “ambiguous,” not “false.”

**Posterior endpoints.** For receipt (a,s) the smallest and largest feasible values of x_b are exactly
```
L(a,s,b) = max(0, s−U_ba),      R(a,s,b) = min(2h, s+U_ab).
```
Every world satisfies these inequalities from the two direct constraints. They are simultaneously tight coordinatewise: the whole vector j ↦ min(2h,s+U_aj) is feasible and takes value s at a, as does j ↦ max(0,s−U_ja). Indeed U_aj≤U_ai+U_ij: repeated endpoints follow from the diagonal and nonnegativity, otherwise the right-hand side is at least 2h. Translation then clipping preserves the indicated difference bounds (for the lower vector use U_ia≤U_ij+U_ja). Thus d≥R forces yes; d<L forces no; L≤d<R has opposite truth values witnessed by the two vectors at the *same* receipt. Full threshold verdicts determine both endpoints (least d giving yes is R; least d not giving no is L).

**Minimal representation.** For each ordered i≠j define
```
T_ij = max(h,  [2h−min S if i∈A, otherwise h],
               [max S    if j∈A, otherwise h]).
```
Then the exact number of different fixed-cache messages necessary and sufficient is
```
N = ∏_{i≠j}(T_ij−h+1),         b_exact = ceil(log₂ N).
```
To see this, the upper endpoints for anchor i reveal precisely U_ij clipped at 2h−min S, when that anchor is legal: R−s=min(U_ij,2h−s); the smallest s determines all others. The lower endpoints for anchor j reveal precisely U_ij clipped at max S, since s−L=min(s,U_ij). If a cutoff is below h the clipped value is a known constant. Combining available cutoffs is exactly storing min(U_ij,T_ij). The column and row roles refer to *the same* directed cap, so do not double-count. For any two distinct clipped tables, differing entry (i,j) yields different observable endpoints for at least one legal anchor/value above, hence a separating threshold at the same receipt in both histories. Any exact deterministic code must distinguish them. Conversely the clipped table reconstructs every verdict without further access. Every table of clipped levels is realizable by choosing each independent cap equal to its level. Enumerating the possible tables in mixed radix attains the stated fixed length (not an average-length bound).

* At s=h only, every other event retains endpoints [0,2h], regardless of A; no cached bit is needed. This is specific to these cap ranges. At S={0}, the floor 0 is public for every b, but every legal anchor exposes its *outgoing* caps. Exactly (h+1)^{|A|(n−1)} messages. If one possible anchor identity was known at encoding, exponent n−1; if any one may be named later, exponent n(n−1). At h=1 this is an exact **n(n−1)-bit** separation using only the deadline d=1; the answer is “certain yes” versus “ambiguous,” never “certain no.” On a cap-1 edge, the all-zero world and the row's maximal world still both obey the deadline; on a cap-2 edge those two compatible worlds disagree about it.
* At S={0,2h}, every cap incident to a possible anchor is observable in one of its two directional roles: the exponent of h+1 is n(n−1)−(n−|A|)(n−|A|−1). Observing **one** of these receipts suffices for each individual query; the code must cover *all possible* receipts. This does not mean any single observation recovers the whole table.
* At S={0}, if only a fixed palette D of integer deadlines may be asked, each exposed cap has B=1+|D∩{h,…,2h−1}| distinguishable classes: each such d inserts precisely the cut between d and d+1; other d give constants. The exact message alphabet is B^{|A|(n−1)}, including B=1. No independence of *real* physical constraints or universal quadratic sufficiency bound outside this family follows.

## What this adds and what it does not

The classical [temporal constraint network of Dechter, Meiri and Pearl (1991)](https://doi.org/10.1016/0004-3702(91)90006-6) already handles feasible times via difference bounds. We do not claim discovery of shortest-path closure or world-first novelty. This instance was designed with already tight independent directed caps; our question concerns the exact **pre-receipt coding cost** and which directions/levels genuinely survive a delayed choice of clock anchor. Unlike [the Q7 wrapped-frame result](https://github.com/20171806011/EM-FloatFormer/tree/research/dec10-q7-wrapped-frame-match/research/dec10_q7_wrapped_frame_match), no modulo labels or drift and no question about equality of transmission epochs. Unlike [Q12 shared-clock certificates](https://github.com/20171806011/EM-FloatFormer/tree/research/dec10-q12-shared-clock-certificates/research/q12_shared_clock_certificates), there is no common shift explaining a predeclared list of citations. Unlike [late retraction](https://github.com/20171806011/EM-FloatFormer/tree/research/dec09-late-evidence-retraction/research/dec09_late_evidence_retraction), no ranked window is deleted. This is not a compression lower bound for all timestamp data, or for transmitting the already-realized query's answer. It is quadratic in event count but **not** superlinear in the dimension of the dense constraint record.

## Reproduction and verification boundaries

```sh
python3 -B verify.py | diff - EXACT.txt
lean --version  # actually checked: 4.19.0, commit 6caaee842e94
lean --trust=0 Anchor.lean | diff - LEAN.txt
```

The Python oracle enumerates feasible clock assignments directly, not by the formulas. It compares all individual ternary threshold verdicts, all projected endpoint families over every nonempty set of anchor identities and values for the listed small cases, and all deadline palettes for a fixed anchor-identity set. Counts: 822 cap matrices, 93,898 candidate worlds, 35,209 posterior intervals, 761 complete anchor designs and 208 restricted palettes. These are exhaustive synthetic checks, not measurements.

16 named Lean kernel theorems verify triangle closure, feasible extremal vectors and prior witnesses, exact ternary endpoint tests, the midpoint result, clipping identities, and the zero-anchor decoder's indistinguishability obligation. `LEAN.txt` contains full axiom output for those named declarations; no sorry/nativeDecide or supplied physical assumptions beyond the structure and theorem hypotheses. The finite product enumeration proof, mixed-radix optimal bit count, recovery from threshold verdicts, and restricted-palette count are given in prose, **not** an end-to-end Lean coding theorem.
