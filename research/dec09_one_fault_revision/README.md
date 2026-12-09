# Q9: a fresh calibration must separate the surviving fault explanations

A valid new calibration may settle one pair while leaving another pair unresolved. A vote among paths is not a certificate: two paths can depend on the same old edge, and two recordings can depend on the same old calibration lineage. The choice of fresh observation matters even when every old singleton answer stays valid.

## Model and observable answer

Each port has an unknown bit $x_v$. An edge reports $x_u\oplus x_v$. Old edges are grouped by their source lineage. At most **one old lineage** may contain any number of wrong reported bits, including zero; for a one-bad-edge model give each old edge its own lineage. New trusted edges and hard references are exact; a line labeled "fresh" is not automatically trusted in practice. A hard unary reference can be represented by an edge to a fixed anchor.

The receiver returns the target parity only when all physical worlds that satisfy the trusted constraints and the one-fault promise agree. If both values remain possible, return abstain and, preferably, two witnessed worlds. If no worlds remain, flag an inconsistent input or failed fault assumption. Under a compatible added trusted observation, previously certified answers remain valid, while any formerly uncertain query must be assessed against the **entire** surviving set. Agreement of a chosen representative, a voted path, or all singleton postings is insufficient.

## Exact worst-case design test

Fix a target pair $q=(s,t)$ and a trusted edge set $F$ including the proposed next trusted measurement. For a vertex cut $S$, write $h(S)$ for the number of **distinct old lineages** with at least one edge crossing $S$. A necessary and sufficient condition for the target to be certifiable on **every feasible readout** is:

> Every cut separating s from t that crosses no trusted edge has at least **three** crossing old lineages.

For necessity and sufficiency, the difference of two binary assignments is the indicator of a vertex set S. Their parity predictions disagree exactly on cut edges. If their trusted predictions agree, no trusted edge crosses S. If both assignments fit the same old readouts with at most one faulty lineage each, their disagreement can be supported on at most the union of those two lineages. Conversely, any such separating cut with at most two old lineages gives two ambiguous worlds: start at a trusted-compatible assignment, flip S, and use the old predictions of one assignment on the first disagreeing lineage and of the other assignment on the second. Elsewhere the predictions agree. Both then fit the identical readout with at most one faulty lineage. The proof works with fixed compatible hard-reference values.

With one lineage per edge this means a minimum of three old edges in each separating cut after contracting the trusted-edge components (if the endpoints already contract together there is no separating cut). With grouped lineages, count sources, not edges, paths, or repeated records. This is a distance-three criterion in lineage coordinates, not a claim of novelty for the coding-theory distance bound itself. The selective-revision question is which task is safe after the chosen exact measurement, not whether the entire state can be error-corrected.

## Exact test for the readout we actually got

An easy implementation tries every possible suspect lineage (including no fault): drop that lineage's old constraints, add the trusted ones, and retain the consistent signed graphs. In each retained graph, a connected target pair has the certified path parity for that branch; an unconnected pair can have either parity. Take the union of these possibilities. This is an exact union, not majority voting over fault hypotheses. Eliminating a hypothesis never silently invalidates an old certificate. Impossible branches need not stay in the post-update certificate.

An equivalent diagnostic exposes *why* a target remains ambiguous. From a single feasible representative $\hat x$, record its mismatch set $M$, and for a difference cut $S$ let $C=\delta(S)$ restricted to old edges. The alternate world's mismatch set is $M\triangle C$. Only cuts that avoid trusted edges are admissible. Thus:

- With no current mismatches, an alternate cut may cross at most one old lineage.
- With one current mismatching lineage $g$, an alternate cut may cross just $g$ (or none); if it crosses another lineage, it can cross only one other and must **cancel the entire old mismatch pattern in g**, i.e. $C$ restricted to $g$ must equal $M$.
- The target can be certified exactly when no such alternate cut changes its parity. This readout-specific criterion can succeed even when the worst-case design test fails.

A proposed fresh trusted edge $e$ will resolve a currently ambiguous target under **either** feasible new outcome exactly when it crosses every difference cut between two current worlds disagreeing on that target. This is the right diagnostic selection criterion, not the apparent number of votes after adding $e$.

## Minimal simple old network with an unsafe strict path majority

Use old edges below, each in a separate lineage:

| Edge | Report |
|---|---:|
| b–v | 0 |
| v–c | 0 |
| v–w | 0 |
| w–c | 0 |
| b–c | 1 |

The three simple b-to-c paths vote 0, 0, 1. The two zero votes share b–v. The first world has all four bits 0 and only b–c wrong. The second has only b set to 1 and only b–v wrong. Strict path majority returns 0, but the latter world makes the true answer 1.

Now add a fresh initially isolated port p and trust $x_p\oplus x_b=0$. The new observation certainly resolves p–b. It does **not** permit transporting the voted b–c bit to p–c: both worlds remain valid by setting p=b. Every singleton in the free component remains unresolved under global flip, and any singleton in a separate trusted anchor component remains unchanged. The correct p–c output is abstention, not a guessed 0. A subsequent trusted b–w read *does* settle p–c under either outcome: the old evidence already robustly certifies w–c=0 (the two admissible faulty edges are b–v and b–c), hence p–c equals the new b–w read. If deciding b–c before adding p, directly choosing trusted b–w already suffices.

This four-vertex five-edge **old core** is minimal for strict unsafe majority among at least three distinct simple paths in a simple graph: fewer than four vertices allow at most two such paths, and a connected graph with at most as many edges as vertices is a tree or unicyclic, also allowing at most two. The fresh port and any separate anchored singleton are not part of the minimal voting core. With repeated direct reports, a smaller lineage illustration is 0,0 from one shared source and 1 from another; either apparent camp may supply the sole poisoned source.

## Reproduce and scope

    python -B verify.py | cmp - exact-check.txt
    lean --version
    lean FaultRevision.lean | cmp - lean-axioms.txt

The exhaustive oracle checks every small simple graph through four vertices, uniquely labeled edges and all two-lineage colorings, all old readouts, and every candidate trusted old-port pair. With a separate toy instance it checks the two opposite worlds surviving the attractive new observation. Six Lean 4.19 declarations verify the two-lineage support and ambiguity witnesses, the equal-trusted-edge cut identity, exact shared-path counterexample, and which alternative diagnostic resolves it. The full arbitrary-graph theorem and readout-specific residual algorithm have the written proofs above, not a complete formalization. No `sorryAx`, recording, or empirical fault-rate claim.
