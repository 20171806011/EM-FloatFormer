# Stage 14: exact ceiling for a rounded scalar-only decoder

The pinned Stage 14 [public pair ledger](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_phase1_option_a/phase1_option_a_per_pair_records.json) (Git blob `9f2502631fd0583f0c7841b0f7191faad4a3d3e8`) contains the final rendered scalar for the `amplitude_ordering.calibrated_shallow_bf16` condition. A threshold was already shown not to rescue it. Let any deterministic function of **that one published rounded scalar** assign one binary class, with no template, pairing, truth, or representation information at evaluation. Even an oracle choosing this function retrospectively on each whole panel can satisfy only:

| Archived panel | Pairs | Contradictory identical-key pairs | Degree ceiling | Exact oracle maximum |
|---|---:|---:|---:|---:|
| Ordinary | 512 | 275 | 156 | 136 |
| Held-template | 512 | 244 | 180 | 150 |

Unlike a cutoff, this is an unrestricted nonmonotone table. The bounded optimum is information about this **exported precision and scoring rule**; it is neither a new measured host result nor proof that the full-precision score or richer cache loses the information. The optimizer sees the panel's truth and cannot be treated as out-of-sample accuracy. This does not qualify the amplitude path, imply a trained lookup is reliable, or warrant reopening cutoff tuning.

## Exact method

Orient each pair as an edge from its negative-class score key to its positive-class score key. Convert each published decimal to integer units of one millionth. A shared key must receive the same class wherever it occurs. Identical-key pairs are impossible. All others count exactly when the tail receives 0 and the head 1; repeated edges retain their multiplicity. The degree ceiling counts at most the larger of the in-/out-degree at each vertex and divides by two, since each satisfied edge makes two incidences.

For the exact answer, split by undirected connected components. Assign each edge's score to a small binary factor. Eliminate one key at a time (smallest current induced degree, ascending key on ties). For every assignment of the other keys in its incident factors, replace these factors by their sum maximized over the eliminated bit. All nonincident terms stay fixed, so this preserves the attainable maximum exactly. Working backward through witness tables reconstructs a maximizer; the script independently scores it on the original pairs. Induced width is at most 2 and 3 in these two panels respectively. The Lean file checks the local binary elimination upper bound and attainability and the impossibility of the same-key opposite-label pair. It does not formalize the Python graph elimination end-to-end or replay all source rows inside the kernel.

## Reproduce

Save the linked raw JSON as `phase1_option_a_per_pair_records.json`. The script checks the whole Git blob before analyzing; no source panel is duplicated here. The selected fields were also processed independently from the byte-verified connector response by two separately implemented exact solvers (JavaScript and Python); both reconstructed compatible witnesses.

~~~sh
python3 verify.py phase1_option_a_per_pair_records.json | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true Cut.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

No model calls, hardware work, sealed-panel release, or changes to the native stages were needed.
