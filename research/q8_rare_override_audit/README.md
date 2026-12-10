# Q8: audit a frozen next-read policy without taking two reads

A small **pre-registered override only on policy disagreements** can identify whether a frozen next-read router beats a fixed comparator. The scarce resource is coverage of the other action, not the number of ordinary captures. Sealing a prediction before reading does not supply that coverage. Even perfectly randomized selected-only feedback cannot tell which action uniquely would have helped on the same trial.

[Design and exact costs](THEOREM.md) · [Data provenance](DATA.md) · [Lean coverage](COVERAGE.md) · [CPU checks](CHECK.json)

[M7](https://github.com/20171806011/EM-FloatFormer/tree/ab7da780e10fab97f15d0c0a8b38781ff4e8a41b/research/dec02_m7_math) already uses a fair coin on every disagreement, with anytime bounds; here the override budget is small and the new target is exact worst-table variance for finite frames. [Q20](https://github.com/20171806011/EM-FloatFormer/tree/9a81ca9205ad4ee4e0755041f2cb4e636b58b027/research/dec09_q20_evidence_elicitation) uses randomized substitute actions for proper forecast scoring; here both policies are frozen, every chosen action is truth-scored, and we ask what nested uncertainty remains. [The prescored paired-evidence result](https://github.com/20171806011/EM-FloatFormer/tree/b293898d2e69ab0eba0be1384af1310a47ce6b3a/research/dec09_q8_prescored_new_observation) had paired reports but missing truth; this is selected-only even with complete joined truth. [Q8's finite audit](https://github.com/20171806011/EM-FloatFormer/tree/677647b1c2623e36870a8c36e0594bc638ca949c/research/dec09_q8_finite_audit_design) allocates new labels to learn a route, rather than validating a frozen route's average gain. No previous empirical verdict is changed.

Inverse-probability design estimation is classical ([Horvitz–Thompson](https://doi.org/10.1080/01621459.1952.10483446)). The complete-randomization variance is classical ([Neyman](https://doi.org/10.1214/ss/1177012031)). Here the additional results are the exact minimax comparison at declared budgets and a sharp gap between average and individual evidence assertions.

Use Lean 4.36.0 with built mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH:

    set -o pipefail
    ./replay.sh | diff -u LEAN_CHECK.txt -

The replay uses Python 3 standard library and Lean, with no measurement or model call.
