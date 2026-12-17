# Clocked revision: what new evidence still cannot replace

The integrated Q2/Q10 benchmark separates three requirements for answering a late question about a signed frequency change: the requested old baseline survived, the new receiver clock was calibrated, and the new target belongs to the requested source and epoch. Two references can fix the clock without fixing either of the other failures. An alternative source works only under an independently justified relation, not because its calibrated number looks plausible.

- [Crossed physical fixture](physical/README.md): 24 cases, including identical digital samples in two different physical-frequency worlds, wrong-source and stale controls, and an exact bounded-error interval.
- [Exact cache and reread frontier](frontier/README.md): two old bits with independent old/current sources and reliable matched reads, one old bit if an independently verified shared shift makes the current alternate source a valid proxy, and no solution when the required new fact remains unobserved or too unreliable.
- [Public-data feasibility](BRAMS_FEASIBILITY.md): BRAMS supports a proposed calibration-only cross-check, not the complete signed-revision benchmark without independent source-and-epoch target frequency truth.

This is a synthetic protocol and audited mathematical result, not a newly acquired RF experiment or a demonstrated language-model capability. The fixture, frontier and cross-check were rerun separately. Five plus twelve Lean 4.19 declarations checked the finite/arithmetic ingredients; the full operational proof and real-valued arguments remain written.

From this directory:
```sh
(cd physical && python3 -B benchmark.py | cmp - exact-check.json)
(cd frontier && python3 -B verify.py | cmp - exact-check.txt)
(cd frontier && python3 -B verify.py --physical-json ../physical/exact-check.json | tail -1 | cmp - joint-cross-check.txt)
```
