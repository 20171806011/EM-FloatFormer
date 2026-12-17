# Resource-bounded cognition: what knowledge lets an agent forget?

This research package separates **when a law is learned**, **what can be
measured after a record is gone**, and **where the ability to redeem unused
experiments is stored**. It includes three mathematical families with concrete
upper and lower bounds, negative controls, and CPU reproductions. These are
restricted realizations, not a universal five-resource theorem or a claim
about learned host models, measured energy, or real RF.

| Part | Result | Boundary |
| --- | --- | --- |
| [Information](information/README.md) | For a delayed bit request and a single missing track, exact lossy storage asymptotics with adaptive surviving-bit reads; early vs. late calibration can separate polynomially even at equal Shannon information and equal optimal mode-guess accuracy. | Single requested bit, independent calibration noise, tagged missing track, noiseless live rereads. |
| [Active calibration](intervention/README.md) | A finite deterministic menu-packing law; for one noisy terminal read, conditional repair dependencies reduce to disjoint pairs in an undirected graph. Early/late ranking can reverse at the same observation budget, and a private choice of timing can beat either fixed timing under a uniform hard seal budget. | Known one-outage law, fresh symmetric read noise, single delayed request. The task may not observe the private timing coin before choosing a query. |
| [Online accounting](adaptation/README.md) | A one-packet fallback game gives exact long-run error infima for two classes of controller. An advancing credit account and a fixed autonomous state need not have the same achievable error. If the safety and performance classes coincide, this particular gap disappears. | Oblivious mode/packet paths, detectable misses, exact second read, pathwise prefix spending; any persistent clock or external credit service counts. |

## Concrete comparisons

* The information result compares calibration laws at equal Shannon information
  under a uniform mode and equal MAP success, while keeping the original
  worst-case task guarantee. It is the tail over *which modes might be wrong*,
  not either scalar metric, that can determine how much history must survive.
* On four slots with read crossover .01, target error .035 and drift .42,
  mixing calibration timings achieves fewer than .29945 retained bits per
  slot asymptotically. The fixed early/late lower bounds exceed .30933 and
  .33559 respectively. These are analytical bounds; the small synthetic panel
  tests the predicted policy behavior, not all coding schemes.
* In the repeated binary example, the asymptotic data-memory rate for
  vanishing error moves from 3/4 to 7/8 when the growing credit account is
  removed and spending must remain safe on more volatile paths. A particular
  fixed block implementation in the replay is deliberately simple: its
  measured error is not the finite-agent optimum.

## Reproduction and proof coverage

Run from this directory with Python 3.10+ (the supplied run used Python 3.12)
and Node.js. Lean scripts target Lean 4.19.0.

```sh
node check_menu_core.mjs
lean MenuBinaryCore.lean
(cd information && python3 -B audit.py)
(cd intervention && python3 -B replay.py)
(cd adaptation && python3 -B replay.py)
```

The root-side menu checker independently evaluates 53 seeded/edge menu
fixtures at four coordinates: 2,947,203 candidate code cells were evaluated
after pruning smaller candidates. The Lean core checks that a binary probe
separating every opposite-target pair of a nonconstant binary target must
equal that target or its complement (axiom report: propext). This lemma and the
lane-specific structural lemmas do **not** formalize the complete entropy or
asymptotic theorems. Proofs and test scopes are in each part. Simulations
generate synthetic inputs from declared seeds; the existing engineering
holdouts, raw weights, and private project materials are not included.

## Engineering prediction, not a completed experiment

A clean follow-up in EM-FloatFormer would hold the data/noise and number of
reads fixed, compare calibration before versus after freezing a representation,
and include a calibration law with shifted wrong-mode tails at matched MAP
accuracy. Log whether the task can observe the timing choice. If comparing
online controllers, put the credit ledger/clock inside the accounted state
and report both the in-class and broader spending contracts. Use independent
post-seal acquisitions, not replay of a saved table. Only after these controls
would a change in measured behavior be evidence about continuous I/Q or the
actual host. No physical run or training is asserted here.

Related tools include classical random-access codes, side-information vending,
local recovery, decision comparison and online approachability. Each proof
lists its closest ingredients. The package makes no priority claim.
