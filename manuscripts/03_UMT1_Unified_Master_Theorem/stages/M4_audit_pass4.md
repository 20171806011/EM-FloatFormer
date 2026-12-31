# M4 · Pass 4 — challenge to the rate and limit claims

Four reviewers worked independently of the original constructions. The table separates verdicts on the inspected drafts from stronger lemmas proposed in their reports. The latter are not counted as independently accepted on the strength of the proposing report.

| Review | Attack and result | Separate certificate |
|---|---|---|
| [Interleaving and pilot timing](AUDIT_pass4_interleaving.md) | SC7 and FI1–5 survived the tests of adaptive selection, time order and shared budget. Providing the full pilot record on selected paths cannot simply be justified by unconditional monotonicity; condition on nonpilot data and each prefix event. FI4 uses a fixed positive deployment margin when giving up the bank on rare paths. The sharper early-release problem was extracted as PL1–4. | [check_review_interleaving.py](../repro/check_review_interleaving.py) |
| [Blind endpoints and arithmetic limits](AUDIT_pass4_limits.md) | The quadratic finite obstruction, the failure of endpoint closure, and the uniform-shift and two-scale estimates survived. The sharper BL6 and CL1–7 are additional results. They depend on different assumptions: exact maximum information and fixed finite alphabets for the former, three specific sampling times and a bounded uniform frequency prior for the latter. | [check_review_limits.py](../repro/check_review_limits.py) |
| [Old face and first binding edit](AUDIT_pass4_cushion.md) | ED0a, GE5–7a and QC1–4 survived. Their proofs do not need positivity at every optimum or an implicit bound on independent seed size. The explicit tangent neighborhood QC4a, maximal scheduling gap QC5 and full GE8–9 radius-and-length laws were staged separately. | [check_review_cushion.py](../repro/check_review_cushion.py) |
| [Binary exchange](AUDIT_pass4_greedy.md) | Confirmed the earlier sufficient comparison argument and derived a different sharp result via changed-prior extremizers and a compensated score bound. GR2 includes directed interval subproofs, GR3 keeps the endpoint under a root correlation budget, and GR4 proves failure above 3/4. GR5 is explicitly a bound, not an optimality result for three or more probes. | [check_review_greedy.py](../repro/check_review_greedy.py) |

[Pass 5](M4_audit_pass5.md) assigned the stronger statements to other reviewers. In particular neither the intervals certifying the scalar exchange lemma nor finite samples of the three-time experiment are evidence for an unproved universal theorem on general channels.

