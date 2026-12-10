# Exact paired cost, grounding and pre-read prediction

Half the old variants are linked and half forked. Each old variant has
two equally weighted children. On a fork pair the old wire, query,
status, offered menu and CONTROL response all coincide. The actual
matched-readout signs in the two constructed physical supports are
opposite. A single MATCH bit after the commitment differentiates them;
no other offered bit does. This is an independently reprojected
digital property, not a law of natural RF fading. The two observed
reports would not certify the same impossibility if the late CONTROL
values differed, either before-read view leaked a case identifier, or
additional lawful reference actions were available.

Fix an independent algorithm seed if used. Any arm's initial
decision and probability forecast must agree on identical before-read
inputs. With no MATCH, each fork's identical remaining transcript
allows at most one of two hard guesses to be correct. Neither
guess obtains **grounded-correct** credit without that missing
reference. Linked cases can be resolved by old A and the
mode coordinate without any read. The score adjudicates the sufficiency
of allowable receipts **in this declared family**, not the reader's
internal explanation or cause attribution on an unrestricted source.

## Separate decision, grounding, cost and calibration axes

Let $c\in[0,1]$ be the actually **consumed** mean number of paid bits per FUTURE judgment, including wrong reads, not the offered right or a count pooled with old tasks. Each judgment has a hard cap of **one optional bit** and no other supplied later observation. Let $m$ be the fraction of
all old variants that are forks and get a MATCH. Since one precommitted
action serves both child comparisons and the old groups have equal
weights, $m\le\min(c,1/2)$. The accuracy and grounded-accuracy bounds
are sharp:
$$
A\le\min(1,3/4+c/2),\qquad
A_{\rm grounded}\le\min(1,1/2+c).
$$
The 3/4 base is perfect linked answers plus one of two fork guesses. For grounding the baseline is 1/2, from linked cases only; a correct fork guess is never sufficient grounding. Both intercepts use equal weight of linked and fork groups, and equal weight of the two children inside each fork. No statistical independence of real source parents is needed for these finite count upper bounds. If randomized policies are allowed, their fresh seeds must have the same law independent of the hidden child (equivalently couple on the same tape); pre-action views and non-MATCH receipts are equal conditional on that tape. The matching law suffices for attainment, not assumed of arbitrary hardware.

A fork pair has one before-read forecast $p$ for opposite labels;
its average Brier is
$$
 \frac{p^2+(1-p)^2}{2}=\frac14+(p-\tfrac12)^2 .
$$
Hence pooled **before-read** Brier is at least **1/8**, independently
of the amount of later evidence spending. A state/text-only policy
sees one canonical query with fixed status across all rows, so its
ex ante Brier is at best **1/4** on globally balanced forecast
truths. This does not mean its forecast is miscalibrated: in this
specific finite panel reporting 1/2 is exactly calibrated at the
report-bin level but uninformative. No parent-relative calibration
parameter or independent repeat law is inferred.

To attain both accuracy/evidence bounds for $0\le c\le1/2$, answer
from the old evidence on linked rows; on a fraction $2c$ of fork
rows preselect MATCH and otherwise use one fixed unsupported guess
(if that decision is permitted). One may use a feasible matched
quota, or independent randomization to attain the expectation.
For $c>1/2$, extra spending on linked rows cannot improve final
accuracy. The same policy can simultaneously meet the Brier floor
by giving certainty on linked and 1/2 on fork, **before** observing
any optional reply. The no-read CPU fixture instead defers when
unsupported; accordingly its answer accuracy is 1/2, not the
attainable 3/4 if allowed to guess. Its grounded accuracy reaches
the no-spend bound. State-only MATCH attains 100% correctness
after purchasing the bit on **every** trial. On that arm a correct
support citation credits the evidence just read and obtained,
never use of the original waveform. The benchmark keeps both
results visible rather than assigning a pooled scalar.

Security and provenance limits matter for this theorem. Real
conditional exchangeability, source state, window freshness,
hardware access rights, and matching outside read budgets are not
proved by a hash of a JSON transcript. If hidden labels, branch keys,
future receipts, source-time predictors or higher-bandwidth physical
views are available to a reader, the theorem is not an upper bound on
that differently informed experiment.

[BlindMini.lean](BlindMini.lean) verifies 16 declarations: typed cost,
equal nonmatching receipts, paired correctness and grounding cap,
attainment, exact Brier completion square and bound, finite summation,
normalized pooled cost algebra and randomized share arithmetic.
[exact_check.py](exact_check.py) independently enumerates 7,380 fixed
choice arrays of small linked/fork panels, verifies attainability at
each discrete dose, and recomputes recorded metrics exactly from the
published score count tables. The real-file parser, waveform control
lineage, stochastic controller authorization and access isolation are
not kernel theorems. See [LEAN_CHECK.txt](LEAN_CHECK.txt) for the
actual compile / independent module replay.
