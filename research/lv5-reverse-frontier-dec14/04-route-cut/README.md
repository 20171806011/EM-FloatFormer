# ROUTE-CUT: When to remember the payload, when to remember the route

**Research status, 2026-12-14:** exact restricted model, kernel-checked algebra, locked synthetic rehearsal. **No physical RF trial.** A laboratory acquisition with an independent truth path is outstanding. No GPU, private samples, host model, cloud spending or new external activity is required to reproduce the package.

If a receiver can retain just one old bit, remembering **where to look** can be more valuable than remembering **what it heard**. The switch is predictable from the measurement options available and which question will be asked, even though that question arrives only after the last measurement. A pilot that can be chosen using an old bit is not equivalent to a fixed pilot with the same accuracy on a balanced population.

## Controlled test at a glance

Two old noisy bits report a payload and the current routing state. After the memory cut the route has t independent opportunities to change. The new payload is then sent on its current port, with a fair unrelated symbol on the other. All arms must select a port **before** a fair late question asks for the old or new payload. The one-read arms get one selected symbol. The two-read arms get one control slot and one selected symbol. Extra pilot and replay are compared at the same old width, slot count and latency. All predictions are sealed as two bits before either question.

At an error target of 1/8 the ideal model predicts:

* **One data read:** at age 1 the old register needs four names; dropping just the old route bit increases only the new-answer error. At age 2 four names still suffice; at age 3 or later even uncompressed old inputs no longer suffice.
* **One extra current-route pilot:** one old bit, retaining the payload, suffices at every age. An actual second exposure of the retained bit, an unrelated donor or an erased control cannot replace that pilot.

[Locked protocol](PREREG.md) · [Physical requirements and actual blocker](ACQUISITION.md) · [Derivation and limits](PROOF.md)

| Fixed policy | Old names | Reads | t=1 ideal / scripted | t=6 ideal / scripted |
|---|---:|---:|---:|---:|
| FULL, follow retained route | 4 | 1 | 10.010% / 10.101% | 15.484% / 15.485% |
| CUT, drop route | 2 | 1 | 17.188% / 17.288% | 17.188% / 17.102% |
| FIX, fixed port despite both bits | 4 | 1 | 17.188% / 17.288% | 17.188% / 17.102% |
| DROP, drop old payload | 2 | 1 | 31.885% / 31.863% | 37.359% / 37.357% |
| FRESH, measure present route | 2 | 2 | 7.617% / 7.639% | 7.617% / 7.483% |
| PLAY, repeat retained payload | 2 | 2 | 17.188% / 17.102% | 17.188% / 17.105% |
| SWAP, independent donor | 2 | 2 | 17.188% / 17.078% | 17.188% / 17.206% |
| ZERO, erased control | 2 | 2 | 17.188% / 17.288% | 17.188% / 17.102% |

Mean of the two binary losses. The [scripted run](evidence/dryrun.txt) used 16,384 episodes per age, paired across arms. PLAY minus FRESH was 9.4635 and 9.6222 percentage points. The joint procedural gate passed **on generated inputs only**. Even an exact generator does not establish RF feasibility, identify a natural channel or validate a model in deployment. The 1/16 random flips are imposed by the source. The apparent 2→3 cutoff is analytic, not a measured transition in this t=1,6 check.

## A resource law without specifying a policy

The port module may use a fixed or selectable menu of noisy, even asymmetric, route-only tests. Its optimized register curve depends on two measurable values: neutral route correlation b0 and the improvement Δ from knowing the old route bit. The payload's value A and the incremental steering value C=BΔ determine all register sizes. Relative to a one-name register, two names buy max(A,C), three add half the smaller, four buy both. The [proof](PROOF.md) gives a matching bounded online controller, independent lower bound, a hard-budget recursion, validity of this two-number interface and when it no longer applies. The trusted algebra is only a portion of the written stochastic result.

A **supplementary**, not preregistered, comparison gives a more discriminating test: one asymmetric pilot, versus that pilot or its mirror selected through the old register. Both have 87.5% neutral routing accuracy. At age 1 and a 1/32 chance of the old question, the single pilot fails a 10% risk target even with unlimited old memory (10.803%); the selectable menu passes with one bit (9.438%). The optimal bit switches from payload to route. This is [exact arithmetic](evidence/menu.txt), not an additional physical endpoint.

## What was checked

* [Forward oracle](oracle.py) independently sums the joint source law and tests every one of 15 partitions of the four old symbols and all port choices per receipt. The decoder relaxation uses unrestricted terminal information; a matching explicit register implementation closes the gap at each of 120 tested cells. The [18,708 cases](evidence/oracle.txt) include mode and age multiplicity, including unreachable action choices, not 18,708 distinct problems.
* [Dry run](dryrun.py) exercises the eight fixed policies, the timing and assignment schema, paired tests, a synthetic FSK comparator fixture and corruptions including stale pilots, wrong width, wrong source binding, illegal inputs and insufficient receipts. It is a logic harness, not an RF driver or an attester. Both [protocol hash](PREREG.sha256) and [executable hashes](EXECUTABLES.sha256) were made locally before the scoring run. They are not an external timestamp.
* [Menu audit](menu_check.py) evaluates [560 additional exact cells](evidence/menu.txt). It checks all masks and optimizes the pilot and terminal decisions on their actual joint conditional laws. A separate [power bound](ideal_power.py) uses only the ideal iid model and frozen decision thresholds. Neither supplementary calculation modifies or retunes the gate.
* [Kernel record](evidence/kernel.txt): three Lean 4.36.0 modules, 35 named theorems, 10 successful commands, trust=0, warnings as errors, per-module and fresh replay. Only propext, Classical.choice and Quot.sound in named axiom reports. Scope is documented in [the proof](PROOF.md).

### Why this many episodes? A supplementary sensitivity calculation

Under the ideal independent generator the old and new error indicators within each fixed arm are independent: where the old bit is retained, its error is independent even of the value of P used in replay; DROP uses a constant guess for the independent X. For each arm the generating function of twice the episode loss is (1−p_x+p_x w)(1−p_z+p_z w). For the paired PLAY−FRESH contrast, twice the episode difference has masses 15/512, 384/512, 113/512 at −1,0,+1. The power script enumerates this shared-source contrast and uses the exponential Markov inequality with rational w, exact integer powers and outward rounding. Include boundary ties conservatively and sum failure bounds over all cells without assuming independence across arms.

The [union upper bound](evidence/power.txt) for missing any numerical threshold under that ideal iid law is 21,307,938,061 / 10¹⁵ (about 0.00213%). It is a design sensitivity calculation made after the lock. It assumes no missing records, RF mismatches or model violations and is **not** a reliability estimate for a real device or a p-value for the scripted run.

## Local replay

From this directory with Python 3.12 (standard library, assertions enabled):

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256 EXECUTABLES.sha256
python3 -B oracle.py      | diff -u evidence/oracle.txt -
python3 -B dryrun.py      | diff -u evidence/dryrun.txt -
python3 -B menu_check.py  | diff -u evidence/menu.txt -
python3 -B ideal_power.py | diff -u evidence/power.txt -
~~~

For a clean kernel replay, use the matching Linux binaries for lean and leanchecker on PATH and set MATHLIB_ROOT to the corresponding prebuilt Mathlib checkout specified in [the toolchain lock](toolchain-lock.json):

~~~sh
MATHLIB_ROOT=/path/to/mathlib4 python3 -B verify.py
~~~

This compares the frozen oracle, dry run and menu transcripts and rebuilds all proof modules in an empty temporary directory, then checks the axiom report and fresh replay bytewise. The supplementary power comparison is separate. No downloads or external service calls are made by these commands.
