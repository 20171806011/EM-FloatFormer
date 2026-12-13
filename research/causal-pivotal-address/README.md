# How much must a forecast remember to cite a bit that really matters?

Consider two probability forecasters on the **same fair binary archive**.
They have identical passive prediction problems after a bijection of
archives. Pick **any two** late questions: even their full tables of
one-bit interventions match after a permutation of the physical
coordinates. Yet the memory needed to give forecasts **and** point to
a coordinate that changes the answer can differ by an unbounded factor.

**中文摘要。** 这里不是预先给某个位置贴上“有效证据”标签。锁定预测规律后，
翻转所指的原始位，如果该题的真实概率改变，这个位置才算有用。所有位都能选，
包括决定从哪里取数的选择位。审核方在提交后取两枚独立的含噪结果，比较它们
是否不同。十五个后揭问题中，任挑两题，连整张单点干预表都能对齐；
但要用同一份记忆应对所有题，在规定的容量档位上，一套任务至少要 255 位，
另一套至少要 855 位。只把选择位的汇总方式从多数改成奇偶，两套都能用
45 位同时达标，尽管**一处都不许错**时所需的 255 位和 915 位完全没变。

## What is measured

A producer sees the old record, retains one deterministic b-bit label,
then receives one independent uniform question. It submits a forecast
and one raw coordinate, with no access to the old record at that point.
A frozen verifier owns the archive. Only **after** submission it samples
a factual result and an independent result with that coordinate toggled.
Neither goes back to the producer. The two conditional probabilities
are always 1/4 or 3/4. Verification uses a measurable score, not access
to a hidden eligibility flag:

* A genuinely pivotal coordinate gives disagreement probability **5/8**,
  versus **3/8** otherwise. A single disagreement is not a certificate.
* Require mean disagreement at least **19/32**, hence pivotality at least
  **7/8**, and mean excess Brier risk at most **1/128** on the factual
  forecast. The same producer must meet both conditions.

Let r≥3, m=2^r−1 questions, s≥4m address bits, and use capacity levels
b=m+qs, q a nonnegative integer. **All b bits are freely interchangeable.**
The grid restricts offered capacities, not how the encoder uses them.

| Required guarantee | Low-rank addresses | High-rank addresses |
|---|---:|---:|
| Exact passive forecasts only, minimum bits | m | m |
| Exact forecasts and pivotal citations on every record, minimum bits, either selector | m+rs | m+ms |
| Two mean scores above, majority selectors, minimum q | r | ⌈7m/8⌉ |
| Two mean scores above, parity selectors, minimum q | 1 | 1 |

The parity row is a **post-forecast negative control**. Its explicit
producer uses only 3m bits: predict exactly, then point to one of three
public selector directions that can change the response. We do not
claim 3m is the optimum if arbitrary bit widths are available.

The separation does not depend on offering only grid capacities. For
m=15 and s=60, the minimum bit counts at the two mean scores with
majority selectors lie in **[237,255] versus [818,855]**. At m=31 and
s=124 the intervals are **[617,651] versus [3433,3503]**.
These are finite mathematical examples with enormous raw input spaces,
not tested memory sizes for an actual receiver.

The critical difference is which address guesses can be right together
across the entire question bank. Two-at-a-time agreement need not
extend to one coordinate permutation that works for every question.
Even knowing the exact full-credit memory cost does not determine
what happens when mistakes are allowed.

## Proof and scope

* [Construction, proofs, and comparison with earlier results](PROOF.md)
* [Reproduction and exact formalization boundary](VERIFY.md)
* [Frozen hypotheses](PREREG.md) and [integer/rational checks](exact.json)

Run `bash verify.sh --fresh` with Lean 4.36.0. The 17 local Lean
modules contain 91 named theorems. They include the **matching
positive-tolerance grid thresholds** for a finite interface, with
the list bounds proved rather than assumed. The reduction of the raw
cube to that interface and parts of the parity control are written
proofs, not end-to-end mechanization. No external project imports.

This is a single-cut memory theorem. It charges neither the verifier's
archive nor offline computation, temporary workspace, the fixed program,
or the final address channel. It is not about cryptographic authenticity,
physical causation inferred from observational data, RF performance,
or literature priority.
