# Does the second read reuse the same fault?
## A matched reset, a sharp impossibility, and an exact prospective test

[中文摘要](SUMMARY.zh.md) · [Derivations](PROOF.md) · [Exact outputs](exact.json)

**Status: mathematical design only. Zero measured sessions.** No hardware
was accessed, no model was trained, and no experimental claim follows from
these calculations. This is a test of a **mechanism**, not a second
evaluation of retained lineage or a drift correction.

The [two-call controller](https://github.com/20171806011/EM-FloatFormer/blob/d00a2cbae62db103e20afcd52835f290eaeba5bd/research/lv5-shared-noise-audit-dec14/controller/PROOF.md)
puts the full-budget feedback switch at $\lambda_*=9/25$ for dropout
$1/4$ and conditional inversion $1/8$. The parameter is the chance of
**copying the entire fault** (including a dropout), rather than drawing
again. Equal observed symbols need not be copies. A difficult session can
produce the same error twice by chance.

**Without a reset:** Suppose even the entire population pair table equals
the nominal mixture with apparent copy rate $L$. If each hidden session
has strictly interior rates and flips less than half its displays, the
true common rate $\lambda<1$ can be *any and only* the values satisfying

$$
0\le\lambda\le L,\qquad 25(L-\lambda)<9(1-\lambda).
$$

For $L=1/2$ the exact interval is $(7/32,1/2]$. A rate of $1/3$ and
a rate of $1/2$ can give exactly the same table. Only from
$L\ge369/625$ does such a table force $\lambda>9/25$; this statement
assumes the specified family, not just an estimated agreement percentage.

**With an independently validated reset:** Send two known commands in
one session. After the first, independently randomize the second to
KEEP with probability $25/41$ or RESET with probability $16/41$. Record
whether the two decoded fault symbols differ. At the switch, KEEP and
RESET are exactly equiprobable **among unequal pairs**, whatever the
session's fault prevalence. This remains a one-sided finite-sample test
under predictable changes of prevalence. A reset that changes prevalence
or leaves unaccounted dependence does *not* buy this conclusion.

### Proposed single study, no threshold fitting

| Order | Action |
|---|---|
| 1 | At the **865th** unequal pair, report **ABOVE** and stop if at most **403** of those 865 are KEEP. Otherwise continue. |
| 2 | At the **2,085th** unequal pair, including the first 865, report **BELOW** if at most **997** are RESET. Otherwise abstain. Stop. |
| 3 | Never exceed **6,331 sessions / 12,662 command calls**. Score a scheduled look reached on the final session, then abstain if unresolved. |

Keep every complete pair, including matches, in the audit trail. A missing
record is not a dropout. A failed fixture check or broken record chain
invalidates the study; do not silently delete or replace rows. The count
logic in `exact.py` is a synthetic test kernel, not a device driver,
validator of randomization, or authorizer for data collection.

* False direction: **<2.44%** off the boundary, **<4.87%** for either
  assertion at equality, *without* a lower bound on diversity. These are
  unconditional probabilities of issuing a false certificate, **not**
  errors conditional on a verdict or on completing the study.
* If every session's conditional baseline mismatch probability before
  reading is at least $2/5$, the design has certified power **>95.05%**
  at $\lambda\ge1/2$ and **>90.01%** at $\lambda\le1/4$, including
  deadline losses and the first look. No diversity floor means no
  uniform power. The floor is a planning assumption, not a measured fact.
* If copy rates themselves vary, a common-rate interpretation can fail:
  two populations with identical complete arm tables can have mean rates
  $17/48$ and $7/18$, on opposite sides of the switch.
* Testing a copy rate against $9/25$ is **not** testing usefulness under
  arbitrary sensor laws. To transfer the earlier decision result one
  must separately validate the deployment laws, menu and budgets.

### Reproduce locally

From this directory, using Python 3.10+ standard library and the
official Linux x86-64 Lean 4.36.0 `bin` first on PATH:

```sh
sha256sum -c SHA256SUMS
python3 -B exact.py > replay.json && cmp replay.json exact.json
python3 -B verify.py > replay.log && cmp replay.log lean.log
```

The CPU replay uses integer binomial tails, not a Monte Carlo confidence
estimate. All comparisons use rationals. `verify.py` checks binary
hashes, compiles both modules in a temporary directory with
`--trust=0` and warnings as errors, audits all 40 named theorems for
standard axioms only, then runs ordinary and `--fresh` Lean checks.
[Proof scope](PROOF.md#7-what-is-certified) separates the kernel,
paper argument and arithmetic. No general priority claim is made.
