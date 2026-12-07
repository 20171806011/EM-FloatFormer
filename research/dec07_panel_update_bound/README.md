# One new observation can help every answer and break the panel

**Q9, exact finite model.** Start from the component-wise Bayes answers
for a binary panel. Reveal one additional observation and recompute the
true posterior component-wise Bayes answers. Every component's expected
accuracy can improve strictly while the probability of getting the
whole panel right drops by arbitrarily close to **50 percentage points**.
Two answers and a one-bit observation suffice. It is a change in the
decision objective, not miscalibration, bad evidence, or approximation.

The distinction between marginal and joint modes, and the half-unit
worst-case *posterior regret* bound, are known; see
[Dembczyński et al., Proposition 3](https://www.mathematik.uni-marburg.de/~eyke/publications/dembczynski_762.pdf).
The test here is a before/after comparison for the *same* population:
the old rule is Bayes per component before the read, the updated one
after the read, and every individual accuracy improves. This note
does not claim a new generic regret bound over known multilabel theory.

## Bound with a measurable update rate

Write the old panel as (a), the updated marginal-mode panel as (b(z)),
and (D) for the drop in all-correct probability. On any observation
(z) for which the action changes, choose one changed coordinate (i).
If the old panel is correct then the new answer to (i) is wrong.
Since the latter is a posterior marginal mode, its error probability
is at most one half. Hence the conditional panel drop is at most
(1/2) on changed rows and zero otherwise. Averaging gives

```text
D <= (1/2) P(panel changed).
```

More precisely, on a changed row where the selected new coordinate has
posterior confidence ((1+c)/2), the conditional drop is at most
((1-c)/2 - P(Y=b(z) | z)). A changed coordinate with the largest
confidence is valid in this bound. The argument holds for any finite
number of binary labels and any finite observation/memory partition,
including ties. With no additional restrictions the half-unit bound is
sharp, by the next example.

## Sharp example, with strict modes before and after

Give the two possible observations equal probability. Choose positive
integers (m,t) with (m>4t). Each row is normalized by (2m).

| Observed bit | 00 | 10 | 01 | 11 | Marginal-mode panel |
|---|---:|---:|---:|---:|---|
| 0 | m−t | 3t | 0 | m−2t | 10 |
| 1 | m−t | 0 | 3t | m−2t | 01 |

Before the read the unique marginal-mode panel is 00. Each separate
accuracy increases by (t/(2m)). The whole-panel accuracy falls from
((m-t)/(2m)) to (3t/(2m)), a drop of (1/2-2t/m).
Hold (t=1) and let (m) increase. This proves a supremum, not that
a strict-gain example attains a 50 pp drop. At (m=100), each separate
accuracy goes from 50.25% to 50.75%; whole-panel accuracy goes from
49.5% to 1.5%. The joint MAP answer stays 00 on both observations.

## What the receiver would need to report

If an application scores only the whole panel, choose the joint MAP, or
compare the posterior mass of the proposed panel against that of the
old panel and retain the old answer if it wins. For this two-action
gate a calibrated posterior difference suffices, without materializing
the whole joint table. This protects only the joint objective (in
conditional expectation), not each component at once. Marginal
probabilities cannot certify the sign: the two rows (4,2,0,4) and
(0,6,4,0), both divided by 10 in the order above, share marginals
(P(Y_1=1)=0.6, P(Y_2=1)=0.4). The 00→10 update changes the
joint correctness probability by −0.2 in the first and +0.6 in the
second. A practical Q9 test should score the predicted *joint update
benefit* separately from per-answer confidence, and keep an explicit
keep-old arm. This is a mathematical construction, not a re-analysis
of the project's Wi-Fi accuracy numbers.

## Reproduce and audit

```sh
set -o pipefail
lean --version
lean --trust=0 -DwarningAsError=true Panel.lean | tee rerun-axioms.txt
cmp axioms.txt rerun-axioms.txt
python check.py > rerun.json
cmp results.json rerun.json
```

Actually checked with Lean 4.19.0: 13 declared theorems, only standard
`propext`, `Classical.choice`, and `Quot.sound` where listed. No
`sorry` or native-decide proof. The Lean statements prove weighted
event inclusion, per-observation bounds, finite aggregation in integer
numerators, strict marginal modes and score numerators for the family,
and the equal-marginal ambiguity. Interpretation as normalized
probabilities and the limit argument are written above, not mechanized.
The independent Python enumeration checks 523,275 pairs of small
integer tables, with exact arithmetic and explicit tie-breaking.
