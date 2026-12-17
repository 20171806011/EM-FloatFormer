# Does a label swap rescue two-record binding?

**No on the most diagnostic categorical-history cases.** An external paired-swap reader recovered the updated label in all 85 archived episodes, but predicted the same label for both records in all 85. On the 34 episodes where the true winners differed, the updated record was right 34/34 and the retained record was right 0/34. This extends the [original one-pass revision audit](https://github.com/20171806011/EM-FloatFormer/blob/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope/README.md), rather than rerunning it.

We also asked a distinct diagnostic question. If an oracle provides exactly one relation bit, **“are the two true winners equal?”**, can the scores distinguish the *two remaining joint labels*? On the categorical snapshot, yes for every archived episode, despite the ordinary pair reader getting both right in only 23/85. This is not evidence that the model can get the relation bit or answer both questions natively. In this arm the correct local winners are already written in the input text; a keyed parser is enough. The useful distinction is between a poorly bound native decision and residual information in the relative scores.

## Method

Public source: [85 episodes, original prompts and log probabilities](https://github.com/20171806011/EM-FloatFormer/tree/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope) from the frozen Qwen2.5-0.5B-Instruct Q4_K_M. Inputs there derive from BRAMS score pairs, not raw radio entering the language model. This analysis is post hoc. No parameter fitting, fresh inference, GPU use or new data acquisition.

For each field take the first-token log odds (bare A minus bare B) in the original prompt and subtract its log odds in the prompt with both records' A/B labels globally exchanged. Let the two resulting differences be d1,d2. The paired reader chooses each sign separately. Given only the oracle relation r (+1 equal, −1 different), choose between (+1,r) and (−1,−r) by the sign of d1+r*d2. This needs **four host evaluations per paired episode** (two questions × two labelings). It is a diagnostic on the existing archive, not a one-pass or zero-cost deployment. A fixed prediction made from the relation alone cannot resolve global A/B orientation; for balanced original/swapped orientations its mean joint accuracy is one half. Always score the orientation consistently; the two global orientations are not independent cases.

| Display | Separate signs: both correct / 85 | On unequal winners / 34 | With oracle relation / 85 | With relation, unequal only / 34 |
|---|---:|---:|---:|---:|
| History, categorical | 51 | 0 | 79 | 28 |
| Snapshot, categorical | 23 | 0 | 85 | 34 |
| History, numeric | 20 | 1 | 32 | 8 |
| Snapshot, numeric | 35 | 16 | 64 | 24 |

No margin ties. Do not interpret “85” as 85 independent demonstrations of a physical capability. The categorical snapshot has just **eight distinct visible prompt strings** (four possible winner pairs × two queried field names); the categorical history totals 28. The 85 base rows and their cyclic partners also reuse one radio-derived source table. In the original five-index reproducibility subset the categorical snapshot oracle diagnostic scores 5/5 in each of three archived replays, but ordinary paired predictions agree with those of the full archived run in just 4/5 each time. Categorical history agrees 5/5 for those five indices. This is not evidence about other language, field names, hosts, recordings, or benchmarks. In particular no inference about 4B native RF or new calibrated physical information follows.

## Reproduction

```sh
python3 -B audit.py | cmp - results.json
# Or use a local copy of the six fixed-source CSVs:
python3 -B audit.py --input-dir /path/to/dec08_revision_scope | cmp - results.json
```

Python standard library only. The six pinned inputs and their SHA-256 digests appear in results.json. The two-pass idea had previously been applied to [single-score comparisons](https://github.com/20171806011/EM-FloatFormer/blob/08d1a6b4b3af0d4e0a6e72a00fe64c8e352e4a95/research/dec08_score_coordinate_host/README.md); here the test is simultaneous binding after an update, plus the measured cost/benefit of supplying a joint relation. The numeric and categorical inputs measure different operations: one requires comparing signed scores, the other gives the winner explicitly. All claims here are empirical rescoring or descriptions of the scoring rule; no new Lean theorem is claimed.

