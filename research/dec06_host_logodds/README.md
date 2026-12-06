# Score-level evidence can differ from what a frozen host actually answers

The [earlier greedy pilot](../dec06_frozen_host_cpu_pilot/README.md)
returned constant complete-arm labels from SmolLM2-135M-Instruct even
when the correct sign was given in text. Here we keep the same
checkpoint, fixture, 12 base groups and 174 distinct prompts, and
measure the log odds of the two answer tokens before sampling. This
is a diagnostic on existing examples, not a new physical holdout or
a different prompt benchmark.

For a fixed group, let L(s,r)=log P(A)−log P(B), where s and r are
observed coordinate direction relative to the original vector (candidate
order times synthetic polarity) and reference sign respectively. These
are independently crossed. Multiply L by the sign of the
uncorrupted algorithmic target in each of the four cells, then average.
This is the signed 2×2 interaction, not the greedy accuracy.
A positive value means relative token score moved the right way in the
joint contrast. A wording-wide A/B preference or any contribution
from just one of the two crossed inputs cancels. Neither a positive
mean nor a sign change demonstrates that the model used the intended
arithmetic; neither measures realized classification performance.
The simple possibility of label preference is known; see
[Zhao et al., ICML 2021](https://proceedings.mlr.press/v139/zhao21c.html).

## Method and checks

Protocol digest before score collection:
`86a124c72d5905fbe0a639ea62200ab3c4f2a48864ce67d108b5c2f955440ea4`.
We use the first-answer A and B token IDs from the exact unchanged
chat prefix; we check prefix token stability for every prompt. Neither
grammar nor logit bias is used in this score collection. A and B must
both be returned in the pre-sampler top list; omitted tokens are not
imputed. One server slot and cache_prompt=false avoid prefix reuse.
The first 4/174 prompts in hash order give identical A/B log
probabilities with top-512 vs top-2048. See the
[pinned backend documentation](https://github.com/ggml-org/llama.cpp/blob/b6113/tools/server/README.md)
for the negative-temperature and presampler behavior. The earlier
grammar-constrained **choices** remain a separate measurement.

Each missing-evidence cell has an identical-prompt opposite-label
partner. The script checks this identity and exact zero contrast for
each one, rather than concluding from an aggregate around zero.
Four Lean 4.19.0 statements verify additive cancellation, the two
null cases, and the possibility of nonzero contrast despite a constant
binary decision in a toy integer model. They do not formalize CPU
inference or validate the model's reasoning.

## Results: changing the score is not the same as following the rule

The standalone labels were token IDs 49 (A) and 50 (B). Both were
present for all 174 unique prompts. All missing-input contrasts were
exactly zero. In both coordinate-intervention arms with both fields
present but one deliberately reversed, the signed contrast reverses
as expected from the paired design; these prompts are permutations of
the complete prompts, not new validation data.

| Complete arm input | Wording 0: signed log-odds interaction | Wording 1: signed log-odds interaction |
|---|---:|---:|
| Eight physical coordinates + reference | +0.01021 (6/12 positive) | +0.01267 (6/12 positive) |
| Measured sign + reference | +0.08009 | +0.00960 |
| Corrected sign, no arithmetic left | −0.18116 | −0.02136 |

The last two arms collapse several groups to identical prompts after
the text reduction; their identical group contrasts are **not**
independent replications. The raw coordinate contrast is mixed and
small: the wording shift in overall A-minus-B preference goes from
+1.109 to −0.341 log-odds units while 6 of 12 group contrasts have each
sign under either wording. Supplying only the measured sign and
reference does expose an aligned score interaction, yet the
already-corrected sign has an opposite relative token preference in
both phrasings. Both gave a constant A in the earlier delivered
choice test. This excludes a simple diagnosis that only the eight-value
arithmetic was broken in this setup; it also excludes saying that
no text evidence affected the scores. Do not invert these score signs
or tune a threshold on these same groups and call it generalization.
A next-stage blind test should include an independently frozen
sign-to-label control with symbols balanced before asking the host to
combine coordinates and reference.

## Reproduce

Reuse the inputs pinned in the [parent pilot](../dec06_frozen_host_cpu_pilot/README.md)
and its executable/fixture hashes. The repository need not contain
the model binary or the sealed fixture. From this directory:

```sh
lean --trust=0 -DwarningAsError=true Contrast.lean > /tmp/contrast-lean.log
cmp /tmp/contrast-lean.log lean.log
bash run.sh /path/to/llama-server /path/to/smollm.gguf /path/to/sealed-fixture > reproduced.json
cmp odds.json reproduced.json
```

The run is loopback-only, CPU, one slot and four threads. No 4B host,
new radio data, or energy result is included.
