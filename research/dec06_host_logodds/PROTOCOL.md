# Protocol before score inspection
Reuse the 12 hash-selected groups, six arms, three representations
and both exact prompt phrasings from the frozen-host pilot. Do not train
or select any thresholds. Read native first-token pre-sampling log
probabilities, greedy temperature -1, no grammar/filter/logit bias,
n_probs 512; verify A and B are both single appended tokens with the
unchanged template prefix and stop if either token is missing. Compare
top-512 and top-2048 collection for the first four prompts by fixed hash.

Per group/arm/format compute mean sign(uncorrupted oracle) times
(logP(A)-logP(B)) over all four cells. Summarize mean, median, number
of positive/negative/zero groups, and displayed choice of the earlier
pilot separately. Null arms must have prompt-identical opposite-label
pairs and exactly zero contrast after conditioning on that prompt.
Score only fixed contrasts and do not use this set to calibrate a policy.
Check the corrected-sign arm first to distinguish input processing from
the model's response to an already-computed sign. Report both wordings
regardless of sign. No claims about the 4B host, hidden internal features,
new RF data, or actual decision improvement.
