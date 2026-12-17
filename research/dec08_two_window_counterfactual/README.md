# Two questions, one recording: a counterfactual sanity check

This is a small CPU synthetic gate for EM-FloatFormer [Q12/Q13](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md), not a new result about an LLM or natural RF. It complements the [prior BRAMS revision experiment](https://github.com/20171806011/EM-FloatFormer/blob/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope/README.md) by changing the source samples, not a textual score or winner. Can two decoders that both get every factual answer right be separated by changing only the supporting waveform?

## Fixture and intervention

Each seed defines one 128-sample synthetic complex integer recording and two disjoint 16-sample planted windows. Start, phase and gain vary by seed. The labels are directions of the within-window quadrature walks. Encode each complete recording before revealing either query. Test all four answer pairs, retaining the same background and metadata inside a seed. For a one-bit edit only the corresponding time window changes; verify exact equality of all IQ samples outside it and all squared IQ magnitudes everywhere. For a label-preserving sham, rotate each planted window by the same quarter-turn and also rotate a disjoint background segment. This is an exact discrete fixture, not a realistic RF channel or a same-spectrum control: complex spectral power at signed bins can distinguish these directions. Candidate windows are supplied to the reference encoder; evidence localization is **not** measured.

Three encoders retain two binary values: (i) signs of the within-window sum of imaginary conjugate products; (ii) the two original labels, intentionally leaked into metadata and held fixed across edited recordings; (iii) first physical sign and second metadata bit. The reader simply returns either stored value upon receiving the respective query. With a tone of amplitude g and signed step s in {-1,+1}, each consecutive conjugate-product imaginary part is s*g^2; per-window phase rotations cancel. This fixture should be treated as a counterexample to factual accuracy plus sham stability as evidence of physics use, not as a model comparison. For actual evaluation split by parent capture, hide fixture truth & parent-order keys from the model, freeze cache before the questions, and isolate evaluation sessions so other worlds cannot reveal missing facts.

## Results

| Reader | Original jointly correct / 64 | Four worlds jointly correct / 256 | Scope-only edges / 512 | Strict edges / 512 | Sham unchanged / 256 |
|---|---:|---:|---:|---:|---:|
| Both physical | 64 | 256 | 512 | 512 | 256 |
| Both from frozen metadata | 64 | 64 | 0 | 0 | 256 |
| One window + one shortcut | 64 | 128 | 256 | 128 | 256 |

Scope-only requires flipping the edited answer and leaving the other unchanged. Strict requires both answers correct *before and after* each directed edit; an unchanged wrong answer earns no credit. A block with all four worlds jointly correct automatically gets all eight strict edges; these are dependent diagnostics, not eight independent confirmations. The 64 seeds are synthetic blocks, not 256 independent recordings. For real experiments additionally require that the model locate supporting evidence before seeing edits; confuse measured localization neither with provided windows nor with accuracy. Run waveform interventions separately from internal cache swaps and separately from receiving a fresh measurement.

## Reproduce

```sh
python3 -B audit.py | cmp - results.json
lean --version  # tested on Lean 4.19.0
lean --trust=0 -DwarningAsError=true Factorial.lean | cmp - lean-axioms.txt
```

Six Lean statements check four-world ideal and shortcut counts, the stability counterexample and the upper bound of two joint successes for any deterministic readout of just the first truth (conditional on fixed metadata and other nuisances). Five are axiom-free; the functional upper bound uses only propext and Quot.sound. IQ generation and exact sample-level intervention checks run in Python, not Lean. No frozen host, training, external dataset, or hardware was run.
