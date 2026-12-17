# EMF V41: orthogonal text open-set gate for the frozen host
Anchors: [V40](https://github.com/20171806011/EM-FloatFormer/commit/8b04483c00f23fe9347967afe490813fa49bc789) and unchanged [V39](https://github.com/20171806011/EM-FloatFormer/commit/06be6178504c352b6d85d63031f4c687ec468a6c). This is a text-only study of Qwen2.5-0.5B base, not a waveform test. The V39 representation was not altered or rerun, and cold B files contain no training or held continuous evidence.

The frozen, unconstrained native model had 64 independent fresh held recipe roots, 4 layouts × 2 wordings × 10 queries/continuations = 5,120 actual outputs. The two true and two absent queries use the same shape/length/slot; six uniformly generated letters per original code and one changed letter for each corresponding near-match foil. Record-order swap leaves truth invariant, and moves change only one position. 80 roots total across two dev splits and one held split, zero repeated codes or recipes. Same-fork correction appends a raw third row for the previously absent exact code and repeats the same user query with a fixed revised-answer cue; no standard answer is written into history.

| Native held task | True queries | Absent queries or prior | Result |
| --- | ---: | ---: | --- |
| A1 exact membership |1024 YES/1024|1024 YES/1024|all YES; zero NO|
| A2 present+slot or absent+NONE |1024 invalid/1024|1024 invalid/1024|zero structural tuples|
| A3 add exact previously absent row |1024 later YES/1024|1024 earlier YES/1024|zero correct natural NO→YES; correct-prior eligible count zero|

Official **NO_GO**, 0/64 strict, exact pointwise 95% interval [0,5.6009%] under a within-cell binomial reference, 1024 valid false admissions in A1 over all 64 mothers. A2's zero legal false admits means invalid output, not correct rejection. A3's endpoint-only success cannot show an update; the observed-correct-prior conditional statistic is undefined, not zero accuracy. All 96 failing semantic atom cells (out of 112), truth matrices and paired checks are included; no paired row increases the independent denominator. Counterexample: S F K X W C is present at R09, S F K X W A is absent; the model answers YES to both. After appending the absent code at R23 and repeating its query, it stays YES.

One predeclared cue was triggered by malformed A2 development outputs (mostly YES rather than a tuple). Both eight-mother dev splits had 384/640 legal outputs; no further repair or alternative held run. An earlier dev-only 8-mother batching attempt was externally SIGKILLed after 43.759 s, with zero prediction bytes/seals; reason not proven. A pre-outcome resource-only correction to two mothers per batch preserves all tasks, data rules, model, targets, grammar, commitments and cutoffs. The corrected dev, repair dev and held times were 187.232 s, 226.099 s and 1782.196 s. Total with failed attempt and guard check: 2239.408 seconds, 3 CPU cores/numerical threads, held peak 3,292,553,216 bytes, no GPU/CU/fees or training.

The result stops this frozen base/prompt/code-matching route and B. It does not establish a general lack of language or waveform understanding, a standalone revision-state failure, or a failure of the continuous connector. Only NO→YES trajectories were prespecified; a second-turn-YES shortcut is not ruled out by this design alone. V41 changed code structure as well as wording from V40; there is no single-factor effect from the across-round comparison.

## Offline replay
    sha256sum -c SHA256SUMS
    tar -xJf v41-execution.tar.xz
    cd v41-execution
    sha256sum -c SHA256SUMS
    sha256sum -c A-INDEPENDENT-BATCH2-FINAL.sha256
    cmp A-ROOT-AUDIT.json A-INDEPENDENT-AUDIT.json
    python3 -B test_audit41.py
    python3 -B test_audit41_semantic.py
    python3 -B replay41.py

Full synthetic mother truth and raw native output/token receipts are provided; no weights, raw I/Q, projection tensors, KV, hidden states, launch files, private seed values, or credentials. A private task-scope document is represented by a pinned digest in the production lock; scientific and replay rules are specified in ROOT-GATES.md, A-DESIGN.md and the code. The offline scorer opens no model.

