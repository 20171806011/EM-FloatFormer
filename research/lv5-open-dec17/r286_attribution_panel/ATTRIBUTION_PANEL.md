# R286 — Split address repair from reader replacement

This is a synthetic causal fixture, not RF or a host run. Independent fair signs X,U,V may be encoded as three complex slots with real centers ±1 and independent bounded complex radius 1/4 dither; real sign exactly recovers each source bit. Freeze two bits. The scorer keeps X XOR R, with authenticated same-root reference R; experimental readers never see the scorer target. An independent wrong-root R' has the same marginal.

World layout: archive (U,X), wrong registry 0, native reader honors the requested address. World reader: same archive, correct registry 1, native reader ignores it and uses slot 0. World erased: archive (U,V), registry 0, native reader honors it. Every native baseline is U XOR R. Even same-root privileged exact reads of X in the first two worlds do not distinguish an ignored registry from a mistaken registry if its contents are not observable.

Hold frozen content fixed. Address-only intervention supplies slot 1 to the native path; its slot pointer can be preset or calibrated on separate known test patterns, not inferred from production labels. A pointer in the erased world does not certify it contains X. Reader-only intervention installs a reader honoring the old registry; it cannot scan or route anew.

| World | Raw | Native | Address only | Reader only | Slot 1 with R' |
|---|---:|---:|---:|---:|---:|
| layout | 32 | 16 | 32 | 16 | 16 |
| reader | 32 | 16 | 16 | 32 | 16 |
| erased | 32 | 16 | 16 | 16 | 16 |

In the erased world even an unrestricted archive reader, given all archive bits and R, cannot exceed chance by independence. The two binary interventions identify these three pure alternatives; each alone yields only two signatures. This is not identifiability for mixtures, unknown loss modes, adaptive leakage, or arbitrary internals; two negative repairs are not an empirical loss certificate. For physical application compare same-root raw and frozen paths without cross-contaminating lineage, and independently certify the interventions. These 32 atoms are exhaustive finite assignments, not physical trials. Lean checks exactly the logical scoreboard below, not hardware or a general causal model.
