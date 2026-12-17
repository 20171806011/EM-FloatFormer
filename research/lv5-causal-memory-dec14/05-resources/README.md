# One question, many chances to look again

**How much of an old record may be discarded if a controller can remeasure it before learning the question?** A fixed detector can re-read binary linear combinations with strictly positive noise. After all acquisitions, it must answer one arbitrary binary parity of the original record. It may use any nonlinear old cache and a finite stage label that changes after each response. This is a resource tradeoff over *all* controllers, not compilation of a prescribed behavior.

**A single schedule selector can save a positive fraction of the record.** Four slots are available per two-bit cell. A cue identifies a useful pair, the other two slots are noise. There are only three nonzero binary directions. Every preset choice duplicates at least one possible useful pair. Two preset schedules, with one bit choosing between them after the cue, can separate every pair. The cue itself is available to both final decoders. For crossover $1/256$ and worst late error $1/64$, a single cell needs **one old bit with a preset and none with feedback**, with the same four reads. An exact check includes every preset, every cue, and every noisy output of both witnesses.

For many independent cells with $d$ old bits each, pair cues define a weighted graph on the slots. With $L$ programs selectable after a cue, the exact **leading** excess old bits per cell over unrestricted feedback equal
$$
[1-h_2(2p(1-p))]\ \omega_{(2^d-1)^L},
$$
where $\omega_K$ is the smallest total weight of edges assigned equal endpoint colors in a $K$-coloring. The excess vanishes exactly when $\chi(G)\le(2^d-1)^L$. The selector is a control restriction, not all temporary storage. The pair law also determines the square-root correction to within logarithmic cost. The underlying proof gives matching leading rates for general useful subsets and explicit read budgets, plus one streaming implementation attaining all trial-boundary rates to leading order.

**Sometimes an extra sensor cannot pay for the missing bit.** For overlapping linear probe banks and correlated disturbances, a finite two-sided bound uses a minimum over cuts of the observed rank plus the remaining tape length minus its conditional surprise. Breaking the common origin of a noise-only reference changes one exact four-bit example from zero to four necessary old bits, despite identical separate readings. With independent noise, the witness also distinguishes a rank ceiling from a locality constraint. At 1,024 old bits, 2,048 reads, crossover $1/10$ and error $1/8$, the dense bank admits a zero-old-bit code, while adaptively chosen individual coordinates require at least 18. This is an exact bound on existence, not an implementation benchmark.

**What to measure:** keep the raw cue for decoding, but randomize which episode's cue selects a schedule. Record whether both useful slots receive independent rows. Separately scramble reference provenance while preserving one-channel marginals. These controls distinguish steering, rank and shared noise.

- [Model, proofs, finite formulas, scope and references](PROOFS.md)
- [Exact CPU transcript](evidence/rational.txt)
- [Lean kernel transcript, including named axiom reports](evidence/kernel.txt)

The proofs combine **51 Lean statements in 7 source modules**, exact finite CPU checks and **written** arguments. The physical likelihood constructions, probabilistic and asymptotic assembly are not end-to-end formalized; see the scope section in the proof. No GPU, private data, timing experiment or priority claim is involved.

## Reproduction

Run from this directory with a recent Python 3 (standard library only, e.g. 3.11):

~~~sh
sha256sum -c SHA256SUMS
python3 -B audit.py
~~~

For the kernel replay put the pinned Lean 4.36.0 Linux binaries on PATH and set MATHLIB_ROOT to the corresponding prebuilt Mathlib tree (metadata and binary digests in [toolchain-lock.json](toolchain-lock.json)). Run:

~~~sh
MATHLIB_ROOT=/path/to/mathlib python3 -B verify.py
~~~

The replay checks the CPU transcript bytewise, creates a new empty build directory, invokes Lean with trust level zero and warnings as errors, runs leanchecker per module, inspects all named theorem axioms, and performs a final fresh checker pass. No downloads occur.

