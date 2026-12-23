# R95 — Exact incompatibility of two independently optimal archives for retargeted tasks

**Model.** Three independent fair binary data banks form X∈{0,1}³. A public early cue W is a uniformly random two-coordinate subset, independent of X. First read X and W and irreversibly compress into one of four labels (C=2 bits). No other persistent payload remains. An independent service decision occurs afterwards:

* with probability α, keep the two-bit archive and ask a uniformly random coordinate of W (the anticipated task);
* otherwise, require immediate shrinkage to one bit, with only the existing label and W available to the remapper. Then ask a uniformly random coordinate of {1,2,3}, independent of W (a redesigned service).

The selector/retarget and queried coordinate are externally available; W is not exposed to the final decoder, though the lower bound even permits it there. Decoder is fixed for each width: a label represents a three-coordinate answer vector. No raw access, no implicit extra control read or orientation bit, and no help from the query before the applicable seal. The goal is probability of a correct requested bit, averaged over the stated distribution. The second branch actually changes the task distribution; it is not reinterpreting a Bayesian update as an increase in posterior support.

**Exact frontier.** If P_C and P_B denote branch accuracies, then
```
P_B ≤ min(3/4, 2/3+(2/3)(1−P_C)).
```
The two nondominated endpoint protocols realize (P_C,P_B)=(1,2/3) and (7/8,3/4). With an independently chosen selector applied consistently to encoder/remapper/decoder, their convex tradeoff is attainable; no shared seed is needed to attain either endpoint or any weighted optimum. In particular
```
max expected accuracy =
max{ α + (1−α)2/3, α·7/8 + (1−α)3/4 },
```
with a kink at α=2/5. The separate branch optima, 1 and 3/4, cannot be met by one causal recorder, even by nonlinear recompression.

## Proof: six demanded states on four labels

Fix W and all independent program coins; the same bounds hold after averaging. The one-bit dictionary has two complete answer vectors. If they differ in k≤2 coordinates, optimal raw-state encoding maximizes matching bits by choosing between these vectors; under iid fair data the expected advantage above 1/2 is (1/6) E|ε₁+⋯+ε_k| with independent fair signs, at most 1/6. Thus P_B≤2/3 even under full raw access, sufficient in that case. If they differ in three coordinates they are antipodal. XOR-canonicalize by one endpoint so they are 000 and 111, and write u for the raw nearest endpoint label (majority of the three canonical bits). Its expected raw score is 3/4. Choosing the opposite endpoint loses either 1/3 (non-unanimous input) or one (unanimous input).

Let z be the two canonical input bits on W. Among the eight equally likely raw inputs the demanded pair (z,u) takes **six** distinct values:
```
(00,0), (01,0), (01,1), (10,0), (10,1), (11,1).
```
Each C label delivers a pair of predicted bits on W in the retained branch and one remapped endpoint in the smaller branch; hence at most four demanded atoms can be represented with both answers correct. Across all eight inputs at least two atoms are missed on distinct inputs. Let E be the total number of wrong coordinate answers on W across these inputs, and L the sum of wrong B majority choices each weighted one or three according to lost accuracy. A missed atom contributes at least one to E+L. Thus E+L≥2, while P_C=1−E/16 and P_B=3/4−L/24. The bound follows. This argument also grants W to the decoder, arbitrary deterministic nonlinear remaps, and common or private independent randomization: condition on tapes, then average the two linear inequalities. Early and late branch labels cannot be made to depend on the finally sampled coordinate. The Hamming comparison applies to the branch's uniform coordinate weighting, not a per-input worst-case retrieval theorem.

## Achievability with one fixed code at each width

Use the even-parity four-word dictionary for C. Each pair projection hits the four possible two-bit values exactly once. Use {000,111} for B. Designate the first coordinate in W by the fixed order; the remapper sets the B endpoint label to that coordinate of the C codeword. The remapper needs W and no other side data.

* Encode C using the actual bits on W. The retained branch is perfect. In the rerouted branch the chosen endpoint matches the first W bit exactly and each other bit with probability one half, giving 2/3.
* Instead start with the actual two W bits and modify their first bit if it differs from the majority of the raw triple. The C label still comes from the same even-parity dictionary. There are two such raw triples per W; exactly one of two visible bits is then wrong, giving 7/8. The remapper returns the raw-majority endpoint using only C and W, so B achieves 3/4.

This makes the trade operational: both policies needed the same C and B payload caps, the same installed readouts, and no free correction flag, but they differ in what the initial encoder actually preserves.

## Related universal static-code obstruction

Independently of the reroute model, if the encoder can observe an arbitrary preferred-coordinate prior before encoding a raw triple, with one fixed two-word readout book the universally Bayes-optimal choice is antipodal. Necessity: point-mass priors on each coordinate force both bits in each projection. Sufficiency: for any weights, the uniform input's average score is 1/2 plus half the expected absolute weighted sum of independent fair signs in the differing coordinates. Adding an independent centered signed summand cannot reduce the expectation by conditional Jensen. For a four-word book that is optimal on *all pair-supported priors*, every pair projection must be full: pair-conditioned raw encoding can achieve perfect accuracy via one fixed parity book. A four-word set with all pair projections full is necessarily one parity plane: the third coordinate is a Boolean function of the first two whose two rows and two columns are permutations, hence XOR or its complement. Neither plane contains an antipodal pair. Therefore literal nesting of universally optimal static books fails. The staged theorem above is stronger than just this alphabet-containment point: it allows every possible law of recompression and still proves a concrete irreversible gap.

**Scope.** Geometry of joint conditional choices, not mutual information or counting label sizes alone, decides safety of adapting a representation. This is an exact finite Bayesian theorem for a specified reroute; no claim of arbitrary continual tasks, physics, or native-model performance. Proof is analytic and backed by exhaustive deterministic replay.
