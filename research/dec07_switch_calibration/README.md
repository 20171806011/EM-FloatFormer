# M7 / Q8–Q9: An observation can choose the next read without predicting the answer
     
**Result.** In a two-read binary model, a first observation with exactly 50% standalone accuracy can unlock a 25 percentage point improvement. An environment with the same complete unlabeled sensor distribution, all single-sensor labeled distributions, and even the same joint labeled distribution of the two candidate payloads can make the very same route *lose* 25 points. This is an exact finite witness, not measured on radio hardware.

## Model

Let $S,A,B,U$ be independent fair bits. The true target is $A$ or $B$, not a parity. With probability $|\lambda|$, use $S$ as the hidden selector (0 means $A$) if $\lambda\ge0$, and its complement if $\lambda<0$; otherwise use $U$. One may read any two of $S',A',B'$, where each primed value is a snapshot bit: $S$ is flipped with independent probability $q$, and each payload is flipped with independent probability $p$. Rates $p,q\in[0,1/2]$; $\lambda\in[-1,1]$. A repeat returns the same noisy snapshot, not a fresh independent sample. The reader has no other state about this episode; no encoder or cache is required. Fixed and adaptive rules both have a two-read budget. Accuracy is expected exact classification under the displayed source; there is no claim about worst-case per-source error.

## Exact optima and nonidentifiability

Write $c=3/4-p/2$ and $t=\lambda(1-2p)(1-2q)$. Then

- Best fixed accuracy: $c$.
- Best adaptive accuracy with a known law: $c+|t|/4$.
- Forward rule (read $S'$, then the indicated payload; return the payload): $c+t/4$. Backward rule: $c-t/4$.
- If only the sign of $\lambda$ is unknown and could be either sign, best worst-case accuracy is exactly $c$, even allowing private randomness.

For $p=q=0$:

| Selector law | Best fixed | Best adaptive knowing law | Reuse forward rule |
|---|---:|---:|---:|
| Follows switch | 75% | 100% | 100% |
| Independent hidden selector | 75% | 75% | 75% |
| Reverses switch | 75% | 100% | 50% |

At common $p,q$, all three laws have identical $(S',A',B')$, every labeled singleton $(S',Y),(A',Y),(B',Y)$, and the complete $(A',B',Y)$ table. In particular, arbitrarily many unlabeled records or separately labeled individual sensors do not resolve routing. The restrictions are important: labeled pairs including $S'$ *can* distinguish the laws, and no claim is made about calibration with all two-action transcripts.

## Proof and the smallest calibration in this example

Given the observed triple, the true selector follows $S'$ with probability $(1+\lambda(1-2q))/2$. This follows by Bayes' rule for the symmetric switch channel; posterior switch errors are independent of the payload errors. Thus take a mixture of a positively routed (or negatively routed) world with weight $u=|t|$, a blind world with weight $v=(1-2p)-u$, and a fair independent target with weight $w=2p$. Indeed the conditional target equals the selected observed payload except for probability $p$, which also equals replacing that payload by an independent fair bit with probability $2p$. All worlds have uniformly distributed observed triples. In the blind world there is an independent fair payload selector.

Each world can be enumerated with 16 uniform rows $(S',A',B',U)$. A deterministic adaptive rule is one of $3^3 2^4=432$: first sensor, second sensor at each first outcome, four final labels. First/second repetitions, early stopping and unused information can be represented. Randomized rule scores are convex averages. In the routed world, no fixed rule scores more than 12/16 (including those reading both payloads); the correctly oriented route attains 16/16. In the blind world any rule scores at most 12/16, and in the coin world exactly 8/16. Always returning $A'$ attains all fixed bounds, and the correctly oriented route attains all adaptive bounds. Hence the weighted maxima give $c$ and $c+u/4$. The mirrored pair averages to the blind law, so no rule can score more than $c$ on both signs; always returning $A'$ attains it.

A labeled, time-aligned $(S',A',Y)$ table is sufficient; observing $B'$ in those episodes is unnecessary. Define $m_s=P(A'=Y\mid S'=s)$. The same weighted worlds give $m_0=c+t/4$ and $m_1=c-t/4$. Thus the sign of $m_0-m_1$ chooses route direction and half its absolute value equals gain, exactly in this model. Among coordinate subsets, no strict subset of $(S',A',Y)$ identifies it because all the relevant pairs are invariant. This is a population identity, not a finite-sample guarantee. A prospective RF test would pair a context read and one candidate read with independently adjudicated ground truth from the **same** episode, then test chosen vs fixed routes on held-out acquisition groups; separate averages or a retrospectively chosen split would not be the same test.

## Reproduce / scope

```sh
# Lean 4.19.0, commit 6caaee842e94. No Mathlib dependency.
lean --trust=0 -DwarningAsError=true Routing.lean
python3 audit.py
```

Lean checks the 432-policy finite certificate, coverage of the policy datatype, labeled calibration tables, score witnesses, and integer mixture inequalities. See `lean-axioms.txt` for all `#print axioms` outputs. The probabilistic substitution from symmetric channels to mixture weights, normalization to real probabilities, and randomized-rule interpretation are proved in prose, not formalized. The separate exact rational Python audit enumerates the *underlying noisy latent model*, not the mixture certificate, and checks 80 combinations including mirrored orientations and complete loss of switch or payload reliability. No real data, RF hardware, compute/energy advantage, or statistical transfer claim.

**Context.** This is a diagnostic specialization of the project's [M7 finite-calibration question](https://github.com/20171806011/EM-FloatFormer/blob/0e42dfb208d572ac2867ffe05b7ccb932d45dd43/research/dec02_m7_math/README.md). Joint information not reducible to single-source information is a known phenomenon (see [Williams & Beer](https://arxiv.org/abs/1004.2515)); conditional marginal utility is central to [Golovin & Krause](https://arxiv.org/abs/1003.3967). No priority claim is made for the switch construction or for the general phenomenon.
