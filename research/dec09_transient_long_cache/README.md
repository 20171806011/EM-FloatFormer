# Q5: one weak event and one long relation can cost 3 bits together, or 6

A short physical disturbance can either be the cause of a later persistent change, or occur alongside an unrelated change. That difference can determine whether one memory shares the two tasks, even when standalone validation on each task looks identical. A nine-window coherent pilot model gives exact **peak streaming memories** of 3 bits for a linked event and reset and 6 bits for independent event and reset. It also gives a sharp timing limit: a long-lag relative phase that crosses a reset need not identify **where** between its endpoints it occurred.

This is a synthetic exact model for the [Q5 short/long relation question](https://github.com/20171806011/EM-FloatFormer/blob/26174d029899674a6e0844bcbc3f8ab0b060073e/docs/OPEN_QUESTIONS.md), not a detector trained on radio, an analysis of a new capture, or a claim about a known waveform source.

## 1. Fixed stream, weak marker, and two different late queries

There are n windows numbered 0,…,n−1. The record is streamed once; its raw windows are not available after encoding. Each window has three orthogonal complex-baseband coefficients (real-valued in this example):

    d_t = 4 if t=0, else 0;                 uninformative loud component
    s_t = σ · (−1)^[t≥K],  σ∈{−1,+1};      coherent pilot, one half-turn at boundary K
    m_t = (1/8) · [t=J];                    brief weak marker in one window.

The two unknown boundaries J,K lie in {1,…,n−1}. The marker lasts **one window**, whereas the pilot keeps the changed sign after K. The global pilot sign σ is unknown but constant apart from this reset. Orthogonality makes the small marker distinguishable by exact channel-resolved measurement even though it is not the largest local energy event; bounded per-coefficient errors strictly below 1/16 on this illustrative scale preserve marker presence at the 1/16 threshold and pilot sign. The theorem is about retaining these resolved observables, not detecting an event buried beneath unspecified noise. A physical realization could use three measured modes, or three orthogonal components of a block.

After the last window, one query and its location are disclosed, and either type is allowed:

- **Short event:** did the marker occur at the late-specified boundary j?
- **Cross-window:** did two late-specified pilots at t and t+g have opposite phase, where the benchmark lag g is fixed with 1≤g<n, but t is not known at encoding?

There is no independent raw reread, fresh observation of a mode, or sample-dependent program after encoding. Output must be exact, or equivalent to choosing between two disjoint tolerance balls. If old phases moved for additional reasons, or the lag were not in the declared query menu, that would be a different task.

Two acquisition regimes are compared. In **linked**, the brief disturbance is also the pilot reset, K=J. In **independent**, the marker and the phase reset can occur at unrelated boundaries, and every pair (J,K) is possible. For evaluation of marginals one may draw the admissible boundaries uniformly and use the same independent uniform global sign. Both regimes then have identical distributions of the **entire short-event answer vector** and of the **entire relative-phase answer vector** separately, not just of per-task averages.

## 2. Closed timing formula for the long relation

Write m=n−g, the number of allowed phase edges. Global sign cancels, so the relation is positive exactly on edges crossing K:

    opposed(t,t+g) iff t<K≤t+g.

Thus K gives a run of ones in the length-m edge signature, with endpoints max(0,K−g) and min(K−1,m−1). Both ends are monotone in K. If g≥m, all boundaries m≤K≤g give the **same all-ones signature** (the plateau). Outside it, at least one run endpoint changes with K. If g<m, both endpoints cannot simultaneously saturate and every K has a distinct signature. The exact count is

    c(n,g) = min(n−1, 2(n−g)−1).

For n=9 and g=6, the boundaries collapse into the five ordered classes:

| Boundaries K | Phase answers at t=0,1,2 |
|---|---|
| 1 | 100 |
| 2 | 110 |
| 3,4,5,6 | 111 |
| 7 | 011 |
| 8 | 001 |

For long g, knowing the answers to **every** allowed lag-g relation leaves the reset's exact position unresolved on the plateau. Conversely a marker matched window does not in general determine the phase relation. Neither statement is attributable to representation resolution or number of rereads.

## 3. Sharp joint labels and a peak-memory streaming implementation

The event answers identify J exactly, hence need n−1 labels on their own. Long-relation answers identify only the run class, hence need c(n,g) labels. For deterministic exact coding (or zero-error randomization), two old states with different allowed answer vectors must receive different labels: the receiver can be asked a test separating them. Conversely an index into the distinct answer vectors suffices at the terminal boundary.

- **Linked:** the joint answer signature is determined by J, requiring exactly **n−1** labels.
- **Independent:** every marker label can meet every long class, requiring exactly **(n−1)c(n,g)** joint labels. Independence here means full Cartesian support of J,K, not just vanishing covariance.

These are exact terminal label counts. They imply minimum fixed-width terminal bits by ceiling of the binary logarithm; a terminal signature bound is not automatically a peak streaming construction. For the explicit **nine-window** case the following transducer attains its width at **every** step.

The window index t is supplied as public acquisition timing, not encoded as sample-dependent old memory. The current input and static class table are not persistent state.

1. **Marker register, 3 bits in either regime.** Initialize to code 0. Whenever the marker at time t is nonzero, overwrite the register with t−1; otherwise keep it. The overwrite does not ask “has an event already occurred?”. Code 0 can denote either pending or J=1, and this is harmless: no prefix query is allowed, exactly one marker is guaranteed, and a subsequent overwrite after J=1 is outside the valid support. Every terminal stream ends with its correct code. An absent event or prefix query would be a different contract. If public t is not available, a separate four-bit position counter suffices for this configured nine-window stream; its bits are not attributed to compressed sample content.
2. **Linked phase:** keep no extra state. At query time K=J determines the relation via the formula above. Minimum and peak old content are both **3 bits**.
3. **Independent phase tracker, 3 more bits.** At t=0 encode one of two pending values storing the initial pilot sign. On the first reversed sign, replace that value with the code of the lag-6 relation class of K=t, and keep it forever. This uses at most 2 pending plus 5 completed classes (7 states, fits three bits); it need not record the exact transient position inside the plateau. With the marker register the peak is **6 bits**. Terminal demand is 8×5=40 labels (more than 32), so 6 is optimal even against an encoder that sees the whole record at once.

For arbitrary n,g this simple tracker yields a peak upper bound of ceil(log2(n−1))+ceil(log2(c(n,g)+2)) bits in the independent regime, under public timing; we do not claim that generic upper bound is always peak-optimal. The exact **terminal** formula above applies for every n,g in this model. For n=9,g=6, both regime-specific peak capacities and both standalone task widths are closed: 3 vs 6 joint bits, with three bits sufficient separately for either family in either regime.

## 4. The strongest window does not preserve either phenomenon

Gross energy at t=0 is 16+1. Any other window has energy at most 1+(1/8)^2. The unique highest-energy window is always 0, with the same coordinates for all J,K at any fixed σ. Even storing that entire local waveform and its index cannot recover either changing terminal answer. This is an exact counterexample to *gross-energy* selection, not to a matched-marker detector.

Even a selector that always finds the correct **weak** marker window J cannot infer the independent long relation from just that window. With J=1, the two valid resets K=2 and K=8 have identical marker-window data for fixed σ, but lag-6 relation signatures 110 and 001. And keeping just the lag-6 phase signature cannot necessarily recover the marker even in the linked regime: K=J=3 and K=J=6 both give 111, but answer different local event queries.

A benchmark should therefore freeze one stream state and score both questions after revealing their locations, not choose a separate best record for each scoring column. Include the strong distractor, a coherent long relation whose endpoints are declared after encoding, and a matched change from a coupled to an independent event/reset support while preserving the two marginal validation distributions. Report marker location granularity, lag, peak retained state and whether a public clock is available. Standalone accuracy curves cannot tell whether the same old bits covered both tasks. This is distinct from the [lossless composition-depth address example](https://github.com/20171806011/EM-FloatFormer/blob/156c71281b224f34db5b11f3c042db8587864c13/research/dec09_composition_depth/README.md): no gain, permutation word, or changing terminal slot is applied to the old state. The count comes from temporal crossing geometry and the relation between two physical events.

## 5. Reproduction and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true TransientLong.lean | cmp - lean-axioms.txt

Lean 4.19 checked eleven declarations including the crossing interval and plateau equivalences, the exact pilot-sign relation, concrete 5/8/40 class counts, all prefixes of the finite register implementation, and strongest/marker-only/long-only witnesses. The general counting and operational lower bound are written proofs, not end-to-end Lean theorems. The independent exact checker simulates all 128 waveform states for the nine-window example and checks the marginal equality, register states and phase reset counts over 946 timing settings / 27,434 possible reset locations. No recordings, model calls, or GPU work were used.
