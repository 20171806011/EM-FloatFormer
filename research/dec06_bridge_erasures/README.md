# When two missing readings break constant-size observation memory

A [common phase offset](../dec06_gauge_bridge/README.md) need not cost any extra memory in the late-read bridge. Here a different impairment causes a qualitative change: losing **one** marked coordinate can be handled with constant-size memory, but losing **two** can force memory to grow logarithmically with the bank length, even with unrestricted encoders and message-dependent routing.

## Model and results

The pre-query encoder sees arbitrary binary banks X,Y of length n≥2 and writes b fixed bits. The late questions are X₀ XOR Yⱼ or Xⱼ XOR Y₀, for j=1,…,n−1. After seeing the question and message, the decoder chooses exactly one bank to read. It receives the original values except for up to e arbitrary erased coordinates of that bank, with erasure locations explicitly marked. It must answer correctly for every state, query and erasure pattern. There is no further read or common shift in this model.

| Maximum erasures | Cache when reading after the question | Cache when choosing the bank before the question |
|---|---|---|
| 0 | exactly 1 bit | exactly n bits |
| 1 | at most 3 bits, at least 1 | n to n+1 bits |
| 2 | at least ceil(log₂ n), at most 1+2ceil(log₂(n+1)) bits | n to n+ceil(log₂(n+1)) bits |

Thus the late cache goes from Θ(1) to Θ(log n) between the one- and two-erasure budgets, while the early cache remains Θ(n). The exact optimum at one erasure and the leading constant at two erasures are not claimed. Two is a worst-case guarantee, not an average erasure rate.

### Upper bounds

Start with the one bridge bit X₀ XOR Y₀. For one erasure, additionally store the parity of each bank. Read Y for a question about its leaf and X for a question about an X leaf. Use that bank's parity to reconstruct its one missing bit (including a missing anchor), then answer using the bridge.

For two erasures, give the n coordinates distinct nonzero binary columns of length m=ceil(log₂(n+1)). Store the syndrome of each bank: the XOR of the columns whose original value is one. Subtract (XOR away) the contribution of the visible coordinates. Each one-column residual identifies one missing bit; for two specified columns a and b, the possibilities 0,a,b,a XOR b are distinct because a,b are nonzero and different. Complete the bank and apply the same bridge. This adds 2m bits. This parity-check technique is classical; see [Hamming's 1950 paper](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x). For early choice, store every bit of the unread bank and the one required parity or syndrome of the read bank. The early lower bound already holds without erasures, even if the early choice varies across message cells, by the [clean bridge theorem](../dec06_postquery_bridge/README.md).

### Two-erasure lower bound: rerouting cannot avoid packing

Fix any nonempty cache cell and any full value of X and value of Y₀ in that cell. Examine just the n−1 questions X₀ XOR Yⱼ. Let d of these questions route to X in this cell, and t=n−1−d route to Y. Routing is already fixed by the message and each question, before erasures are exposed.

* The d diverted Y leaves are constant within the fixed-X, fixed-Y₀ fiber: reading X without erasures produces the same transcript, so X₀ XOR Yⱼ cannot change.
* The remaining t leaf values form a binary code of minimum distance at least 3. If two distinct patterns differed at only one or two positions, erase exactly those positions. With both Y₀ and the diverted leaves equal, both Y transcripts would be identical. Asking about any differing leaf would still route to Y and require different answers, a contradiction.

In a t-dimensional binary cube, the radius-one balls of these patterns are disjoint and each has t+1 points. Therefore this fiber contains at most 2^t/(t+1) patterns. Since 2^d(t+1)≥d+t+1=n, its size is at most 2^(n−1)/n. There are at most 2^(n+1) choices for the conditioned X and Y₀, so every cache cell has size at most 2^(2n)/n. There are 2^(2n) possible source states, forcing at least n messages. The argument permits arbitrary nonlinear encoders and different routing choices for each cache message. In particular, the failure of constant memory is not an artifact of choosing the symmetric bridge decoder.

### Scope

Both policies read one marked n-coordinate bank under the same erasure budget. The result does not model undetected bit errors, uncertain erasure flags, noisy initial encoding, phase drift combined with erasures, or RF hardware; it does not establish a system power saving. As a test for real measurements, the relevant distinction is whether unreliable coordinates are identifiable *before* decoding: a marked missing tone is not the same thing as a wrong but apparently valid one.

## Verification

Run `LEAN=/path/to/lean ./reproduce.sh`. Lean 4.19.0 ran with `--trust=0 -DwarningAsError=true`. The audited declarations cover XOR recovery, identical observations under erasures, forced leaf agreement, the two-coordinate conflict from overlapping radius-one balls, the diverted-leaf inequality, and uniqueness of four residual syndromes for arbitrary-width distinct nonzero columns. The full finite packing/counting proof remains written. Python uses exact integer arithmetic and enumerates all erasure patterns and both query types on all binary states for n=2,…,5; for n=7,8,17,33 it uses seeded source states with all erasure patterns. It separately enumerates small radius-one packings and checks the diverted-leaf bound. Exact counts and axiom output are in verification.txt.
