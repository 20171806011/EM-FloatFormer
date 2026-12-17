# The form of a late correction changes the exact cache cost

Suppose 32 candidate windows each have a quantized 8-bit score. Later, exactly one candidate receives new evidence. If that evidence says **replace the old score with this absolute value**, 25 cached bits suffice and are necessary in the model below. If it says **add this increment to the old score**, the exact requirement is **253 bits**. If the encoder must handle either semantics and learns which only afterward, all 256 bits are necessary. Nothing about the observed number of new scalars changed. What changes is whether interpreting the new scalar still depends on a score that was not retained.

This extends the distinction in [late evidence retraction](https://github.com/20171806011/EM-FloatFormer/blob/80d26c8d089e0d733d180d336859ee682dd6d063/research/dec09_late_evidence_retraction/README.md), which asked only which currently ranked candidate to exclude. These are exact finite interface results, not measurements of receiver performance.

## Contract and theorem

The encoder sees an arbitrary integer vector x in {0,…,B}^m, with m≥2 and B≥0. It sends one deterministic fixed-length cache word before learning the query. The late query gives an index j and an integer scalar t in [−B−1,B+1]. In the **replacement** protocol the modified score is t; in the **additive** protocol it is x_j+t. Other coordinates are unmodified. No clipping or rereading. The required response is the precise winning index, with ties assigned to the smaller index, for **every** query and **every** old vector. There is no extra hint about original ranks. Thus both protocols have the same output, input domain, query alphabets and number of scalars, but the operational meaning and resulting score range of the scalar differ. The scalar is supplied to the decoder for free in both.

If N is the number of distinct response functions over legal queries, the optimum is ceil(log₂N) bits: the encoder may enumerate equivalence classes, and distinct functions cannot share a message. We compute

| Protocol | Complete query-relevant statistic | Exact N |
|---|---|---:|
| Absolute replacement | The top two indices **and** their scores, ordered by the tie rule | 1+mB+C(m,2)B² |
| Additive change | The full vector minus its minimum | (B+1)^m−B^m |

The bit counts in the headline allow a class index, not only a simple field-wise struct. The argument also disallows merging distinct functions under zero-error randomized decoding.

## Proof: absolute replacement

For index j, take t=−B−1. The answer is the best unmodified index u_j. As t rises, the answer is either u_j or j; the first t returning j is exactly x_{u_j}+1[j>u_j], and it is in the allowed interval. Thus the complete response function recovers (u_j,x_{u_j}) for each j. The union of these pairs is precisely the top two ranked old entries, including the m=2 case. Conversely the leader against j is the first ranked entry unless j is that entry, in which case it is the second. These entries suffice.

If the second score is zero but the first is positive, choosing the first index and its score gives mB possibilities; all remaining scores are zero so their leader is fixed. If both scores are zero there is one possibility. With second score positive, a strict difference allows C(B,2) choices of two scores and m(m−1) ordered index pairs. A tie gives B choices of common positive score and C(m,2) index pairs, since tie order is fixed. All these cases are realizable by setting other scores to zero. Adding them gives 1+mB+C(m,2)B², also valid when B=0.

## Proof: additive change

Putting t=0 recovers the old winner w. For each i≠w, the best competitor when i is queried is still w. The first integer increase that makes i win is x_w−x_i+1[i>w]. This threshold is within [0,B+1]; the query signature recovers it and therefore every coordinate's difference from x_w. Equivalently it recovers x minus its minimum. Conversely adding a constant to all old scores adds the same constant to all scores after a relative change, so that statistic suffices. All normalized vectors have minimum 0 and entries in {0,…,B}, and every such vector is itself an allowed old vector. Subtract those with all coordinates positive from the total to get (B+1)^m−B^m.

## Corollary: if the operation type is also revealed late

The relative vector and the old absolute maximum jointly determine the original vector. The relative data are recovered from additive queries; the absolute maximum is recovered from replacement queries. Thus the combined query signature identifies every old score, and there are exactly (B+1)^m classes. The old 32-byte score array is exactly optimal at this parameter point. The late query still modifies one coordinate and returns only the winner.

## Scientific consequence and scope

A “fresh value” and a “correction to a stored value” are not interchangeable interfaces. In this model the replacement itself supplies the missing number, while a variable increment makes it possible to ask indirectly about every old score through the crossing threshold. This is not evidence that every real calibration requires near-full memory: hard clipping, restricted increment magnitudes, known correlation, losing candidates rarely being queried, selective abstention and small regret in place of an exact winner all change the problem. A meaningful next empirical test would compare those two calibration message semantics at fixed physical and readout budgets, and report coverage/margins, not just bit totals from this worst-case model.

## Verify

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ScoreUpdate.lean | cmp - lean-axioms.txt
```

Python checks exact complete signatures for 26,199 score vectors across 25 parameter settings, in both directions (same statistic iff same signature), and all combined signatures. Lean 4.19 checks nine statements covering integer tie/threshold equivalence, extracting the two types of thresholds, shift invariance, reconstruction from a relative vector and absolute anchor, and the exact example bit inequalities. The classification of signatures, counting and optimal-code argument are written proofs; the complete communication theorem is not formalized in Lean. No model inference, real-signal experiment, expenditure, or novelty priority is claimed.
