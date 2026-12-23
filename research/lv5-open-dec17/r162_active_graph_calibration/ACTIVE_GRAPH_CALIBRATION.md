# Qualifying a compressed task graph: one-bit confirmations versus aligned labels (R162)

A sequence of carefully chosen confirmation requests is not necessarily an efficient source of usable knowledge. This family gives a matching test-count separation that remains if the agent only wants a small deployable archive and does not need to name the true mechanism.

## Contract

The hidden object is an arbitrary fixed linear map A:F₂^r→F₂^c. A production task names a pair (x,z) in its graph G_A={(x,Ax)}; the whole pair is visible late, not before sealing. The independent uniformly fair raw record is X plus U∈F₂^(r+c), and the exact answer is X XOR (x,z)·U. The payload seal has B binary cells, and the late decoder may adaptively read ≤q single cells. Qualification precedes access to the production record; installed matrices, address plans, clocks and receipts carry no production payload. Certification must allow all future x for every A consistent with the trusted transcript, with zero answer error. Unknown support is pending, not a failed decoder or a free guess.

Compare these trusted qualification interfaces:

1. A paid **chosen membership** call sends named x,y and returns one bit [Ax=y], no other feedback, no data-dependent cost. Every call costs one attempt (addresses have r+c bits). Repeating the same call under fixed A reports the same fact. There is no ordinary production-log shortcut: if logs include actual aligned pairs they are the third interface and must be separately counted.
2. A paid **chosen aligned label** call sends x and returns the full c-bit Ax as independently trusted metadata. Same source must be held fixed throughout. One such call is stronger than one binary confirmation; state its address, response and actual access contract rather than equating them per bit.
3. A paid passive aligned sample supplies x uniform on F₂^r and its full Ax. It has higher response volume than a chosen vector call (x is returned too). Duplicate x are possible and charged. Rank readiness has the exact R161 product; learned support is not a free true label for the next deployment root.

## Main lower and matching order

For any adaptive deterministic T-call membership policy, along each run mark each YES whose x is outside the span of previously marked YES inputs. There are at most r marks. The entire run can be recovered by replaying the policy from just the timestamps of those marks: at an in-span x, its image is determined by earlier marked pairs; at an out-of-span x, reply YES exactly at a marked timestamp. Thus the number of distinct terminal transcripts is at most D(T,r)=Σ_{j≤min(T,r)}binom(T,j). If the agent can stop early, replay the same stopping rule (or pad with known dummy probes), so distinct stopping lengths do not covertly increase the count. Replies whose x lies in the span do not carry extra branching evidence, even if the oracle is queried on another target value at that x. This argument gives all nonlinear, adaptive policies a common combinatorial upper, not just basis-by-basis search.

At any accepted transcript let K be its set of remaining maps and M the size of the union of their task graphs. Fix the installed codec on that transcript. All M Walsh characters must be achievable by its depth-q decoders. The degree argument from R160 puts them in the real span of square-free products of B cell signs of degree at most q, so M≤D(B,q), even for nonlinear encoders and adaptive paid reads.

For nonzero x, let s_x=|{Ax:A in K}|; then M=1+Σ_x≠0 s_x. For any ordered independent basis, its image tuple identifies a map, so |K|≤the product of the corresponding s_x. A uniformly sampled ordered basis has each component uniform nonzero. Taking the geometric mean of the products and applying Jensen's inequality to log gives:
\[
 |K|\;\le\;\left(\frac{M-1}{2^r-1}\right)^r .
\]
Combining with the transcript count yields the simultaneous certificate condition
\[
 2^{cr}\;\le\;D(T,r)\left(\frac{D(B,q)-1}{2^r-1}\right)^r .
\]
For a randomized policy which may abstain but never issues a false exact certificate, multiply the left hand side by its certified acceptance probability under uniform A. Indeed every fixed tape certifies at most the right hand side distinct maps, then average tapes. A hard worst-case acceptance guarantee implies this uniform acceptance bound as well. No argument allows randomly issuing uncaught erroneous proofs or using random tapes as an extra payload channel.

Once the graph is known, reduce to W=U_x+AᵀU_z and use the R160 split tables with the X mask, in r coordinates. At fixed q, the known-graph width is order 2^(r/q) for growing r, so D(B,q)/(2^r−1)=O_q(1) for any fixed multiple of that width. For T≥r, D(T,r)≤(eT/r)^r. If T<r then D(T,r)=2^T and even this cannot carry more than one marked-event bit per call. In the scaling separation with c sufficiently large relative to the allowed constant in B, T≥r follows and T=Ω_q(r·2^c); the finite inequality above, not the fixed-q asymptotics, applies when q, widths or margins vary. Thus the price persists even without exact model identification: any service at the known-graph width order has the same exponential gap as learning A itself.

Matching membership achievability: for each of r basis inputs test all but the last of the 2^c possible outputs until positive, or infer the sole remaining candidate after trusted misses. Then install the exact same graph codec as the aligned interfaces. This takes at most r(2^c−1) one-bit calls. Chosen full-vector exposure needs exactly r calls: rank completion attains it, and fewer cannot distinguish two linear maps that agree on the sampled span; for this claim the target is exact identification, not merely a larger common archive. Passive aligned labels certify in r+log₂(1/δ) to within additive constants with probability 1−δ, under the stated uniform/stable experiment. A transient r+c-bit request vector, an installed cr-bit map, raw/block buffers and an execution plan are additional separately counted costs. After qualification no extra membership calls are needed during ordinary production under a validated stable law.

## Finite example and falsifier

At r=3,c=6,q=2, six durable bits are enough for the known graph (split table lengths 2 and 4). Here D(B,q)=22, and the prior number of maps is 2^18. The union certificate allows at most (21/7)^3=27 maps per accepted leaf; thus D(T,3)≥ceil(2^18/27) forces T≥39. Chosen aligned vectors use 3 calls; membership-only exact basis scanning uses at most 189. These are certified bounds, not a measured optimal finite threshold.

If the law resets after qualification to a fresh uniform map independently per deployment root, all earlier logs in either experiment can be identical. A separately trusted held-out vector at any predeclared **nonzero** x agrees with the qualified prediction with probability 2^(-c), so J independent qualifying holdouts all passing occurs with exactly 2^(-cJ) under that reset law and probability one under a stable exact model. x=0 is non-diagnostic, and repeats inside one latched context are not independent resets. Confirmation alone given the candidate value supplies one agreement bit for this holdout if genuinely trusted; it still cannot substitute for multi-bit exposure in the identification frontier. This does not certify unknown drift at other times or label provenance by consensus. The specified oracle and test outputs are purely synthetic; no signal capture, model or device was examined.

Replay: python3 audit.py | cmp - audit.json. The small audit independently checks the graph-union geometry on every nonempty subset of two-by-two maps, adaptive mark reconstruction on explicit policy traces and exact finite bounds. The proof, not those finite sweeps, gives the general bound and matching order in the stated regime.
