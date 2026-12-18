# Selecting a destructive diagnostic from the archive does not improve the two-action asymptotic envelope

Use R237's two-world setup. The writer seals B bits for n independent fair signs before a uniform late coordinate arrives. From the message, before the late coordinate, choose D (exact world, permanently deletes a fixed subset E of k coordinates) or N (BSC(p) report of independent world, preserves all). Then make one paid target-channel read. Hits return the exact surviving sign; misses/erased coordinates visibly return NULL. No independent payload header, rewind, or average message-length allowance. Error is pooled final bit error.

Define d(r)=h2^{-1}(max(1−r,0)) on inverse branch [0,1/2], with entropy base 2. For k/n→δ∈(0,1), B/n→R∈[0,1] and fixed 0<p<1/2, asymptotic optimal loss is exactly min{δ d(R/δ), p d(R)} even when diagnostic is selected from the archive. Fixed D or N upper achievability is classical Bernoulli Hamming fixed-length rate distortion: protect the k erased bits for D or all n for N. At rates on the endpoints use continuity or trivial codes. This is offline coding, not achievability under separately capped causal working memory.

## Converse for biased selected fibers
For an action a of probability π_a>0, let Z be its relevant payload, length m=k for D, n for N. Originally Z is uniform but after action selection it need not be. Its conditional point masses are bounded by 2^(−m)/π_a and hence H(Z|A=a)≥m−log2(1/π_a). The hard message cap gives H(M|A=a)≤B. The mean marginal MAP fallback error on relevant bits is e_a; binary Fano, subadditivity and concavity give m h2(e_a)≥H(Z|M,A=a)≥m−B−log2(1/π_a). D's multiplier on fallback is k/n, and N's is p, because the world and reference noise are independent of archive/payload given even a selected message, and a hit reveals exactly its target. Thus with π=Pr(D):
  risk ≥ π (k/n) d((B+log2(1/π))/k)
       + (1−π) p d((B+log2(1/(1−π)))/n).
Terms of zero branch probability are set to zero. Minimizing this one-parameter bound over π yields a valid finite lower bound, not a claim of finite equality. Any externally supplied independent seed can be fixed and the uniform lower bound averaged afterward. Using private randomness to choose a branch from M does not create a separate payload header.

Along any sequence, pass to a subsequence with π convergent; a branch with positive limiting weight has log2(1/π_a)/n→0, and a branch with vanishing weight cannot contribute an order-one reduction. Thus any limit inferior is bounded by the convex combination from below, hence by the minimum fixed-action cost from below. The argument also applies to a minimizing sequence of weights, so convergence of the lower bound is uniform in the required sense. It yields equality of leading constants, not absence of any finite-length advantage.

The information loss from conditioning on selection is necessary. E.g. for two erased target bits, select D only if they are both zero: event probability 1/4 and both entropy bits are lost on that branch. The worked fixture n4,k2,p1/3 has one-bit adaptive and fixed-N risk 5/48, fixed-D 1/8. This is not a claim that arbitrary action menus, variable-length messages or later query-aware routing obey this same theorem. No physical result or model run.

Replay with python3 audit.py | cmp - audit.json.
