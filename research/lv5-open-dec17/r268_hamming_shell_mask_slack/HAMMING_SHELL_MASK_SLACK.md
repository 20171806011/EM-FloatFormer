# Full constant-weight fibers pay logarithmic random-mask slack

Condition on a single permissible archive message and preview. Relative to its fixed center the n-bit posterior is uniform on the entire Hamming shell of weight w, with q=w/n bounded between ε and 1−ε. Each coordinate is selected for a resend mask S independently with fixed probability α∈(0,1). Define F=E H(P_S)−α H(P^n). Then
  F=(α/2) log2 n + O_(ε,α)(1).
This is the unnormalized mask contribution of a single full shell, not a claim that a uniform source partitions into such shells or that an actual rate-distortion fiber is one.

For a k-subset, view P_S as sampling without replacement. It has marginals Bernoulli(q); its entropy is k h2(q) minus D_k, the KL to iid Bernoulli(q) in bits. After i draws with W_i ones, the next conditional parameter q_i=(w−W_i)/(n−i) has mean q and variance i q(1−q)/[(n−1)(n−i)] by the hypergeometric variance. Bound the Bernoulli KL contribution by χ²/ln 2, then chain-rule sum to get D_k≤Σ_(i<k) i/(n−i)/[(n−1)ln 2]. For fixed β<1 this is uniformly bounded for k≤βn. Choose β>α; the binomial tail above βn is exponentially unlikely, and D_k≤n everywhere. Thus E D_|S|=O_α(1). Meanwhile H(P^n)=log2 C(n,w)=n h2(q)−(1/2)log2 n+O_ε(1) by Stirling, giving the formula. On the degenerate α=1 boundary the slack instead vanishes (all coordinates re-read), so no such uniform limit is claimed.

R267's separate archive entropy shortfall remains in addition when computing actual total cost. No general lower over arbitrary fibers, actual heat, or real model. The replay computes each projected pattern probability C(n−k,w−j)/C(n,w), its multiplicity C(k,j), and averages exact combinatorial counts with floating entropy evaluation.
