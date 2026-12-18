# Finite slack above exact reset optimality

Use R266's fair independent forecast columns and independent mask, p∈(0,1/2). Only deterministic P-column coding M=f(P^n) into at most B bits is analyzed; Q remains independent and inaccessible. Set L_min=1−(1−p)B/n, δ_L=L−L_min. If optimal late risk improves over the exact endpoint by at least γ>0, then for n≥2
  δ_L ≥ 2γ(p−p^n)/(p n(n−1)).
This avoids dividing by the probability of one particular mask. It does not prove the same bound for non-P-only or randomized encoders.

Let C=Σ_iH(P_i|M)−H(P^n|M) be conditional total correlation. Let F=E_S H(P_S|M)−(1−p)H(P^n|M). The exact ledger is nδ_L=F+(1−p)(B−H(M)). Discrete concavity of average size-j subset entropy g(j) follows by submodularity, applying the chain rule in a uniform random permutation. Thus g(j)−jg(n)/n is concave; on j=1…n it dominates the chord from C/n to 0. Under binomial mask size, averaging excluding size zero gives F≥(p−p^n)C/(n−1). This step sums all masks.

For the MAP marginal errors a_i, conditioning on all other P bits gives local fibers of size one or two equally likely words, since deterministic coding of a uniform input yields a uniform posterior on each fiber. Every double fiber uses one minority word within the old fiber, so H(P_i|P_-i,M)≤2a_i. Hence C≥I(P_i;P_-i|M)≥H(P_i|M)−2a_i for every i. The late improvement premise implies sum_i a_i≤(n−B)/2−nγ/p, and sum_i H(P_i|M)≥n−B. Some difference is at least 2γ/p. Combine with the mask inequality to conclude.

## Nonmatching finite constructive upper
For B=floor(nR), fixed R∈(0,1), fair Hamming rate distortion gives d=h2^(-1)(1−R). Independent uniform codewords of number 2^B with covering radius nd+O(log n) achieve mean distortion d+O(log n/n): a single binomial term at that radius contributes ≥2^(nh2(d)+Ω(log n))/poly(n) for a sufficiently large coefficient of the logarithm, so uncovered mass can be O(n^-2), and a deterministic table exists by averaging. The same reconstruction bounds L−L_min by O(log n/n) using R261 Fano on selected bits. Thus any fixed improvement smaller than p[(1−R)/2−d] is attainable at that slack. This is not an efficient encoder or a claim that the lower and upper orders match. Root isolation, probability contract, and memory budget are necessary; no measured heat or model.

Run python3 audit.py | cmp - audit.json for the exact subset entropy control from n3 P-majority. Uses symbolic coefficients of h2(1/4) rather than pretending numerical rounding is formal.
