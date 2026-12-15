# Exact value of free revealed randomness with two retained labels

## Model and answer

Let P be uniform on a nondegenerate interval of length L centered at 1/2, and B|P~Bernoulli(P). A writer observes P, then keeps one of two labels before a late decision task is announced. A seed independent of (P,B) is available to the writer at writing time and to the reader at decision time. This seed is **not** counted as retained storage. Its law and the encoder are fixed before the loss, and the loss is selected without seeing its realized value or the retained label. Bayes decisions are evaluated in expectation over the seed, against ideal access to P. The loss may be any finite table with entries in [0,1]. The seed does not supply an extra observation of the world.

H is the largest call/hinge gap and D is the largest Bayes risk gap over all of those tables, as in the previous retained-label result. With an unrestricted shared seed the exact values are

    h* = (log 2)/2 + 2√2 − 3,
    H* = L h*/8 ≈ 0.02187508937827 L,
    D* = L h*/4 ≈ 0.04375017875654 L.

In particular H*/L is *not* 7/320 (the two are numerically very close). Without a revealed shared seed the two-label minima are L/32 and L/16. The same encoder attains the seeded H and D optima, lowering both by just under 30 percent. This is an exact structural calculation for the stated synthetic decision model. It is not a general claim about compute, physical measurement, energy, or how to get a free external channel.

## 1. Reduction from arbitrary stochastic writers

Condition on the seed. Every two-label stochastic encoder of P is dominated, for **every** hinge or bounded finite decision table simultaneously, by a contiguous two-bin quantile encoder with the same ordered label masses. For a quick proof, lower encoded atom b has mass w; the submeasure with this mass and smallest first moment fills the lowest w quantile mass. Replacing the lower submeasure by that fill lowers its centroid, increases the other one at fixed world mean, and hence makes the two-atom law larger in convex order (join the two cumulative quantile integrals through their common w knot). Larger encoded convex expectations reduce all concave Bayes risk gaps. Thus arbitrary stochastic encoders reduce to distributions μ of cuts T∈[0,1] in normalized posterior coordinates, including possibly zero-width bins. A measurable replacement suffices: ordered means and label weights are conditional expectations as functions of the original seed; the smaller-mean label weight selects its cut.

Reflecting T to 1−T reflects the two posterior laws. An extra free fair choice of whether to reflect symmetrizes μ. The pointwise hinge gap of the mixture is the average of the two hinge gaps, so H cannot increase. For D, use two facts valid even when the seed gives a nonatomic posterior law: D≤2H by the two endpoint budgets on the slope drops of a bounded-loss Bayes envelope; and D≥J(t)+J(1−t) for every t, because unit slope drops at t and its reflection spend exactly one unit of each endpoint budget (or one weight 2 at 1/2). Consequently for every writer

    D(writer) ≥ 2H(symmetrized writer),

and a symmetric writer has D=2H. This avoids assuming a symmetric optimizer in a constrained seed-cardinality class, where symmetrization could increase the number of policies.

Threshold scaling: normalize raw posterior to [0,1]; hinge gaps for the physical support are L times these normalized gaps and vanish outside that support. On the lower half x∈[0,1/2], the hinge gap of one cut t is min{x²,(x−t)²}/2. To see this, the lower-bin gap increases toward its centroid t/2 and then decreases toward the cut; the upper bin's centroid is at (1+t)/2≥1/2, so between the cut and 1/2 its gap is (x−t)²/2. With z=2x∈[0,1] and normalized scale F_μ(z)=8J_μ(z/2), this is the kernel identity

    F_μ(z) = z² − 4∫ t(z−t)_+ dμ(t).

For symmetric μ the exact objective H/L is max F_μ/8, since the upper half reflects the lower.

## 2. Matching dual

Set b=1/√2 and a=1−b. Choose a test distribution ν on z∈[1/2,b] of density z⁻³. It is a probability: the integral is 2−1/(2b²)=1. Its mean m=2−1/b=2−√2 and its second moment is log(2b). Define A(s)=∫(z−s)_+dν(z). Then

    A(s)=m−s                         for s≤1/2,
    A(s)=s−√2+1/(2s)                 for 1/2≤s≤b,
    A(s)=0                           for s≥b.

For v∈[1/2,1], define G(v)=(1−v)A(1−v)+vA(v). This equals m−1/2 on [1/2,b] by cancellation. On [b,1] it equals m−1+(2−m)v−v², exactly the plateau value minus (v−b)². Therefore for any symmetric cut law μ,

    max F_μ ≥ ∫ F_μ dν
            = log(2b) − 2∫ G(max(t,1−t)) dμ(t)
            ≥ log(2b) − 2(m−1/2) = h*.

This is a lower bound on every eligible writer by the symmetrization and conditional-quantile arguments above, not by finite grid search.

## 3. Matching shared policy

Use a symmetric cut law supported on [a,b] with

* mass p=(1−b)/(2b) at each of a and b;
* mass q=2−1/b−log(2b) at 1/2;
* density 1/(2t) on (1/2,b), mirrored as 1/[2(1−t)] on (a,1/2).

Both endpoint atoms are positive and q>0; for example log(2b)≤2b−1 gives q≥3−2√2>0. The total mass is 2p+q+log(2b)=1. The seed can directly choose its cut with this law; the only retained label is which side of the cut contained the evidence.

The right derivative of F is 2z−4∫_[0,z] t dμ. In the lower regions it is positive: for z<a, F=z²; at a the right derivative remains 2a(1−2p)>0; and on (a,1/2), F''=2(1−2z)/(1−z)≥0. For z just above 1/2 the derivative is zero: the weighted mass strictly above 1/2 is (b−1/2)/2+bp=1/4, and the full mean is 1/2. Then F''=2−4z(1/(2z))=0 on (1/2,b). For z>b, F'=2(z−1)≤0. So F attains its maximum exactly on [1/2,b] and is constant there. Since ν is supported on this plateau and all used cuts have max(t,1−t)≤b, both steps of the dual are tight. The constant is h*, as stated.

## 4. Finite pre-fixed revealed policy count: sharp approximation rate

Let K be the number of distinct seed-conditioned policies in a fixed list, with an index sampled independently of P and revealed to the reader; the two retained labels are still counted separately. Each conditioned policy can itself be stochastic with hidden randomness. Write H_K and D_K for the optimum in this restricted model; the proof does not assert D_K=2H_K for each finite K.

**No finite or countable list attains the unrestricted value.** Replace its policies by cuts and symmetrize. If the lower bound were tight, its F would have to equal h* on the support [1/2,b] of positive dual density. Then its distributional second derivative there forces dμ(z)=dz/(2z). A discrete cut law cannot do this even if countably infinite. This also rules out an original, nonsymmetric countable list via the same H/D comparison.

**Lower bound at finite K.** On [1/2,b] the symmetrized cut distribution has at most K interior knots, not 2K, since each original cut contributes at most one member of its reflection pair inside that interval. Between consecutive knots (including endpoints) F(z) is a quadratic with leading coefficient 1. If h=max F, then h−F(z)≥(z−u)(v−z) on an interval [u,v] by interpolating its endpoint values. Let ℓ=b−1/2. Integrating against ν, whose density is at least b⁻³, and applying Jensen to the at most K+1 lengths gives

    h−h* ≥ ∫(h−F)dν ≥ b⁻³ ℓ³/[6(K+1)²].
    H_K−H* ≥ L b⁻³ ℓ³/[48(K+1)²],
    D_K−D* ≥ L b⁻³ ℓ³/[24(K+1)²].

**Upper bound by finite construction.** Preserve the three atoms of the exact optimum. Split each density side into n equal intervals of width Δ=ℓ/n and move its mass to its conditional mean. This yields 2n+3 policies, paired by reflection. For fixed z, the function f_z(t)=t(z−t)_+ is concave quadratic below z and zero above it. Replacing a bin not straddling z by its mean cannot decrease its average f_z. The sole straddling bin has mass at most Δ. Its average f_z can fall by at most Δ²/4: write f_z(t)=z(z−t)_+−(z−t)_+², note that the second term cannot hurt this upper bound because its square is convex, and the hinge Jensen gap for a distribution on a length-Δ interval is ≤Δ/4. For the last fact the largest gap occurs at the mean, and a chord bound for the hinge gives (mean−u)(v−mean)/(v−u) there. Hence F_new≤F+Δ² for all z and

    H_{2n+3}−H* ≤ Lℓ²/(8n²),    D_{2n+3}−D* ≤ Lℓ²/(4n²).

Together the achievable error and unavoidable error are Θ(K⁻²). For a simple two-cut fair-bit illustration, choose cuts 2/5 and 3/5 with equal odds. Its peak is H=L/40 and D=L/20, checked exactly, but no claim that this is optimal among all two-branch distributions. In fact for H, unequal weights 11/20 and 9/20 on cuts 21/50 and 31/50 give the still smaller H=(499/20000)L, so symmetrization should not be assumed within the fixed K=2 class.

## 5. Timing, hidden policy choices and information accounting

* The writer must see the seed before writing, but the reader can receive its value after the loss is announced. The same expectation and bounds hold so long as the loss is chosen blind to the seed's realization. A seed independently generated only **after** writing cannot improve Bayes decoding, as it is independent of the label and the world.
* If the random choice of pre-fixed policy is **hidden** from the reader permanently, the induced writer is an ordinary stochastic two-label kernel. Its posterior is E[P|label], not E[P|label,seed]. The original L/32 and L/16 bounds apply regardless of the number of hidden policies. A fixed known policy without randomized selection likewise does not obtain the new gain.
* If the loss selector may observe the seed before selecting a table or hinge, it can choose a best task separately for each branch. The appropriate adversarial objective is then the mean of the branchwise worst gaps (a measurable approximation by a fixed countable dense collection of losses suffices). Each branch satisfies the ordinary two-label lower bounds; a single equal-bin policy attains them. These are different quantifier orders from a common late loss selected blind to the seed.
* Conditioning on the revealed policy is an external channel. It may create many more than two distinct readout posteriors. The present improvement is not a violation of the ordinary two-label theorem. Fixing the late task before writing would also change the problem, as then the writer could store comparisons specific to that task.

## Evidence and attribution

The conditional quantile reduction builds directly on the prior retained-label proof and on [Baker (2015)](https://doi.org/10.1016/j.spl.2015.09.001) and [Jourdain–Pagès (2022)](https://alea.impa.br/articles/v19/19-01.pdf) for one-dimensional quantile/convex-order context. For contrast with known fixed hypothesis-test risk quantization, see [Varshney & Varshney (2008)](https://arxiv.org/abs/0805.4338). No priority claim is made here.

The continuum calculus, minimax integration and probability scope are written proofs. The formal module covers selected finite algebraic lemmas only. Exact rational replay brackets the radical/log value without floating point; separately it constructs finite rational primal and dual measures and proves their opposing bounds by evaluating all needed finite extrema exactly.
