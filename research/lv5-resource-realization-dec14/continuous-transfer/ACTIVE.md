# A noisy active task with a structural memory threshold

## Interfaces and exact feasible set

Let U be a nonempty finite old-record set and Q a nonempty finite family
of binary predicates q. An encoder seals a label M in [K] before q is known,
with arbitrary row law P(.|u); old private coins do not persist. A specific
encoder sampler is a separate cost. After q is supplied, the truth is x=q(u)
in {−1,+1}. M and q remain readable. Obtain Z and optionally W, independent
conditional on x, with identical strictly positive densities 1+xρz relative
to dz/2 on [−1,1], 0<ρ<1. After Z, either answer immediately or send one
of r≥1 live labels and request W. No raw Z can accompany the label. The
second gate has only M,q,that label,W. For *each* (u,q), request probability
is ≤b∈[0,1], and misclassification probability is ≤ε. The complete-history
reference under the same sensor rules knows u and can be exact. This is a
worst-record, worst-question guarantee over preassigned pairs, not a
postselection guarantee after seeing a private label.

There is an exact finite feasibility test with no policy given. For each
(M,q) use the affine moment body in TRANSFER.md with ports i=−,+,1,...,r
and denote the two moments by u_i,v_i (u_i is a mass, not the record).
Choose h_i∈[−1,1], with h_−=−1 and h_+=1. The port probabilities and error
after that port are respectively

    p_i(x)=u_i + xρv_i,            e_i(x)=(1−x h_i−ρ(1−h_i²)/2)/2.

Impose E_{M|u} Σ_i p_i(x)e_i(x) ≤ ε and E_{M|u} Σ_{live} p_i(x) ≤ b.
For the second gate use sign(W+h_i). Among binary responses with uniform
mean h_i this maximizes the first moment by rearrangement, weakly improving
**both** truths; hence no feasibility is lost. First gates compile
deterministically by the moment theorem. This is a necessary-and-sufficient
polynomial system over the common encoder, gated by the legal graph, not
separate designs per input. Denote its least worst error by R*_K. Minima
exist by compactness. A deterministic old encoder is a different restriction.

## Sensing-only lower bound and matching controller

Put

    s=min(b,r/(r+1)),   a=s/r,    G(z)=z−z²+z³/3,
    V=1/2−ρ[1+G(s)−s a²/3]/4,
    λ=ρ[(1−s)²−a²]/4 ≥ 0,        V0=1/2−ρ/4.

For a fair sign without side information, **every** rule satisfies

    error + λ(request_probability − b) ≥ V.                      (1)

To prove it, fix port masses and h. The signed accuracy E[x answer] is
ρ D with D=Σ_i [h_i v_i+u_i(1−h_i²)/2]. Rearrangement orders h increasingly,
assigning contiguous intervals at the specified masses and maximizing D.
Let l,w be left and right stop masses, t_j the live masses, z=Σ t_j,
c=l−w, and μ_j the means of the live intervals in [c−z,c+z]. The two
stops contribute l(1−l)+w(1−w); a live cell contributes
t_j[1+μ_j²−(h_j−μ_j)²]/2. Integrating y² gives
Σt_j μ_j²=z c²+z³/3−Σ t_j³/3. Consequently

    2D−1 = G(z)−Σt_j³/3−(1−z)c²−Σt_j(h_j−μ_j)².

Tangents to G at s and t³/3 at a, and λ(b−s)=0, prove (1). In fact the
sorted excess in (1) is exactly ρ/4 times

    L=(1−z)c² + Σ t_j(h_j−μ_j)²
      +(z−s)²(1−s−(z−s)/3) + Σ(t_j−a)²(t_j+2a)/3.             (2)

Every term is nonnegative. The matching rule continues on |Z|≤s, partitions
this band into r equal cells with μ_j=(2j−1−r)a, uses sign(W+μ_j), and
otherwise stops with sign Z. Each truth has risk V and continuation s.
In a task with a nonconstant predicate this gives the exact sensing-only
optimum. Applying (1) to the no-continuation sign test gives V+λb≤V0.
Constant predicates may instead be answered exactly.

## Structural threshold, before choosing the controller

Define the balanced cue margin

    d_K = max_{P, |h_q(m)|≤1} min_{u,q} x E[h_q(M)|u].

For fixed P,q its optimal value equals the minimum over priors on records
of Σ_m |Pr(x=+,m)−Pr(x=−,m)| by finite minimax. Consequently

    d_K²/24 ≤ V−R*_K ≤ V0 d_K.                                   (3)

Upper bound: use a minimizing prior for a bottleneck question of the
actual encoder. At label m, form the overlapping submasses of the two
truths. Their total mass is 1 minus the stated L1 difference. The error
plus λ times request cost is nonnegative and on the overlap costs at least
V+λb by (1). Subtract λb and use V+λb≤V0. This uses a possibly unbalanced
prior, not simply the TV between equally weighted clouds. If ξ_K is the
optimized smallest fair-prior TV between opposite encoded convex hulls
(distance 1 for a constant query), then ξ_K/(2−ξ_K)≤d_K≤ξ_K: an optimal
fair separating score in [−1,1] has separation 2ξ, and centering it costs
a rescaling by at most 2−ξ. Example for a given encoder with distributions
(1,0) and (1/2,1/2): fair TV 1/2, balanced margin 1/3.

Lower bound: write d=d_K and h=h_q(M). Use a shift t=d h/2.
If s≤1/2 run the first gate on Z+t, still using the **original** μ_j
on the second receipt. The shifted band is inside the domain; outside it
the stop sign is that of Z+t. The conditional continuation probability
is s(1−xρt). The reduction in conditional error is

    x t [2−ρ² s(1−mean μ²)]/4 − ρ t²/4.                         (4)

Indeed, in the shifted variable y the mean response is A(y)+xρ B(y)
where A is the stop sign outside the band, μ_j inside, and B is zero
outside, (1−μ_j²)/2 inside. On [−1+t,1+t] the change in ∫A is 2t,
the change in ∫(y−t)A is −t², ∫B is fixed and ∫(y−t)B changes by
−t s(1−mean μ²). Substitution gives (4). Averaging over M does not
increase reads and improves risk by at least d²/8.

If s>1/2 leave the first gate alone. Use sign(W+μ_j+t_j) where
t_j=d h(1−μ_j²)/2, hence |μ_j+t_j|≤1. In cell j the conditional
improvement, **including** reach probability, is

    (s/r) [x t_j (1−ρ² μ_j²)/2 − ρ t_j² (1+xρ μ_j)/4].          (5)

This follows by integrating the W density over the displaced interval.
Odd terms cancel between symmetric cells. Set A=mean(1−μ²)(1−ρ²μ²)
and B=mean(1−μ²)². Then A≥B≥4/9 by mean μ²≤1/3 and Jensen. The
improvement is ≥s d²(A/4−B/16)≥d²/24. This proves (3) with one table.

In particular, strict advantage is possible iff K is at least the
**sign rank of the predicate matrix with a row of all pluses appended**.
Sign rank means the least real matrix rank with the stated strict signs.
Indeed a positive margin factors the signs through K probability coordinates;
append the all-ones row for the positive sign. Conversely a rank-k signed
factorization can normalize every column by its strictly positive extra-row
value. The points now lie in an affine hyperplane of dimension ≤k−1.
Enclose the finite set in a simplex and use its barycentric coordinates
as message probabilities; the values of the separating affine functionals
at vertices, scaled to [−1,1], give the cues. An arbitrarily close dyadic
encoding/score table preserves *strict* separation, not an exact boundary
budget. The finite sign geometry is related to the classical private-coin
unbounded-error communication characterization (see [Sherstov](https://www.cs.utexas.edu/ftp/techreports/tr07-53.pdf));
the active side measurements, hard per-pair expected budget and gain
inequalities are proved directly here. No literature priority claim.

For all predicates on n records the threshold is n (an affine dependence
among the records prevents a separating dichotomy on its two signs).
For m independent coordinate questions on all 2^m sign vectors the
threshold is m+1: the affine image of the encoding simplex under the m
scores must hit every open orthant, impossible in a proper affine
hyperplane by the orthants parallel and antiparallel to its normal. A
simplex containing the cube suffices. A **deterministic** old code needs
2^m in this example: a collision leaves opposite signs for some question,
so (1) precludes improvement, and a lossless code suffices.

## A completely digital boundary witness

Take m=3, b=1/2, ρ=3/4, r=2. Use the four codes H=(a,b',a b') for
a,b'∈{−1,1} with probability (4+u·H)/16. The old sampler uses four
fresh private fair bits and discards them, storing a two-bit label.
Each question has Pr(H_q=x)=5/8. Keep the above sensing band with cell
means ±1/4; terminal sign is sign(W+μ_j+H_q/4), a concrete tilt rather
than the generic bound. All boundaries align with a uniform eight-bin ADC.
At every one of 24 record-question pairs the error is 4105/16384 and
the second read rate is 1/2. Sensing only costs 133/512, so the gain is
151/16384. The target 51/200 requires and admits exactly **four**
randomized old labels vs **eight** deterministic labels with this live
budget. This is not a statement that 4105/16384 is the exact global
four-label optimum. The comparator/ADC, old register, extra live bit, query
input and sampler are separate resources; there is no host or device test.
