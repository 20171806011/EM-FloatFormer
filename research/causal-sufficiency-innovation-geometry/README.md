# How much history survives a fresh noisy input and a forced rewrite?

A snapshot can be easy to compress and repeatedly updating it can still be expensive. We give an exact recursion for a continuous, deterministic worst-case model. The measured quantity is an **innovation**, not the state. All old information must pass through a finite label before another question can arrive.

There are three results.

1. **Exact scalar lift.** For a clipped affine update with gain a and bounded measurement error η, an old worst-case width W becomes

       L = min(1, a W + 2η),
       W' = L + (1-L)/M

   with M freely writable labels. L is uncertainty before rewriting, W' after rewriting. These are exact minimax diameters, not accumulated roundoff estimates. Every stage can attain its own optimum with the same causal scheme. The one-step if-and-only-if for a family of arbitrary real fibers and a common decoder is checked in Lean.
2. **[Coupled coordinates](PRODUCT.md).** A real-valued allocation recursion is necessary for arbitrary joint encoders and sufficient within d additional bits at every stage. An explicit two-coordinate problem takes exactly six shared labels, versus nine for independent fixed allocations.
3. **[Write constraints](WRITES.md).** If at most h of B physical bits may change per update, more memory may be needed just to make enough *different next states reachable*. Even that local count is not always sufficient. At the exact fanout threshold a global coloring is necessary and sufficient on the stated regular graphs. With one flip per step, two physical bits offer **exactly the same infinite-horizon optimum as one bit**, not the performance of three freely writable labels.

## 1. What the controller can see

Let clip(s) = min(1,max(0,s)). The initial state x₀ ranges over [0,1] and is seen exactly once, before the initial write. At each step,

    x_{t+1} = clip(a_t x_t + u_t),    0 ≤ a_t ≤ 1,    u_t ∈ [−1,1],
    y_t = u_t + ξ_t,                  |ξ_t| ≤ η_t.

The innovation is bounded here, but unrestricted within the full interval: every innovation and admissible error can follow every past history. An unbounded innovation model with the same clipping and noise bound also works if it admits this entire interval at every history: the construction bounds all real inputs, and the converse uses only [−1,1]. A smaller, discrete or history-constrained innovation set need not have this property. The public gains, error limits, label counts and stage are known. The deterministic update receives **only** the old label and the current report y_t. It writes one of M_{t+1} labels. The report and all other temporary information are then gone. On demand, the output must estimate x_{t+1} from the new label alone. At date zero the decoder similarly sees only one of M₀ labels. The loss is absolute error, worst over all possible histories. A requirement at every stage includes date zero unless explicitly changed.

Labels can represent arbitrary sets. Neither the encoder nor the decoder is required to be linear, continuous, ordered, or based on interval quantization. No shared hidden state or unpriced retained precision is available. Computation during one update and the precision of the available report are not billed as persistent bits. This is a behavioral tracking guarantee, not a claim of two-sided dynamical bisimulation or of finite arithmetic complexity.

## 2. A criterion for recursively usable covers

For a nonempty old fiber S (all physical states consistent with one old label), let [l,r] be its closed hull and w = r−l. A future report y has a **successor set** consisting of every state obtainable from S and some compatible hidden innovation. Two properties of these sets matter:

* **Envelope:** every nonempty successor set has diameter at most L(w).
* **Placement:** for every s in [0,1−L(w)], some single report has a successor hull containing [s,s+L(w)].

We require L to be nondecreasing, with values in [0,1]. These properties may be checked directly from the world and observation law. The envelope alone gives an upper bound; placement is a sufficient richness condition for a matching converse. No claim is made that it is necessary for every system.

**One-step theorem.** For any finite family of old fibers with maximum diameter W, there exist a *common* output table of M ≥ 1 entries and a deterministic update from (old label, report) with error ≤ ε on every legal realization if and only if

    T_M(L(W)) ≤ 2ε,          T_M(L) = L + (1−L)/M.                     (1)

**Lower bound.** Use one old fiber of width W. Each choice of s must send both limiting endpoints of its successor set to the same output label. A label with possible successor hull [b,c] can accommodate starts only in [b,c−L], and a valid output requires c−b ≤ 2ε. No encoder measurability is needed: these are ordinary closed intervals that cover [0,1−L], regardless of which starts were actually assigned to them. If 2ε < L even one placement fails. Otherwise their combined length gives (1), including L = 1. Equivalently one can test the M+1 equally spaced starts when L < 1.

**Upper bound.** Put d = (1−L)/M. Use the common intervals

    [i d, i d + L + d],       i = 0,...,M−1.

Every possible successor set has a hull [b,c] of width at most L. Extend that hull to a length-L interval beginning at min(b,1−L), and choose an i whose start bin [i d,(i+1)d] contains this beginning. If d = 0 use i = 0. The update chooses the index from the old label and report, not from the true state. The midpoint of the corresponding common interval is a valid answer. The attained width upper bound is T_M(L).

This argument also gives a controlled version. Suppose before seeing y the agent can select one action from a finite public menu based on the old label and time. If each action has both properties with its own monotone profile L_a(w), replace L(w) by min_a L_a(w). The widest old fiber still has to use one action; the upper construction can even take an action optimal at W for all the old labels. If the menu has different costs, this assertion is for a prescribed allowed menu at that step, not a cumulative action budget or an action chosen after seeing its own report.

## 3. Verifying the two properties in the physical model

Suppress t and take L(w) = min(1,a w+2η). Given y, a valid outer interval is

    [clip(a l + y − η), clip(a r + y + η)].

Its length is at most L(w) by monotonicity and the one-Lipschitz property of clipping. This remains true when the innovation itself is constrained to [−1,1].

For any s ∈ [0,1−L(w)] put

    u₋ = s − a l,      u₊ = s + L(w) − a r,       y = (u₋ + u₊)/2.

Then −1 ≤ u₋ ≤ u₊ ≤ 1 and 0 ≤ u₊−u₋ ≤ 2η. Both innovations give the very same report. Taking states in S approaching l and r respectively gives limiting outputs s and s+L(w). This establishes placement even for disconnected fibers, unattained endpoints, a = 0 and saturation at L = 1. In particular, there is no need to treat an unobserved state as though it were available to the updater.

## 4. Time-varying gains, precision, and label counts

Write W_t for the optimal worst fiber diameter. Then

    W₀ = 1/M₀,
    L_t = min(1, a_t W_t + 2η_t),
    W_{t+1} = T_{M_{t+1}}(L_t).                                     (2)

The least possible worst error at t is W_t/2. The initial formula follows from covering [0,1]. A finite family of actual reachable labels has a maximum width. Apply (1) to that family with any proposed successor width bound. Monotonicity proves inductively that every controller's actual maximum width is at least W_t. The constructive upper bounds use the same enclosing intervals for all labels at the next stage, so they are realizable by a single causal controller at every date, not just by separate controllers for separate terminal dates. A profile of tolerances ε_t is feasible exactly when W_t ≤ 2ε_t at every required date.

The observation order matters:

* If the answer can use **(old label, current report)** immediately before writing, its optimal worst error is L_t/2. This does not eliminate the need for the write when future questions remain.
* If the answer must use **only the next label**, (2) applies.
* If the next label must be selected **before seeing the report**, and the report is unavailable to the answer and cannot be retained, the worst error at that step is 1/2. At a fixed old state the innovations −1 and 1 already force the two endpoints.

At zero noise, the same full continuation input sequence can never amplify separation of two states because every gain is at most one. Including the present query makes the pairwise continuation metric exactly |x−x'|, for every date. Nonetheless, for a = 1 and constant M,

    W_t = 1 − (1−1/M)^(t+1).

Thus a single unrestricted snapshot costs ceil(1/(2ε)) labels. Even if public time is free and new innovations are known exactly, maintaining error ε < 1/2 through date T takes

    M ≥ 1 / [1 − (1−2ε)^(1/(T+1))],

rounded up. No finite M works forever. This obstruction is not the cost of keeping a clock. Nor does the Lipschitz constant alone determine the result: the alternative system x' = a x with no innovations can simply retain the original interval index and rescale its midpoint at the public date.

## 5. The stationary memory–noise threshold

Let E = 2ε with 0 < E < 1. Write

    g = E(1−a) − 2η,       ℓ = a E + 2η.

If g ≤ 0, no finite number of labels works indefinitely. Otherwise define the real threshold

    A = (1−ℓ)/(E−ℓ) = 1 + (1−E)/g.                                (3)

With unrestricted writes, the exact minimum number of labels is ceil(A), hence the minimum number of stored bits is ceil(log₂ A). This is not a claim that an infinitesimal gain change forces a different integer count away from its rounding boundary.

Indeed the monotone scalar update function F(v) = T_M(min(1,a v+2η)) has slope at most a(1−1/M) < 1. For E < 1 the inequality F(E) ≤ E is equivalent to g > 0 and M ≥ A. If it fails, every v ≤ E satisfies F(v)−v ≥ F(E)−E > 0, so a finite trajectory violates the bound. If it holds, the fixed family of M enclosing intervals built for ℓ covers the initial domain and can be used at every later step without a clock. For budgets depending on time use (2), not (3).

For instance, with a = 1/2, η = 0 and ε = 1/4, a snapshot needs two labels, perpetual unrestricted tracking needs three, and the [one-bit-change rule](WRITES.md) requires a three-bit physical register. The precision of the incoming read and the capacity to revise old labels are separate resources.

## 6. Relation to prior work and proof scope

This is a continuous specialization of the repository's [closed-cover viewpoint](https://github.com/20171806011/EM-FloatFormer/tree/5b3a2f70efd0ec3425a611af78c1eaae33b17dca/research/causal-sufficiency-closed-covers), not another late-query torus construction. The new step is the reduction to the actual geometry of all report-compatible placements, which allows an exact online minimax recursion in this class.

* [Pola, Girard and Tabuada, Theorem 4.1](https://arxiv.org/pdf/0706.0246) give a sufficient stability-and-quantization inequality for approximate symbolic bisimulation. [Pola and Tabuada](https://arxiv.org/abs/0707.4205) address disturbances using alternating approximate bisimulation. [Tazaki and Imura](https://skoge.folk.ntnu.no/prost/proceedings/ifac2008/data/papers/1684.pdf) consider the complexity of finite abstractions for discrete-time linear systems. The envelope argument belongs to this broader family of ideas. Here a **fixed physical report**, not a freely chosen matching symbolic input, determines the update. The placement converse quantifies over arbitrary deterministic old fibers under that interface.
* The write construction uses classical Hamming syndrome and graph coloring ideas. The relevant graph terminology and known hypercube bounds are discussed by [Francis and Rajendraprasad](https://arxiv.org/abs/2103.10713). The tracking law does not purport to discover Hamming codes or graph domatic numbers.

No priority claim is made. The results do not cover expected-risk controllers, correlated restrictions on the innovation stream, general observation kernels, or physical energy. See [verification and exact scope](COVERAGE.md).
