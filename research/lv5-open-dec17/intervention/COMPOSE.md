# Multiple deadlines: when does a memory–experiment frontier compose?

A companion to **FAMILIES.md**. This is a finite-mode, finite-number-of-deadlines model with arbitrarily long input blocks. The proofs do not enumerate controllers or assume a particular compressor. They price all information that persists across deadlines through an explicit state alphabet. A different protocol in which nature cannot observe the boundary states is addressed separately in Section 6.

## 1. Contract and order of information

There are T stages. At the start of stage t the complete continuation state is a pair (h,c) in a fixed finite alphabet. The environment knows h; the controller knows c **but not h**. A fixed unknown world parameter may be included in h. Learned calibration data, retained program choice, time tags and private credits carried over by the controller must fit in c. At most K_t controller states are permitted, and their storage costs ⌈log₂ K_t⌉ bits. No other state, including a correlated private random tape or an address into an old block, survives a stage. A finite hard energy or probe ledger can be incorporated in the pair; if visible to the controller, its visible part must fit in c. Hard overspend, even transiently within a tree, is illegal on every positive-probability path.

**Boundary-informed nature.** At each new boundary the questioner sees the realized pair (h,c), whatever earlier privacy held, and may choose the next raw sequence, preassigned candidate list and stopping rule accordingly. It knows the true incoming h for that stage. This does not give h to the controller. Within a stage:

1. The input and list are fixed before the controller's new private choices. The controller, knowing c, can execute a pre-input experiment. It may use a finite lottery over finite trees; the realized tree and observed outcomes form a finite transcript z of law π_{hc}(z). The experiment can change the physical state or consume credits. All such consequences are included in the terminal kernel below. There is no direct observation of the experiment's additional hidden outcomes by either party at this point. In particular **h is the incoming mode**, not an oracle for a later hidden draw.
2. A new arbitrary stream of symbols from finite A_t arrives. After any finite prefix of length m, one old symbol may be queried, with any one of finitely many tasks i. No candidates are revealed to the controller before the stop. Every old symbol of the present stage remains eligible until then. A hidden stop sees no current-stage transcript, label or private randomness. An exposed stop sees z and the current complete checkpoint at each time, but still cannot change the raw input or the preassigned candidate list. Stopping rules are bounded; no bound need be known to the controller. Hidden or exposed is specified per stage.
3. At the stop the selected symbol x, task i and a local reader u induce an immediate expected loss r_{hcz}(x,i;u)∈[0,1] and a joint transition row P_{hcz}(h',c'|x,i;u). Unsupported or illegal transitions go to a distinguished bad outcome. A reader can be a finite contingent action tree, including an update to c' based on the observed response. The **same** reader specifies actions for every task; it cannot condition on unobserved x or h. The allowed tables are the convex hull of finitely many such policies. They can use fresh randomness after the stopping decision. Physical hidden states sampled during the initial experiment have been averaged conditional on h,c,z. The sealed label and raw input furnish no additional evidence about them once these variables are fixed.
4. There is a reset. All questions about the old block expire. Future laws and feasible procedures depend on the past only via (h',c') and the stage number. The controller may update its internal representation through c', but its next policy is **one common policy per (t+1,c')**, never one selected secretly by the parent from which c' was reached. Stage number is part of the finite protocol; add ⌈log₂(T+1)⌉ state bits if it is not supplied externally.

The objective is worst expected **sum** of stage losses, with arbitrary specified bounds on initial modes or averages under given initial distributions. Joint failure instead can be modeled by an absorbing flag and a terminal charge if that flag and its visibility are represented in the state. The within-stage memory rate R_t is the limsup as m grows of the maximum checkpoint width divided by m, uniformly over reachable contexts. The hard boundary cardinalities K_t are separately specified, not waived because they are sublinear. Input/output labels, active z and internal counters count toward the within-stage width. Time and transient workspace are not optimized by this theorem.

## 2. Simultaneous backward certificate

Select reachable supersets S_t of mode pairs containing the required initial support. All transitions out of them must land in S_{t+1}, with zero probability of a bad outcome. They may be as small as the actual support of a realizing strategy. Set V_{T+1}=0 (or use a prescribed terminal charge). Seek vectors V_t on S_t and pre-input experiments as above. There must be **one simultaneous choice** of these objects for the whole directed time graph. For every incoming c define H_c={h:(h,c)∈S_t}. Given a common successor vector, form two local tables:

    L_{hz}(x,i;u) = r_{hcz}(x,i;u) + Σ_{(h',c')∈S_{t+1}} P_{hcz}(h',c'|x,i;u) V_{t+1}(h',c'),
    D_{hz}(x,i;u) = probability of bad or outside S_{t+1}.

For any pre-input violation include the relevant bad probability before forming the conditional row, or reject the tree if a supported pre-input branch is intrinsically illegal. All coordinates are bounded; rescale L by the sum of remaining maximal charges if desired. Apply the following local test with h as the possible world, z as the context, and π_{hc} as its distribution. Use only h,z pairs of positive support.

**Hidden test.** For each input law μ on A_t there must exist channels W_z(u|x) to local readers such that for all h∈H_c, x and i,

    Σ_z π_{hc}(z) E_{W_z(·|x)} L_{hz}(x,i;u) ≤ V_t(h,c),
    Σ_z π_{hc}(z) E_{W_z(·|x)} D_{hz}(x,i;u) = 0,
    max_z I_μ(X;U_z) ≤ R_t.                                           (H)

The same μ is used across z, and even symbols of μ-mass zero are subject to the pointwise constraints. One may take the output alphabet to be the finite deterministic reader set: conditionally sampling a deterministic tree from a randomized one preserves the rows and cannot increase mutual information. In particular the finite channel minimum for each μ is attained.

**Exposed test.** For z and a proposed vector v on its supported h, let H_z(v) consist of all nonempty symbol cells C admitting a single randomized reader u with L_{hz}(x,i;u)≤v_h and D_{hz}(x,i;u)=0 for every h, task i and symbol x∈C. Write τ* for the fractional covering number, infinite if any symbol is missing. Seek

    w_z ∈ conv{v : log₂ τ*(H_z(v)) ≤ R_t},
    Σ_z π_{hc}(z) w_{z,h} ≤ V_t(h,c)       for every h.                 (X)

Take v in the bounded nonnegative range of the remaining total charge. The rate cutoff precedes convexification; randomizing over a rare branch with a larger rate is not allowed. In particular a zero hard-credit violation is not an average-cost surrogate.

**Theorem F.** The specified rate, boundary-state and loss budgets are achievable if and only if such a certificate exists and its V₁ obeys the initial bounds.

**Proof.** For a fixed global policy choose its actual supported pairs and let V_t(h,c) be the supremum expected continuation loss under allowed questioners from that state. This value depends only on (t,h,c), by the reset and boundary observation rules. Conditional on any first-stage stopping transcript ending that stage in (h',c'), the suffix value is at most V_{t+1}(h',c'). Conversely, for each successor pair choose a questioner within ε of that supremum. The questioner knows the realized pair and is allowed to use the corresponding suffix. There are finitely many successors and a finite number of stages, so combining the finitely bounded suffixes remains admissible. Let ε decrease to zero. Thus the exact one-stage worst expected cost is computed using the single L table above. Actual positivity of any reachable violation is forbidden, giving D=0. No conditioning on a hidden label is needed to choose a suffix policy.

Now apply Sections 2–3 of FAMILIES.md to each c, retaining **all h simultaneously**. The hidden theorem gives (H). For (X), incorporate a second copy of each h with risk table D and cap zero. These copies have the same transcript laws and the identical controller. All risks are nonnegative, so any used profile in those coordinates has to equal zero. This is precisely the cell test stated above. A current-stage exposed observer sees no private physical variable not in z or the label, exactly as required by that theorem.

Conversely use the corresponding unknown-horizon microblock controllers per (t,c). At the deadline execute the selected local procedure, write its c' and reset. By the same single-stage results the expected cost charged with the common V_{t+1} is at most V_t and no reachable illegal transition occurs. Backward induction gives the result. Only one controller per (t,c) is needed for all incoming h and all parents. The proof also explains why choosing a different optimal suffix separately at two histories later merged into the same c can give a spurious lower cost. □

## 3. Exactly what must be preserved by a compressed local table?

For a fixed finite list of suffix value vectors, two procedures of equal immediate risk and equal bad support can be **interchanged row by row** with identical continuation-adjusted costs if and only if

    (P_u − P_v) · V = 0

for each supported row (h,c,z,x,i) and each suffix vector V in the list. Equivalently the row differences annihilate their linear span. If every bounded terminal contract on successor pairs is allowed, testing singleton indicators shows this is exactly equality of the full joint transition row (and bad outcome). If only additive contracts a(h')+b(c') are allowed, the two marginals suffice. A future policy conditioned on c' and acting on h' need not yield such an additive contract.

A useful sufficient pruning rule is weaker than equality. Suppose a deleted procedure can be replaced by **one common mixture** of retained procedures with no new bad outcome on any originally valid row and no larger immediate-plus-suffix costs on every required row and continuation vector. The same mixture must work without knowing x or h. For a finite test list this is a linear feasibility problem. In (H), draw the replacement through a channel from the old reader; by data processing the information cost does not increase. In (X), mix after the stop; every former safe cell remains safe. Thus the deletion cannot worsen the certified frontier. This is a local substitution statement, not necessity for accidental equality of two optimized global values.

## 4. A closed local rule: the value of measuring an uncertain item

Consider binary inputs, one task, and finite actions a. The action returns either the correct requested sign or a common blank. For supported h,z let b_{hza} be its blank probability. The joint successor row can depend on the action, mode, observed success indicator, credits and learned experimental result, but **not** on x, the guessed bit or whether a guess was correct. No other information about x or the mode is available for the current answer on blank. The controller's carry update is fixed by that row; if there are several legal updates independent of x and the guess, regard them as different actions. Remove actions with positive bad probability for any relevant h. Let g_{hza}=P_{hza}·V_{t+1} plus any fixed action charge, and let w be the weight on this stage's binary error.

With f(d)=1−H₂(d), 0≤d≤1/2, the hidden test (H) is exactly the existence, for every z, of action probabilities q_{za} and fallback error levels d_{za} with

    Σ_a q_{za} f(d_{za}) ≤ R_t,
    Σ_z π_{hc}(z) Σ_a q_{za} [g_{hza} + w b_{hza} d_{za}] ≤ V_t(h,c)   for every h.      (A)

For an exposed stage use the same second line with d_{za}=1/2 when R_t<1 and d_{za}=0 when R_t≥1. These are convex local tests for fixed successor values: in (A) use variables q and y=q d and the perspective q f(y/q), interpreted continuously at q=y=0. Only joint selection of successor vectors or stage designs can make the full planning problem more difficult.

**Proof.** In (H) use a fair input prior. Write the action and the hypothetical blank guess as functions of the selected deterministic reader U. For each z, q is the action distribution and d_a is the average posterior sign error min(Pr(X=0|U),Pr(X=1|U)) conditional on its action. The actual blank error conditional on an action, averaged over U, is at least d_a. This posterior and the distribution of U are common to all h supporting z. A blank's probability for a given h and action does not depend on X. Average the pointwise inequalities over the two signs to obtain the second line. By conditional entropy and concavity, I(X;U)≥Σ q_a f(d_a). Conversely for any μ choose action a with probability q_a independently of the sign, and as the hypothetical fallback use the sign passed through a binary symmetric channel of crossover d_a. This is a channel to a reader consisting of the action and fallback sign. Its mutual information is at most Σ q_a f(d_a) for every μ and its pointwise loss is the second line. The hidden realization theorem implements it without a hard rate lottery.

For (X), on a binary alphabet any covering family lacking the two-element cell has τ*=2. At R_t<1 a single reader must therefore serve both signs. Its average over the two signs pays at least b_{hza}/2 in error for each action, attainable pointwise by an independent fair fallback. When R_t≥1 store the sign explicitly. Mixing profiles merely averages action probabilities in these two bounds. □

**Two deadlines and one nonrenewable credit.** At the first deadline, reading now succeeds surely but consumes the only credit. Skipping gives blank and keeps the credit. A fresh independent arbitrary block arrives at the second deadline. Its allowed rate is zero. With credit it can be read perfectly; without credit its minimum worst-case error is 1/2, by the single-stage rule. Give the second error weight 1/4. Thus spending now has continuation cost λ=1/8. With first-stage rate R the exact hidden value is

    J_R = min { q d + (1−q) λ : 0≤q≤1, 0≤d≤1/2, q f(d)≤R }.

Here q is the fraction on which to skip a read. An action assignment **independent of the item's posterior error**, by contrast, cannot beat min{D(R),λ}, where D(R) is the inverse of f on [0,1/2], extended by zero above rate one. Indeed the fair-prior mean posterior error is at least D(R). Zero covariance of the skip indicator and posterior error already gives the claimed bound. Merely choosing an action independently of the raw sign is not this restriction: the optimal assignment below is sign-symmetric.

There is a unique d*∈(0,λ) solving

    256 d* (1−d*)^7 = 1.

Up to R=f(d*) the value is λ−R/log₂((1−d*)/d*), with q=R/f(d*). From there to rate one it is D(R), and then zero. To see this, maximize saving per bit (λ−d)/f(d) on [0,λ]. The sign of its derivative is opposite that of f(d)+(λ−d)f'(d). This latter expression increases strictly from negative infinity to f(λ)>0 and its zero gives the polynomial above. The best q at a given d≤λ is min(1,R/f(d)); for R>f(d*) the optimum is d=D(R). For the exposed case the total is λ below rate one, zero at and above it.

At R=1/2, d*≈.00401790, q≈.51962348 and J≈.06213486. The posterior-independent assignment costs at least .11002 and exposed stopping costs .125. The optimum is not a generic recommendation to read high-entropy items: it is a theorem under the specified common-blank feedback and credit semantics. The finite toy controller in the replay uses perfect storage on half the positions, with a charged random offset, achieving .0625 rather than the asymptotic .06213486.

## 5. Failure modes with equal local statistics

**A learned signal cannot be separated from the mode it predicts.** The first deadline has zero loss, uses one fixed experimental unit and yields a fair signal c'. A fresh fair hidden mode h'∈{0,1} designates which of two read ports is valid at the next deadline. The accurate experiment has c'=h'. The uninformative one makes c' independent of h'. Both have identical current loss, credit usage, signal marginal and mode marginal. Only their joint laws differ. At the second deadline exactly one port may be tested; a bad port gives a blank, a good one the target sign. A single retained bit c' suffices as boundary state.

More generally let c' be a symmetric observation of h' with crossover α∈[0,1/2]. Conditional on c' the best one-port miss rate is α. In (A) every action's posterior-averaged miss rate is at least α, so at rate R the final hidden cost is at least α D(R), by Jensen. Always using the port named by c' attains it. Exposure costs α/2 below R=1 and zero above or at it. At tolerance .05 the endpoint α=0 needs no raw retention and α=.5 needs 1−H₂(.1)≈.5310 bits/sign when hidden, **one full bit/sign** when exposed. These are costs of the fresh block, in addition to the context bit. A policy optimized separately for the two possible incoming hidden modes would falsely suggest that no memory is ever needed.

**Credits cannot be averaged independently of evidence.** Give the controller one credit for two stages. Stage one draws a fair mode h' and incurs a fair binary cost k. Stage two requires exactly h' credits. In one experiment k=1−h', in the other k=h'. Both modes are perfectly inferable from the observed first cost using the known rule. The first experiment is always feasible. The second overspends with probability 1/2 despite the same marginal costs at both deadlines, identical expected total expenditure, identical immediate risk and equally informative signals considered apart from the ledger. Final credit and next mode must be a joint state.

**No silent private carry.** Suppose an initial experiment reveals a fair mode that stays valid. Declaring only one possible controller state after that experiment while permitting an uncharged flag to persist would change the α=.5 case into the α=0 case. The reset alphabet is an assumption with consequences, not a claim that arbitrary persistent memories can be ignored. A second query to the same old block or an observer who learns only part of a boundary is a different model.

## 6. A different exact composition rule when **all** boundaries are private

Move the order of information again. Keep the same finite resets, physical kernels and credit rules, but let the questioner fix **all** stages' inputs, lengths and requests in advance. There is no observation of intermediate states, outputs or labels by this questioner. It may choose an initial law p₁ from a prescribed finite list, with a separate total expected-loss bound for each. The controller still sees c at the boundary and z after the initial experiment. In this section every stage is hidden. The adversary cannot choose the next text after seeing a private learned mode. The suprema in Section 2 need not commute with this change.

For each stage use a compact convex nonempty set C_t of arrays W=(W_{cz}(u|x))_{c,z}. Each array contains the channels for **all incoming controller states and all realized transcripts together**. Readers u range over finite deterministic policies. Unreachable entries may be filled by constant channels. For a chosen target symbol x and task i, average r and P first against the corresponding W_{cz}(·|x), then against π_{hc}(z). Denote the resulting reward column and transition matrix on incoming mode pairs by r̄_t(W;x,i), P̄_t(W;x,i). Use a bad absorbing state for hard violations.

**Theorem G.** The fully private schedule is feasible exactly when common pre-input designs and such sets exist with:

* For every t and input law μ there is W∈C_t with max_{c,z} I_μ(X;U_{cz})≤R_t.
* For every allowed p₁, every sequence W_t∈C_t, every sequence x_t,i_t, the forward recursion

      p_{t+1} = p_t P̄_t(W_t;x_t,i_t),     total loss = Σ_t p_t r̄_t(W_t;x_t,i_t)

  satisfies that initial bound and has zero final bad mass.

The first condition is a rate constraint uniform over all supported contexts, but the empirical input type is **one common type** across mutually exclusive contexts of a given stage. Replacing C_t by the product of its separate projections can impose a stronger test than the actual information pattern.

**Necessity.** Fix t, length m and law μ. For each c,z force the target symbol to x at a uniform independent location and fill the remaining length-m positions independently from μ. Average the response-table distribution over those symbols, location and private randomness. Do this for every x, including μ-null symbols. The resulting entire array W^{m,μ} is well defined before selecting the task, because one reader specifies the procedure for every i. If the reader is randomized, sample a deterministic contingent plan; this cannot increase its mutual information. The single-stage hidden converse gives max_{c,z} I_μ≤B_{t,m}/m. The same argument applies to each reachable boundary state irrespective of how it was reached; under the reset nothing else survives.

Choose arbitrary such test lengths, laws, forced symbols and tasks independently across the stages. The forward recursion for their arrays is **exact** by independence of the current test block from incoming states, and by the reset. These are just mixtures of deterministic schedules; the actual policy must meet the stated criteria. For each t let

    C_t = intersection over N of closure(conv{W^{m,μ}: m≥N, μ arbitrary}).

These nested compact sets have nonempty intersection in the finite array simplex. For every fixed μ any limit point as m increases belongs to C_t and meets its rate by continuity. The test total and bad mass are multi-affine in separate stage arrays (each is used once in each term), so convexifying each collection independently and taking closure preserves the inequalities. This proves necessity.

**Sufficiency.** Use the unknown-horizon type-and-rounding construction of FAMILIES.md. At each stage, for each completed block type μ choose a whole array W from C_t meeting the rate, and implement the channel corresponding to the actual c,z. All incoming states use the same deterministic rule selecting that array. For an unfinished raw block implement any one fixed array in C_t directly at the stop. The target location is fixed independently of all states. Thus the effective array for the one queried block is common across c,z and the actual transitions follow the displayed forward recursion. Quantization of counts and within-block permutation preserve the exact single-coordinate channel, not only an average over blocks. Independent fresh randomization in each stage and the reset imply the bound. □

This is an optimization over subsets of finite-dimensional channel spaces, not an assertion of a small exact algorithm. With arbitrarily small positive **rate** slack, each C_t can be replaced by an inner polytope: take a finite sufficiently fine net inside C_t and its convex hull. Uniform continuity of mutual information on the finite input/output simplexes gives the rate claim; safety and expected-loss bounds remain exact since the replacement is a subset. The second test on polytopes needs only vertex arrays by multi-affinity. A common raw test across contexts still matters.

**Why the two protocols are different.** Let a fresh fair hidden mode h' be drawn after the first stage. In the second stage one of two tasks is named. Its inevitable loss is the indicator that the named task equals h'; actions are irrelevant. A completely precommitted schedule has value 1/2. A questioner informed at the boundary has value 1. Thus passing a scalar worst suffix in the private model can overcharge by a factor of two even without a memory restriction. Conversely averaging away the mode is unsafe under boundary adaptation.

## 7. Scope and background

Sections 2 and 6 do not cover arbitrary partial boundary observation, uncharged past-state carry, a second query to the same block or an observer adapting the current input after seeing labels. No weak-audit composition is assumed: a proxy for immediate risk need not reveal continuation-adjusted risk. The finite contracts and controller-state caps are chosen model primitives; theorems apply for any specified finite T and these caps. The fixed-state recursion is related to classical [finite-horizon partial observation](https://pubsonline.informs.org/doi/10.1287/opre.21.5.1071), [comparison of experiments](https://doi.org/10.1214/aoms/1177729032), and [state equivalence in Markov decision processes](https://www.sciencedirect.com/science/article/pii/S0004370202003764). The local channel and covering rates come from FAMILIES.md, which also gives the type-covering background. The distinction here is between the two information orders and hard finite carry for growing delayed-query blocks. No claim of priority, unrestricted universality or field validation is made.

For finite checks run **compose_replay.py**. It tests the scalar optimum with rational enclosures, exhausts a finite randomized two-stage controller, compares equal-marginal learning experiments, checks hard-budget violations and verifies multi-affine composition on an independent finite family. It does not prove the asymptotic converses.
