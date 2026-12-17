# Between private and public deadlines: a common composition law

This appendix extends both information orders of **COMPOSE.md**. Each boundary may reveal **an arbitrary finite signal** to the questioner. Within each fresh block the label can be private, or the questioner can see the incoming controller state, pre-input transcript and current checkpoint and choose only **when** to stop. Theorems F and G are limiting cases. The result is not about arbitrary reuse of the same old data, control with an unpriced private tape, or partial in-block monitoring.

## 1. State and signal contract

Use the finite T, fresh streams, one actual terminal query per stage, controller reset alphabet c, incoming hidden mode h, pre-input experiment z, hard credit support and local readers of COMPOSE.md. Let s=(h,c). A fixed unknown world may be part of h. Conditional on h,c,z, the controller's private updating path for a fixed current stream is independent of h in this precise sense: its distribution is the same for all h supporting c,z. The controller receives no current candidate or audit until the stop. All information it may use in the next stage is in the new finite state c'. The environment cannot carry additional unmodeled state relevant to future outcomes.

At the end of a stage the joint kernel, including all paid and observed consequences, is now

    P^y_{s,z}(s'|x,i;u),     Σ_{y,s'} P^y_{s,z}(s'|x,i;u) = 1.

Here y is the complete new finite signal to the questioner and s' the successor pair. Include in y any post-stop answer, observed credit, action or realized loss available to that party. If the controller learns any of this for later use, record the relevant facts in c'. A hard violation is independently ruled out as described below. A successor pair fully determines future possibilities: even a previously observed transcript gives no extra prediction of the future once s' is specified. The current-block raw sequence and candidates are fixed before the pre-input experiment. They may be chosen using all **past** observations of the questioner, including y. An exposed stage reveals c,z and current checkpoint labels to the questioner after this commitment. It does not reveal h unless already inferable. A hidden stage reveals none of these. These choices are specified separately for each stage.

At entry, p is a nonnegative row of masses on the finite incoming pairs, representing the questioner's information. For a probability row, it knows p and not a sampled private pair. Use several initial rows to impose several initial requirements. If an initial signal is observed, evaluate and sum over its **unnormalized** conditional rows. This costs no storage in the controller: p is the test instrument's belief, not information delivered to the controller.

Choose common pre-input designs and reachable supersets S_t as in Theorem F. Require every entry in the initial supports. For any supported incoming pair, no bad or outside-successor transition may have positive probability; this is a support rule, not a penalty. In hidden stages enforce it in every array at every symbol/task. In exposed stages enforce it on every covered symbol of every positive-weight packet. This restriction is necessary even without public states: an input forcing a positive-probability violation at one reachable pair can be scheduled without identifying that pair in advance. It remains a violation if other paths are safe.

## 2. A common backward calculation

For each stage select **one** design independent of p and of the hidden incoming h. Reuse that design across all histories ending in the same controller state. Define nonnegative convex homogeneous functions F_t on the nonnegative mass rows, starting at F_{T+1}=0 or the linear function for a terminal charge. Interpret F_t(0)=0. The dimensions of these functions depend on the mode and carry alphabets, not on block lengths.

### Private current checkpoint

Choose a compact convex nonempty set C_t of joint arrays W=(W_{cz}(u|x)), with a finite deterministic reader alphabet. For each source law μ on the current alphabet there must be W∈C_t satisfying

    max_{c,z} I_μ(X;U_{cz}) ≤ R_t.                                            (1)

Average the local immediate loss and each signal-transition matrix first against W_{cz}(·|x) and then against π_{hc}(z), using the incoming row's c. Denote them by r̄(W;x,i) and P̄^y(W;x,i). Set

    F_t(p) = max_{W∈C_t, x,i} [ p r̄(W;x,i) + Σ_y F_{t+1}(p P̄^y(W;x,i)) ].         (2)

Only one array and one question enter the whole expression. Neither the next observation y nor the current private c,z selects that outer maximizing question.

### Exposed checkpoint and optional stopping

For every c,z permit finitely many **packets**. A packet consists of a covering hypergraph H on the current input alphabet, with log₂ τ*(H)≤R_t, and one randomized reader u_C for each cell C∈H. The controller selects a packet with probabilities λ_{cz,H} conditional only on c,z. It is sufficient to retain one packet per graph. Let D_{cz} be the diagonal matrix with entries 1_{s has controller state c} π_{hc}(z). Write r_z(x,i;u) and P_z^y(x,i;u) for the column and matrices prior to averaging the experiment, padding irrelevant rows by zero in the display. Use

    F_t(p) = Σ_{c,z,H} λ_{cz,H} max_{C∈H, x∈C, i}
              [ p D_{cz} r_z(x,i;u_C)
                + Σ_y F_{t+1}(p D_{cz} P_z^y(x,i;u_C)) ].                       (3)

A single selected cell must support its symbols and tasks in **all** supported modes. The order of maximum and sum changes between (2) and (3). Equation (3) is an exact **frontier certificate**; it need not be the actual value against every particular finite-prefix packet code. A questioner still precommits the candidate schedule. Being able to wait through arbitrarily long legal prefixes is what enforces the packet lower bound.

**Theorem H.** The stated rates and initial upper bounds on worst expected total losses are feasible under this signal contract if and only if common choices satisfying the support rules and (1)–(3) meet those bounds at entry. The same choices must work for all specified initial rows. The suprema are over bounded stopping rules; no controller knows the eventual stopping bounds.

The formulas are positively homogeneous and convex by induction. For example F_{t+1}(p P^y) is the probability of that signal times the continuation value on the normalized posterior, with zero-mass signals contributing zero. Thus no unjustified interchange of an expectation and a supremum is needed.

## 3. Proof

**Realization.** At hidden stages implement the exact single-coordinate channel of FAMILIES.md. Select an array by empirical type using the same type rule across all c,z; for an unfinished raw block implement any fixed feasible array. A fixed input, query and stop choose just one block. Conditional on the questioner's current history the selected array is common across incoming states. The posterior on the successor after signal y is proportional to p P̄^y. Therefore (2) upper bounds the current loss and all allowed continuations.

At exposed stages keep the selected graph tag, use a product-box cover from its fractional cover, and assign u_C to a coordinate in cell C. An unfinished raw symbol uses any cell containing it. Conditional on c,z and the chosen packet, the **entire** label trajectory for a fixed input has the same law across its supported h. Even selecting a time according to the observed labels gives no extra evidence about h beyond these variables. For an upper bound one may reveal the packet tag. Conditional on the observed history, the stop selects a cell, symbol and question, and the continuation after y is priced using the posterior in (3). Maximizing before averaging over packets gives the displayed upper bound. A graph tag costs a fixed number of bits. After the single terminal procedure reset to c'. Induction proves sufficiency for arbitrary adaptive strategies of the questioner, without passing the belief p to the controller.

**Converse: the actual suffix test.** Fix an attaining controller, including its common stage policies. For every artificial entry distribution p over the chosen reachable pairs, define A_t(p) as the supremum expected continuation loss when the questioner knows p. This is well-defined even at artificial rows that never occur under the prescribed initial law. The reset permits every suffix strategy from every public prefix. For a fixed suffix strategy its payoff is a column of losses conditional on each entry state. Let L_t be the closure of these columns. Then A_t(p)=max_{ℓ∈L_t} pℓ is continuous, convex and homogeneous. Losses are bounded and the columns are finite dimensional. We construct a single design with F_t(p)≤A_t(p) for **all** p by backward induction.

For a hidden stage use the test arrays W^{m,μ} of Section 6 of COMPOSE.md: force a symbol at an independent uniform target location, filling the rest iid from μ, for each c,z and even zero-mass symbols. Deterministic readers can be sampled from a mixed plan without increasing information. For any x,i and each signal y prescribe a suffix strategy with column ℓ_y independent of the other y's choice. This test is admissible; randomized raw blocks and positions are only averages of deterministic tests. It gives, for every p,

    p r̄(W;x,i) + Σ_y p P̄^y(W;x,i) ℓ_y ≤ A_t(p).

The inequality is affine in the entire array W. It persists under convex hulls and closure. Take the nested compact limit of closed convex hulls over m≥N and all μ, exactly as in Theorem G. This gives C_t satisfying (1). Maximizing over the separate successor columns gives Σ_y A_{t+1}(p P̄^y). By induction F_{t+1}≤A_{t+1}, proving (2) is bounded by A_t. This argument never presumes that the questioner could observe c,z within a hidden stage.

For an exposed stage start with any **finite** list of entry distributions p and any finite list of admissible suffix strategies. Regard each p as a possible virtual world. Its initial visible context is (c,z) with mass w=p D_{cz} 1. If w>0 the posterior on h is the corresponding normalized row. Enlarge each task i by a tuple of suffix strategies, one for each y. The observer may specify that tuple beforehand and actually follow the corresponding strategy after the stop. The controller is not told this extra index: restrict its local readers to use the same current decisions for every tuple at a given i. For a given tuple the normalized one-stage risk is the linear table

    [p D_{cz} r_z(x,i;u) + Σ_y p D_{cz} P_z^y(x,i;u) ℓ_y] / w.

The questioner need not know the sampled h. The controller's trajectory conditional on (c,z) is independent of the virtual world; integrating out h is legal. The bound for this virtual world is A_t(p). Augment the list by separate zero-cap bad-probability coordinates for every incoming pair. Rescale by a fixed upper bound on remaining charges if necessary. Apply the exposed converse of FAMILIES.md to these finite worlds and tasks. Its hypotheses hold because there is one real terminal decision in this stage, arbitrary delayed questions, no current feedback, and all retained state is counted.

Each resulting profile supplies a covering graph at rate R_t and a reader for each cell simultaneously meeting its profile bounds. Replacing its cap by the greatest of the displayed costs over its cells, tasks and tuples can only reduce the bound. Profiles using the **same graph** can be merged by averaging the corresponding readers cell by cell, since the maximum of affine functions is convex. No extra rate or loss is introduced. Thus one probability and one compact reader family per possible graph suffice for the entire finite list, with the required bounds for every listed p.

The set of possible graphs is finite. For each c,z use only graphs possessing safe readers and restrict each cell to its compact safe reader subset. Include zero graph weights if desired. The product of the finite probability simplexes and these compact sets is compact. Every finite set of the unnormalized inequalities has a common solution by the preceding finite-list construction. The inequalities are closed. The finite intersection property gives **one** choice satisfying them simultaneously for all p and all admissible suffix tuples. Closure of the bounded suffix columns now allows maximization separately for each y. This gives (3) with A_{t+1} in place of F_{t+1}, bounded by A_t(p). By induction (3) itself is bounded by A_t. This completes the proof. □

**Computational meaning.** As in Theorem G, hidden channel sets admit inner polytopes at arbitrarily small additional rate and no loss or safety slack. Replacing a set by a subset cannot increase (2). For a fixed such design every F_t is the maximum of finitely many linear forms: in (2) the convex maximum in W is attained at a vertex, and each successor form is selected separately by signal. Finite sums and maxima in (3) preserve the same representation. This is not a guarantee of a polynomial-time synthesis algorithm or of finitely many states for unbounded input blocks.

If y is always constant and every stage is private, (2) unfolds to the common arrays of Theorem G. If y reveals the exact successor pair, the suffix price reduces to a vector on separate successor pairs as in Theorem F. In neither case can information available only to the questioner be used to pick the controller's packet.

## 4. A prediction with a sharp change in the value of the questioner's information

The first deadline draws a fair difficult index h∈{0,1} and produces two conditionally independent signals: the controller gets c equal to h with error α, and the questioner gets y equal to h with error β. Here 0≤α,β≤1/2. The controller stores its single c bit, not y. The questioner knows y when it fixes the second stream and candidate schedule. Each new symbol consists of **two** arbitrary bits. The named bit i must be answered; a single free terminal sensor returns it exactly if i≠h and gives a blank if i=h. There is no other evidence. In the exposed variant the questioner sees c and the entire checkpoint **after** commitment and may decide when to stop. No additional h is revealed.

Write f(d)=1−H₂(d). At a rate R in bits per two-bit symbol, the exact hidden value is

    (1−β) min { (1−α)d_c + α d_o : f(d_c)+f(d_o)≤R,   0≤d_c,d_o≤1/2 }.          (4)

The subscript c denotes the coordinate named by the controller signal, o the other. For the lower bound, let the questioner request i=y on an independent uniform input. Conditional on a controller signal, the fair independent coordinates have mean posterior errors d_c,d_o satisfying the displayed constraint by subadditivity of conditional entropy and Jensen. The h=i cases carry weights (1−β)(1−α) and (1−β)α. The label does not know y. The same lower bound applies for either c. Conversely use an independent binary symmetric fallback channel for each coordinate with these two distortions. For any input law its mutual information is at most the sum of the two capacities; pointwise errors are the named distortions. Conditioning on y, the most likely difficult index is y. This gives (4) for every stream and candidate.

The exact exposed value is instead

    0≤R<1:        [1−min(α,β)]/2,
    1≤R<2:        α/2,
    R≥2:          0.                                                       (5)

For R<1 every packet has a cell of size at least three: if all cells have size at most two, four unit coverage constraints require total weight at least two. A cell of size three contains both bit values in both coordinates. A common fallback on that cell therefore pays at least half the posterior mass of the more likely difficult index given c,y. Fair guessing both coordinates on blank meets the bound. The best single estimate of h from two independent symmetric binary signals uses the more reliable one, with error min(α,β), including ties. This proves the first line.

Below rate two every packet has a cell containing at least two symbols. Pick one changing coordinate i of such a cell **for this packet**, independently of y. The observer's maximization pays at least half the joint mass of h=i for that packet. Summing over y, the controller's packet choice can depend on c but not on y, so this mass conditional on c is at least α. Storing exactly the coordinate named by c and guessing the other on blank meets the bound. At rate two both are stored. This proves (5). The fact that the observer can exploit the adverse coordinate by timing a precommitted sequence, without choosing the question after seeing private state, is furnished by the exposed converse, not by granting a stronger question-selection right.

Consequently one retained bit per new symbol makes further changes in the questioner's signal quality irrelevant in the exposed model. In the hidden model its factor 1−β remains whenever the minimized distortion is positive. For α=1/4, β=2/5 and R=1, (4) is approximately .05045590 and (5) is .125. At the hidden optimum H₂'(d_c)=3 H₂'(d_o), so d_c=d_o³/[d_o³+(1−d_o)³], with f(d_c)+f(d_o)=1. Strict convexity of f on (0,1/2) and the supporting tangent establish optimality. See **signals_replay.py** for rational enclosures and an exhaustive fractional-cover calculation over the four-symbol families.

The support-function step is related to classical [finite-horizon partial observation](https://pubsonline.informs.org/doi/10.1287/opre.21.5.1071). This appendix replaces the ordinary fixed observation action with a private channel-covering family or an exposed packet carrying an arbitrary delayed block. It is not a claim of priority or a statement about a continuous electromagnetic signal source.
