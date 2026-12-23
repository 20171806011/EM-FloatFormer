# R55: Ternary projective four-record case has no adaptive-write savings

## Finite exact result

Use R54's physical model: q=3, r=2 charged field-symbol slots, L=4 arrivals, a known aligned terminal recovery, and exact correction of any two or fewer erased inputs from the trusted remainder and final slots. At each tick know the new symbol, may read old slots adaptively, and may retain or choose at most one physical slot to overwrite. No free old-slot comparator, payload-bearing side/control state, write-address log, previous raw replay or reset between records. Costs count prior register reads only. The **minimum worst prior reads is four**. Adaptively choosing *which* slot to write, even for an arbitrary nonlinear protocol and adaptive queries, does not improve the worst count in this first ternary projective case. The proof below is a complete finite certified search with a small analytic reduction, not an inference from a solver cutoff. No claim is made about uniform expected optimum or larger q/r/L. Binary r=2,L=4 is not a comparable read problem: four-input binary endpoint fibers would require a pair of orthogonal binary Latin squares, which do not exist (the only binary Latin squares are the parity square and its complement).

An exact four-read upper is concrete. Store A=x₁, then B=x₂+A, then A←A+x₃+B, then B←B+x₄, all modulo 3. Read count 0+1+2+1. The final coefficient columns are (2,1),(1,1),(1,0),(0,1), pairwise independent over F₃. This is also an instance of R52's projective q+1 construction.

## Reduction 1: budget and reachable maps

At t=2 the three-by-three earlier prefix inputs must fill the nine physical states bijectively (fix later inputs and erase the two prefix inputs). For fixed x₃ or x₄, the update is a permutation of all nine states, by the same earlier-pair exactness. In every particular pre-state, varying the current symbol has distinct post-states, because the current symbol can be erased alone. At t>2 a fallback value forcing real change always exists. A changed slot must have been read: if not, the other old state differing only in that slot is reachable, sees the same adaptive responses, and receives the same overwrite, contradicting permutation. These facts from R54 still apply with optional retain.

If worst reads ≤3, no early prefix can have already spent two, since each of the remaining two ticks can force at least one read in succession. Tick 1 reads only known constants. At tick 2, for a fixed current symbol b, the first query choice is independent of the unseen x₁; the induced mapping of the three reachable states must be permitted either with zero reads or with a single old-slot query and one allowed action selected by its answer. An action is retain or overwrite one coordinate with a specified constant. Enumerate the distinct first-input states in the radius-one ball of initialized (0,0); then all three-output maps for each b with k=0 or 1 minimum reads, and join triples if the nine outputs are distinct. These yield a complete list of prefix bijections F(a,b) and cheap/expensive t=2 cost masks; recording the *minimum* cost loses no lower-bound case.

At t=3, for each fixed c, write the induced permutation P_c of the 3×3 grid. It belongs to the rook alphabet: each image shares at least one coordinate with its input. In general, a nonidentity full-state permutation cannot be implemented by a no-read action, as a constant overwrite of a full slot isn't injective. Any adaptive read tree for a fixed c therefore first queries one coordinate (same beginning for all states). In each of its three fibers, if a constant action implements all outputs, one read suffices there; otherwise a second read is necessary and sufficient to know the grid state. This produces one feasible minimum read-vector for each first-axis choice (identity has zero). Every candidate with worst≤3 must allow a choice for P_0,P_1,P_2 such that on every prefix/c the t=2 plus t=3 read count is ≤2, since t=4 can then force one changed-slot read. This is a necessary condition; the search even permits unlimited terminal reads after this filter.

## Reduction 2: classify terminal codes independent of register labeling

In each final state's fiber, every trusted pair of input coordinates occurs once. Indeed fix the trusted pair and vary the other two: their nine assignments must reach distinct states and fill all nine. Hence each fiber is an OA(9,4,3,2): for every (a,b)=(x₁,x₂), its corresponding c,d form two orthogonal Latin squares. Over F₃ every permutation of three symbols is affine with nonzero slope. If two rows of a Latin square have different slopes in b they coincide at some b, contradicting the column condition. Thus their slopes agree, and row offsets as a permutation of a are affine. Similarly for the other square. Orthogonality is exactly nonzero determinant of the 2×2 slope matrix with all entries nonzero. There are eight such slope matrices with ±1 entries. So each terminal fiber is a plane:

    (c,d) = M (a,b) + offset.

Label the nine states canonically by their offsets (the c,d values for a=b=0); physical labels later may be any permutation. Two distinct slope types may appear in the same partition only if their difference is singular; otherwise planes intersect for any pair of offsets. Their determinant condition means the sign products agree, so distinct candidates differ in two or four entries. Four gives invertible difference; two give singular difference only if the changed entries share a row or column. Thus the rank-one adjacencies are flipping one whole row or column, with no triangles: from a slope matrix, two different single flips either differ in all entries or in opposite diagonal positions. There can be at most two slope types in one partition.

For two types the difference has rank one. Fibers from different types intersect iff their offset difference lies in the image line of that difference. Therefore all three offsets in each of the three cosets of that line must use the same slope type. Conversely any such assignment gives disjoint planes, hence a partition. This yields 8 constant-type and 16×6 mixed-type canonical endpoint partitions, total 104; the 16 rank-one unordered pairs can be directly enumerated. Code state is the corresponding offset label. Let G_(c,d) be the resulting permutation from (a,b) to this offset.

Composition imposes a second necessary condition. With a physical offset relabeling Y, the update maps obey Y G_(c,d)=Q_d P_c F. Thus T_d=G_(c,d) G_(c,0)^{-1} must be independent of c. Thirty-two of the 104 partitions pass this check. This finite filtering makes no assumption of linear register updates; the affine statement is a theorem **about terminal fibers only** at alphabet three.

## Reduction 3: remove unknown output relabeling and certify all failures

Given a legal prefix F and candidate endpoint G, enumerate each possible rook permutation P_0 as the transition for x₃=0. Then K=P_0 F G_(0,0)^{-1} is determined, and P_c=K G_(c,0) F^{-1} for every c; check each is a rook permutation. The unknown relabeling satisfies Y=Q_0 K, so

    Q_d = Q_0 K T_d K^{-1}.

For terminal displacement ≤1, Q_0(z) must lie in the intersection of radius-one balls about (K T_d K^{-1})^{-1}(z) for all d. Hence Q_0 exists **only if** the resulting allowed-position graph has a perfect matching. This ignores terminal read costs, a safe relaxation for the lower. For every candidate surviving the middle read-budget check, a single row or two-row set already violates Hall: its allowed-output union is smaller. This rules out a terminal solution even if it reads both registers freely then. It is not merely a failure to synthesize a low-read last decision tree.

## Exact enumeration and reproducibility

All physical state labels are the nine pairs of ternary slot values. The C++ search enumerates 47,232 distinct pairs (F, early-cost-mask). Reduce by the proved symmetries: independently relabel a and b as three input symbols, exchange physical axes, and swap the two nonzero values independently in each physical axis (so initialized 00 stays fixed). These transformations preserve one-slot moves, prior-read counts and all erasure correctness. This gives 177 representatives; future input and terminal state relabeling are not inadvertently fixed by this quotient, because G is enumerated for each F and all offsets→physical maps factor through K and Q_0 as above.

There are 2,720 rook permutations on the nine grid states; compare 177×32×2720=15,406,080 possibilities. Exactly 192 pass existing P_c locality and the necessary t=2 plus t=3 budget, and every one has terminal Hall deficiency (96 have an empty allowed row; 96 have a deficient pair without empty rows). Thus no cap-three route exists. The source has no timeout and checks a necessary superset of possible protocols, retaining valid anytime adaptive prior reads. Deliberate duplicate initial realisms or a prefix cost mask dominated by another cannot exclude a solution.

Run:

    g++ -O3 -std=c++17 search.cpp -o /tmp/ternary-search
    /tmp/ternary-search terminal_hall.jsonl > audit.json
    python3 verify.py

The checked artifact includes the 192 Hall records. The independent verifier reconstructs all 104/32 endpoint partitions by genuinely enumerating ternary Latin patterns and slope/coset relations, and recomputes each listed Hall set from its endpoint and prefix parameters. It separately solves all trusted-mask outputs for the explicit four-read schedule. The C++ source supplies exhaustive *coverage* of prefix/middle candidates; the saved Hall records are explicit terminal obstructions, not by themselves a coverage proof. Finite exact scope only; no general q-ary adaptive-address lower, hardware/RF, or energy interpretation.
