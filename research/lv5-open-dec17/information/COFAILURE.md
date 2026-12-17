# When two sensors fail together: co-failure graphs, short repairs and charged randomness

## Results

A pilot's marginal failure probabilities do not determine what an agent can erase. Take the same $k$ tracks with the same probability $2/k$ that any particular track fails. If failure pairs form a perfect matching, one can retain $\Theta_\epsilon(nk/\min(r+1,k))$ bits. If any pair can fail, under the same observation budget the answer is
\[
 \Theta_\epsilon\!\left(\frac{nk}{\min(r+1,k)}+1+\log_2\log_2 k\right)
\]
for every fixed positive per-query error bound $\epsilon<1/2$. These orders hold even against adaptive readers. The logarithmic-in-logarithm term counts the cost of coordinating the encoder and decoder's randomness; free common coins can remove it. A fully zero-error problem has a different law: for one frame and all surviving tracks available, the retained width is exactly $\lceil\log_2(\chi(G)+1)\rceil$, where $G$ is the graph of possible co-failures after deleting isolated tracks.

**Scope.** This is a single-query finite-track memory/measurement theorem, not a general theorem for active experiments that alter the environment. Software tests below are mathematical/constructive, not neural training or physical waveforms.

## 1. Protocol

There are $n\ge1$ frames, $k\ge2$ binary tracks, and an arbitrary initial payload $x\in\{0,1\}^{n\times k}$. The fixed world is an unordered pair $F=\{i,j\}$ from the nonempty edge set of a public simple graph $G$ on the $k$ tracks. Neither the archive nor the original encoder coins depend on $F$. After sealing, both tracks in $F$ are inaccessible. The decoder learns $F$ and a target cell, and can read the original bit directly if its track survives. For a lost cell it may read at most $r\ge0$ distinct surviving bits on any track/time, possibly adaptively. No query into failed tracks can reveal a value. When $r=0$, the healthy cell's direct read is part of the target menu, not an orphan side probe.

The risk requirement is $\max_{x,F,a}\Pr(\widehat x_a\ne x_a)\le\epsilon$ for one late query. It is not an average over the tested graph or over simultaneous queries. World, payload and target are selected without seeing the private coins. Persistent memory is at most $B$ bits ($2^B$ labels); all data-dependent state and any random seed surviving the seal count. Public codebooks are fixed and independent of the world and archive. A read after the seal uses fresh private randomness unless communicating through the counted label. There is no free clock, uncharged shared seed, payload-dependent address side channel, or repeated-query protocol.

We add an **early** pilot in Section 6 only. Arbitrarily write $\epsilon=0$ for zero-error results. With a finite archive and finite task/world set, zero-error randomisation does not improve a fixed-width code over a deterministic code: fix all private tapes simultaneously outside the finite union of null error sets. When lower-bounding contributions of nonisolated tracks, the outside values can be granted and fixed. Isolated tracks need never be encoded because queries to them directly return the surviving bit.

## 2. Full-read boundary: graph colour and the randomness transition

Let $G'$ be the induced graph on nonisolated tracks, and set $\chi=\chi(G')$. Its edges are precisely the supported pairs. Suppose the reader is given every surviving bit (or can make the required full reads). We begin with $n=1$.

**Zero-error law.** The minimum is exactly
\[
 B_0=\lceil\log_2(\chi+1)\rceil.
\]
For necessity fix the zero archive and let $e_i$ be the unit-vector archive of every nonisolated track $i$. For an edge $\{i,j\}$ and target $i$, $e_i$ and $e_j$ have the same surviving coordinates but opposite target bits, so their messages differ. The same applies to $0$ and $e_i$ for any $i$ incident to an edge. Thus the unit-vector messages form a proper colouring of $G'$ with none equal to the all-zero input message. For sufficiency give every colour a distinct **nonzero** column in $\mathbb F_2^{B_0}$ and store the XOR of columns corresponding to ones. Remove known surviving contributions. Two distinct nonzero binary columns are linearly independent, determining both missing bits. A column of all zeros cannot serve a track that can fail. If there are no edges define required memory as zero.

**Positive-error law.** With private coins, counted state and fixed $0<\epsilon<1/2$,
\[
 B_\epsilon=\log_2\log_2\chi+O_\epsilon(1),\qquad n=1.
\]
The exact ceiling and small isolated cases are not asserted at positive error.

Here is a quantitative lower bound, valid even for restricted or adaptive readers and for $n>1$ by placing each unit archive at one chosen time. Grant the reader the full surviving values; this only helps. Let $P_i$ be the unconditional distribution of **the entire counted message** on archive $e_i$. For $\{i,j\}\in G'$ the decoder observing the fixed common side values, $F=\{i,j\}$ and the query $i$ distinguishes $e_i$ versus $e_j$ with each error at most $\epsilon$. Its output is a binary (possibly stochastic) test of the message, so
\[
 \operatorname{TV}(P_i,P_j)\ge \Delta:=1-2\epsilon.
\]
This statement does not condition on a seed: any coupled state shared with the decoder is part of $M$, and decoder-private coins are independent of the input conditional on its visible state. Adaptive input probes cannot distinguish these two archives by themselves because all lawful side values agree.

Write $Q=2^B$ and $T=\lceil Q/\Delta\rceil$. Quantise $P_i$ into a tuple of nonnegative integers $(\lfloor T P_i(m)\rfloor)_m$ of total at most $T$. If two tuples agree then their TV distance is at most $Q/(2T)\le\Delta/2$. The tuples are a proper colouring of $G'$. The number of tuples is at most
\[
 {T+Q\choose Q}\le [e(2+1/\Delta)]^Q
\]
by the count of integer compositions and a binomial bound. In particular $B\ge\log_2\log_2\chi-\log_2\log_2[e(2+1/\Delta)]$. A coordinate mesh counted as all independent grid points is not sufficiently sharp; the total-mass constraint is essential for this proof.

For the upper bound take a proper $\chi$-colouring. Pick a fixed palette of $h\ge\lceil1/\epsilon\rceil$ distinct nonzero binary columns. A random map from the $\chi$ colours to this palette has pair collision probability $1/h\le\epsilon$. Independently sample
\[
 J=\left\lceil\frac{\ln {\,\chi\choose2}+1}{2\epsilon^2}\right\rceil
\]
maps; Hoeffding and a union bound show the existence of a public list in which every distinct colour pair collides on at most $2\epsilon$ of entries. Independently choose an index uniformly, **retain** its $\lceil\log_2 J\rceil$ bits and the resulting syndrome of width $\lceil\log_2(h+1)\rceil$. When the two columns differ, solve exactly; when they coincide, use a fresh fair guess for the queried bit. (The known parity can be used for correlated guesses if desired; we assert marginal risk only.) Thus the total error is at most $\epsilon$ on every input, target and edge. A public random roster sampled afresh for free at the reader would be a different model, and would give a constant-width sketch for $n=1$. Fixing a bad high-collision partition or hash does not substitute for either mode.

**Several frames with full reads.** For zero error, vary any one whole track from zero across its $q-1$ nonzero $q=2^n$ words. Such labels properly colour the graph $G'[K_{q-1}]$ (replace each track by a clique of alternatives, connect all pairs of alternatives across each edge). None may use the all-zero label. The labels of all $q^2$ inputs supported on one failing pair must also differ on that pair, so
\[
 B_0\ge\max\{2n,\lceil\log_2(\chi(G'[K_{q-1}])+1)\rceil\}.
\]
This is a multicolouring lower bound, not an equality for every graph. As a general upper bound take a $\chi$-colouring, set $t=\max(n,\lceil\log_2(\chi-1)\rceil)$, and choose an injective $\mathbb F_2$-linear map $\iota:\mathbb F_2^n\to\mathbb F_{2^t}$. In $\mathbb F_2^n\times\mathbb F_{2^t}$ use the graph subspaces $(v,a\iota(v))$ for distinct field elements $a$ and optionally one vertical copy of $\mathbb F_2^n$. Two different subspaces intersect only in zero. The sum of all per-track contributions, of width $n+t$, uniquely separates both missing words after subtracting the surviving contributions. In particular $\chi\le2^n+1$ gives exactly $2n$ zero-error bits. Calculation can be streaming, but reads and field operations are not an energy or latency claim.

For fixed positive error and full reads the pointwise minimum for any nonempty co-failure graph is $\Theta_\epsilon(n+1+\log_2\log_2\chi)$: the TV-colour bound holds, and so does $2n[1-h_2(\epsilon)]$ by choosing a fixed edge, granting survivors, and Fano on its independent uniform payload bits. For an upper bound, use the same roster index and per-frame binary syndromes; the short syndrome length is fixed in $\epsilon$. All rows use the same draw, which can correlate joint failures.

### Smallest equal-marginal separation

On $k=4$, choose $F$ uniformly from a perfect matching, or uniformly from all edges of $K_4$. Both give $\Pr(i\in F)=1/2$ for every track; the guarantees remain worst over supported edges. For full surviving reads, the two optima are respectively 2 and 3 bits. For $k\le3$, the marginal vector uniquely determines pair probabilities (for $k=3$, $p_{12}=(m_1+m_2-m_3)/2$ and cyclic permutations). Thus four tracks are minimal for this type of failure of marginal summaries. For even $k$ with one frame the same two experiments give exact zero-error widths 2 and $\lceil\log_2(k+1)\rceil$.

## 3. Main finite-read result: a matching order for all $r$

Let $k$ be even for the matching comparison, let $s_*=\min(r+1,k)$, and let $0<\epsilon<1/2$ be fixed. For the complete co-failure graph, and for the perfect-matching co-failure graph, respectively:
\[
\begin{aligned}
 B_{\rm all} &=\Theta_\epsilon\big(nk/s_*+1+\log_2\log_2 k\big),\\
 B_{\rm match} &=\Theta_\epsilon(nk/s_*).
\end{aligned}
\]
Both assume the **same** read budget $r$ even when it is much less than $n(k-2)$. The complete-graph assertion does not require even $k$. Constants depend only on $\epsilon$, not on $n,r,k$.

**Local-information lower bound (both graphs).** Denote $N=nk$ and test the encoder on independent fair bits. Every track has an incident failure edge. For each cell $a$ choose one fixed hypothetical failure pair containing its track and simulate that reader with an independent tape. For each fixed full payload, message and tape, remove repeated queries and pad the adaptive path with ignored distinct non-target coordinates to $t=\min(r,N-1)$. These proof-only coordinates may include failed cells; no actual reader is granted those values. A fresh uniform permutation of the $N$ cells puts all those helpers before the target with probability $1/(t+1)$, independently of the error for that fixed payload/tape. The event is visible from the prefix: simulate against known preceding values until the first unavailable query, including the ignored padding. Until that abort the replay matches the actual path. On successful replay the true reader's estimate is available. By the entropy chain rule and binary Fano, summing over target memberships and averaging over orders gives
\[
 B\ge \frac{N}{t+1}\,[1-h_2(\epsilon)].
\]
One may also reveal the fixed random tapes and the independent permutation when taking conditional entropy. The success probability is **not** constant at each chain rank (the first rank can never succeed if $r>0$); averaging is over each target's position. See the first-round proof for the explicit conditional entropy calculation and kernel checked adaptive-tree replay. For $r>k-1$ use also the $2n[1-h_2(\epsilon)]$ lower bound from any fixed edge; these together imply $\Omega_\epsilon(nk/s_*)$. The complete graph has $\chi=k$, so Section 2 adds $\log_2\log_2 k-O_\epsilon(1)$: combine by maximum to get a lower bound up to a constant on the sum, using $nk/s_*\ge1$ at small $k$.

**Complete-graph upper bound (works even for any subset of the pairs).** Set $s=\min(r+1,\,1+\lfloor\epsilon(k-1)\rfloor)$. Partition the tracks by a random uniform permutation cut into consecutive groups of size at most $s$. A fixed pair is in the same group with probability at most $(s-1)/(k-1)\le\epsilon$. Independently draw $J=\lceil(\ln\binom{k}{2}+1)/(2\epsilon^2)\rceil$ layouts. With positive probability every pair collides on at most $2\epsilon$ of layouts (Hoeffding and union bound). Fix such a public roster. The encoder chooses an independent uniform index, retains it, and stores the XOR within every group in every frame. If the two failures fall in distinct groups, the missing cell is recovered by its group parity and at most $s-1$ actual reads in that same frame. If in one group, guess the target bit fairly. No original sample ever leaves the declared access model. Total width
\[
 n\left\lceil\frac{k}{s}\right\rceil+\lceil\log_2 J\rceil
\]
and risk at most $\epsilon$ pointwise. Since $s\ge(\epsilon/2)s_*$, this establishes the upper order; when $s=1$ one can of course omit the index. The layout proof also shows exactly how a **free** shared random tape changes the law: no roster index need be retained, and $s$ can be made even larger with the same error bound. A free shared tape is not permitted in our theorem.

**Matching upper bound.** Split tracks into two halves by placing endpoints of each possible failure pair in distinct halves. In each half divide into groups of size at most $r+1$, store parities. At most one track per half can disappear. Hence $2n\lceil (k/2)/(r+1)\rceil$ bits suffice with **zero** error and no seed. The same construction applies to any bipartite supported graph using its two colour classes; the rounded size bound then depends on class sizes.

**Consequences.** At broad read budgets $r\ge k-2$ and fixed $n$, equal marginals conceal a $\Theta_\epsilon(\log\log k)$ factor even with randomised retention and fixed positive error. In a locality-dominated regime $nk/(r+1)\gg\log\log k$, the same two graphs have the same order; the graph itself does not make all model comparisons separate. At $n=1$, exact zero-error memory instead separates by $\Theta(\log k)$ with full surviving reads. No use has been made of an adversary choosing $F$ after observing the seed.

## 4. Exact local boundary at one side read

The following sharp zero-error rule specialises the separate menu/packing viewpoint to two-track failures. It covers arbitrary $n$ and tracks repeated across different frames.

For the $N'=n|V(G')|$ coordinates of nonisolated tracks, call a **pair** of coordinates legal for grouping if their tracks are distinct and do **not** share an edge of $G'$. Call a **triple** legal if its three tracks are distinct. Let $\Gamma$ be the maximum number of disjoint legal pairs and triples. Then at $r=1$,
\[
 B_0=N'-\Gamma .
\]
On each chosen group of size $d$ save $d-1$ XORs relative to one fixed group coordinate. For any failed target at least one other group coordinate is on a surviving track; reading that one suffices to recover the target using the saved XORs. Singletons are stored directly.

Conversely fix the easily read isolated-track bits and a message fibre. Each coordinate restricts to a Boolean function of the possible payloads in the fibre. Remove the constant functions and form equivalence classes of the rest under equality or bit complement. For a nonconstant coordinate $a$ and any possible failure pair containing its track, a zero-error one-bit query cannot depend on an earlier value (there is none). It can only use a single surviving nonconstant coordinate function, equal to or complementary to $a$: the other unary Boolean functions are constant. Thus the track support of each equivalence class is not contained in any possible failure pair. It contains a legal pair or three distinct tracks. Choose one such group per class. The choices are disjoint, so the number of nonconstant classes is at most $\Gamma$. At most one independent free bit per class can vary within the fibre; there are at most $2^\Gamma$ payloads in it. The $2^{N'}$ possible inputs imply the claimed width. The proof uses no assumption of linearity or predetermined global partition by the arbitrary encoder.

**There is a polynomial-time packing formulation in the explicit $N'$-coordinate description.** Fix numbers $p$ of pairs and $t$ of triples. Each allowable pair is an edge between coordinate copies of the complement graph. After a size-$p$ matching let $b_i$ be the unpaired copies of track $i$. There are $t$ disjoint triples of distinct tracks exactly when $\sum_i\min(b_i,t)\ge3t$. For necessity count useful copies. For sufficiency send unit edges from each track to each of $t$ proposed triples with supply $b_i$ per track and demand 3 per triple. Every subset of $a\le t$ triples has available capacity $\sum_i\min(b_i,a)\ge (a/t)\sum_i\min(b_i,t)\ge3a$, so max-flow integrality yields triples. The case $t=0$ is immediate. To optimise the matching assign zero endpoint cost to the first $(n-t)_+$ copies of each track and unit cost to the others. The minimum cost among copies realising degrees $d_i=n-b_i$ is $\sum_i\max(0,d_i-(n-t)_+)$; same-track copies have interchangeable neighbourhoods. The target criterion is therefore a min-cost size-$p$ matching with budget $|V(G')|\min(n,t)-3t$. Add $N'-2p$ dummy vertices with no mutual edges and zero-cost edges to every original vertex to reduce the size-$p$ problem to min-cost perfect matching. Search all $p,t$ within the obvious finite bounds. This is polynomial in the number of explicit coordinate copies, not a promising algorithm to compress every real sensor archive.

**A greedy counterexample.** At $n=2,k=4$ with only $C$–$D$ legal as a pair, a largest safe-pair matching puts both $C$ and both $D$ copies into two pairs. The four remaining $A,B$ copies cannot make a legal triple. Using just one safe pair permits two triples $\{A,B,C\},\{A,B,D\}$ instead: three groups, not two. For the complete graph, legal groups are triples only, and $k\ge3$ cyclic track grouping gives $\Gamma=\lfloor nk/3\rfloor$. In particular at multiples of six, perfect matching and complete co-failure require respectively $nk/2$ and $2nk/3$ bits with one side read.

## 5. A two-read exact separation with no seed

Let $n=1,k=6,r=2$. The two equally marginal failure experiments use exactly 2 bits (perfect matching) and exactly 3 bits (complete graph).
* For the perfect matching use the two parity groups of three tracks described in Section 3. Any fixed failing pair already requires two bits in the zero-error model.
* For the complete graph, identify the six data tracks with the six edges of an auxiliary $K_4$. Store the XOR at each vertex of its three incident edge bits, keeping only three vertex checks (the fourth is the XOR of the others). Two distinct edges are not both incident at every endpoint of the target edge. Choose a target endpoint not touched by the other failing edge; read its two other live edges and recover by parity. Three bits are necessary even with four side probes by the full-read chromatic lower bound.

Thus an intervention allowing only two genuine side reads already exhibits a strict difference. A single parity grouping fails whenever both bad tracks share a parity group: flipping both hidden bits leaves the parity and every live bit unchanged. That negative control allows all other live reads, not just the two intended by the baseline.

## 6. What early pilots can change

### Known pair versus early reveal-or-null

To isolate timing, let the pilot truthfully reveal $F$ with probability $1-p$, and otherwise output the same null for every world. The pilot draw is independent of the payload and private coins. The same pair is always announced again to the reader after sealing. Pilot-after-seal is therefore redundant. Pilot-before-seal can support a different encoding.

Let $B_{\rm blind}(\eta)$ denote the worst-case memory width in the uncalibrated problem at error $\eta$. For $p>2\epsilon$, the early-pilot optimum satisfies
\[
 B_{\rm blind}(\epsilon/p) \ \le\ B_{\rm early}\
 \le 1+\max(2n,B_{\rm blind}(\epsilon/p)).
\]
For necessity, condition on the null event, which has the same probability $p$ in each world. The nonnegative conditional errors imply blind per-query error at most $\epsilon/p$, and a fixed-width message must accommodate that branch. The upper bound uses a counted 1-bit mode, then either the $2n$ true missing bits or the private-coin blind code. The actual pair supplied at query time identifies which raw bits were retained on the informative branch. For $p\le 2\epsilon$ the blind branch may instead retain nothing and guess fairly, giving $B_{\rm early}\le1+2n$ for **every** graph and $r$ while still respecting the original error tolerance. At every $p$, granting full early information and all survivors shows $B_{\rm early}\ge2n[1-h_2(\epsilon)]$ for a nonempty graph. For $K_k$ at fixed $p>2\epsilon$ the blind term has the scaling in Section 3. This is an exact error-allocation threshold for the specified pilot, not a universal statement about posterior modes. At $p=2\epsilon$ the all-guess null branch meets the tolerance exactly.

### More general finite pilot, full survivors (supplementary bounds)

Let $P(z\mid F)$ be any finite early pilot channel independent of $x$, with $n=1$ and full surviving information. For $\gamma\ge0$ define $\chi_\gamma(P)$ to be the least common palette size for deterministic colourings $c_z$ such that every edge $F=\{i,j\}$ obeys
\[
 \sum_z P(z\mid F)\mathbf 1\{c_z(i)=c_z(j)\}\le\gamma.
\]
It is a weighted incompatibility quantity; a hard treatment of all support edges is generally not necessary at positive error.

For a lower bound give $z$ freely to the decoder. On unit histories $e_i,e_j$ the TV distance of the joint distributions of $(z,M)$ is at least $1-2\epsilon$ along this edge. Because $z$ has the same law in both histories, this is the $P(z\mid F)$-weighted mean of conditional TV distances. Quantise each conditional message distribution into a composition cell with within-cell TV at most $\delta\in(0,1)$, as in Section 2 with mesh $T=\lceil Q/\delta\rceil$. On same-colour events the distance is at most $\delta$; elsewhere it is at most 1. Thus $\chi_{2\epsilon/(1-\delta)}(P)\le[e(2+1/\delta)]^{2^B}$. This may be vacuous if $2\epsilon/(1-\delta)\ge1$.

For a constructive upper bound use such colourings for any $\gamma<2\epsilon$, send $z$ (counted) and use one **counted** randomised roster of hash-to-syndrome columns for the common palette. Choose pair collision on distinct colours at most $\alpha=(2\epsilon-\gamma)/(1-\gamma)>0$. Total coincidence is at most $\gamma+(1-\gamma)\alpha=2\epsilon$. This is an upper bound of $\lceil\log_2|\mathcal Z|\rceil+\log_2\log_2\max(2,\chi_\gamma(P))+O_\alpha(1)$. For zero slack one may use distinct columns directly with width logarithmic in the palette size, not a doubly logarithmic claim. We do not assert equality, particularly when the two relaxed colour counts differ or the cost of retaining $z$ dominates.

## 7. Verification and scope

Before executing the main test file, specify the cases in **COFAILURE_PREDICTIONS.md**. Reproduce with Python 3.10+ standard library and Lean 4.19.0:

~~~sh
python3 cofailure_audit.py > replay.json
cmp cofailure_audit.json replay.json
lean -t 0 Cofailure.lean
~~~

* The direct full-read test exhausts 64 graphs on four tracks and 30 selected five-track graphs. It builds the payload confusion graphs directly (at most 32 vertices), uses a graph colouring solver at the two power-of-two thresholds, and independently exercises 15,168 recovered bits. An exact integer determinant checks the three-track marginal argument.
* For one side read, an independent oracle tests all four-track graphs, searches 1,343,092 candidate fibres containing zero and finds the predicted maximal fibre in every case. Fixed isolated tracks are omitted. A supplementary calculation verifies the two-frame greedy counterexample. The two-read code exercises 1,920 full-graph and 384 matching recovery calls.
* The seeded 12-case partition roster stress panel never exceeds 49 collisions of 512 at a fixed pair, compared with an allowance of 128. The small exhaustible layout roster makes 401,408 calls, worst pointwise error $1/56$. A fixed collided layout gives error $1/2$. These are synthetic witnesses with stored identifiers, not an averaged-error claim for physical sensors or a demand that all 512 maps be near its empirical best.
* A rational-grid exercise checks 449,110 within-bin TV pairs; it is not the proof of the arbitrary simplex bound. The explicit reveal-or-null controller achieves $1/8$ at $p=1/4$ and fails the same requirement ($3/16$) at $p=3/8$.
* Lean checks two-column XOR identifiability, same-side distinguishability, and the 2-edge helper condition. Its axiom log shows no placeholders. The stochastic lower bound, covering argument, entropy, colouring correspondence, and exact locality bounds are paper proofs; do not describe them as entirely formalised.
* No test reads an existing holdout or simulates a newly acquired RF sample. A deployable experiment must establish a physically realisable co-failure mechanism, announce pilot availability at the correct instant, and actually remeasure the surviving helper. Holding all pixel or waveform values in a replay buffer is not a live intervention. Failure pairs adaptively chosen after the seed is exposed can deliberately collide and invalidate the randomized construction.

## 8. Relation to established work and the next boundary

The confusability reduction is standard in zero-error coding and index coding; cf. [Arbabjolfaei–Kim on index coding and storage confusion graphs](https://arxiv.org/abs/1511.01050). The complete-graph binary syndrome is classical Hamming parity-check algebra. The constrained-support $\chi(G)$ identity follows here from the explicit common-zero neighbourhood, not a claim to have invented graph-colouring converse methods. The locally repairable-code baseline is [Gopalan–Huang–Simitci–Yekhanin](https://arxiv.org/abs/1106.3625); [Tamo–Barg](https://arxiv.org/abs/1402.0916) use recovering sets and random order, and [Rawat–Mazumdar–Vishwanath](https://arxiv.org/abs/1409.3900) study cooperative repair of multiple erasures. Their ordinary locality models count code-symbol accesses or common multi-erasure repair; ours gives complete access to a small *counted* sketch, charges probing the surviving original cells, and requires only one late target. Do not confuse this with arXiv [Codes for Graph Erasures](https://arxiv.org/abs/1705.02639), whose stored coordinates are graph edges erased by vertex failures, a different convention. The finite random roster is a direct Newman-style public-to-private randomness conversion ([Newman 1991](https://www.sciencedirect.com/science/article/pii/002001909190157D)), and the simplex separation is analogous to private-coin equality. The candidate contribution here is their combination into a matched **all-$r$ minimax law** under charged surviving-side access, and the resulting equal-marginal separations. No general priority claim.

Next: for three or more simultaneous failures, pointwise recovery sees a failure hypergraph rather than a graph. Nonzero distinct binary syndrome columns are no longer sufficient; three can sum to zero. The appropriate analogue involves hyperedge-independent column assignments, not pairwise colouring alone. Novelty and limits of such an extension remain open.

