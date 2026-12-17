# C · Which individual date identifications extend to one machine?

**结论。** 同一位形可以单独跨日期借用，不代表一批借用能共存。四步二值旋转中，两份公开加载方案只有一条转移不同；它们的**全部单对可复用关系**、末标签探头表都相同，最小自主实现却分别要 3 和 4 个状态。把正交旋转整体变号，甚至让编码器重新优化，仍有一对问题公开最优同为 3、自主最优分别为 3 和 4。两者都只需两个整比特，不能误报为省了一比特。这些是有限模型的精确反例，**不**由它们外推连续主序列。另附支持连续下界的独立环带计数定理。

[Round 4 contract](https://github.com/20171806011/EM-FloatFormer/blob/54e2b53b37527dc525ca8c99aa3e7f2dfc479555/research/causal-rotation-round4/MODEL.md) · [Prior support/compactness proof](https://github.com/20171806011/EM-FloatFormer/blob/b4454ee4197bd8a9852fa47f645abcd750d29d7f/research/causal-rotation-round3-risk/README.md) · [Separate preregistered experiment](https://github.com/20171806011/EM-FloatFormer/commit/2a0139e4eae4f24f6b530ec58372ff30e14c9bfc). All examples below are **exploratory** and separate from that holdout.

## 1. Exact realization of a public trace

A public trace partitions all prefixes of each length $0\le t\le T$ into nonempty cells $V_t$. Retain the cells as disjoint **typed vertices**, even if they have identical names at different cuts. There is a well-defined child $d(v,u)$ at the next cut for every nonterminal vertex and letter: histories in $v$ must have a common child under the same letter. The last partition is admissible if **for each cell and question there exists one probe** satisfying

$$
\forall z,z'\text{ in that cell},\quad
 |z_a-z'_a|\le 2\sigma\ \Longrightarrow\ |z_j-z'_j|\le 2\varepsilon.
$$

Use actual terminal targets. Midpoint receipts show necessity even at equality. For a realized receipt take the midpoint of the infimum and supremum of all compatible targets, or any default off support. This gives sufficiency without closing or convexifying a cell. On finite supports one may instead output the smallest compatible target plus $\varepsilon$. Ignoring a free probe covers skip. No receipt, step count or hidden choice persists through a write.

**Coherent gluing theorem.** The optimal stationary union width preserving a given public trace exactly is the fewest tracks in an equivalence relation on $V=\bigsqcup_t V_t$ such that:

1. A track contains at most one vertex of any date.
2. If nonterminal vertices $v,w$ are on the same track, then $d(v,u),d(w,u)$ are on the same track for **every** $u$.

Necessity identifies all occurrences of each physical name. Conversely give each track one name, including the track of the root. For a track $m$ and letter $u$, choose any nonterminal $v$ on $m$ and set the row to the track of $d(v,u)$; (2) makes this well defined. Fill unused rows arbitrarily. Induction realizes every prefix and every named track occurs. Terminal cells are distinct by (1); use their certified probes without any final rewrite. The union cost counts first appearances, not the maximum number of simultaneous tracks. Minimizing over all safe public traces gives the unrestricted deterministic stationary optimum, since the actual same-date equivalences of every stationary solution form such a trace. This is an exact structural reduction, **not** a polynomial-time claim or the proposed asymptotic geometric invariant.

Equivalently, with $S_{t,m}=\{X_t/T:\text{a prefix at date }t\text{ has name }m\}$ require $0\in S_{0,m_0}$ and

$$
\forall m,u\quad \exists n\quad \forall t<T\quad \forall x\in S_{t,m}:
      R x+e_1u/T\in S_{t+1,n}.
$$

The terminal test uses $S_{T,m}$. Supersets also suffice if these constraints hold. Choosing $n$ after $t$ would test a different clock. The support form alone was already available in Round 3; the next criterion isolates exactly what **one** proposed fold requires.

### Single-fold theorem

For $x\in V_i,\ y\in V_j,\ i<j$, and $\ell\le T-j$, let $K_\ell(v)$ be the equivalence on words of length $\ell$ identifying $w,w'$ iff $d^w(v)=d^{w'}(v)$. The pair $x,y$ can share one track in **some** coherent realization (with no width bound) iff

$$
K_\ell(x)=K_\ell(y)\qquad\text{for all }0\le\ell\le T-j.
$$

Necessity: common words preserve equality of names; faithfulness on each date turns equality of names of two endpoints back into equality of vertices. For sufficiency draw every arrow $d^w(x)\to d^w(y)$ through the allowed horizon. Arrows advance by $j-i>0$. For a shared source, dates force equal word lengths, and the kernel condition forces equal targets. The reverse argument gives at most one predecessor. Thus components are chains, with no two different vertices on the same date. Each arrow advances to an arrow under a common letter while both endpoints are nonterminal. An entire chain segment then advances together since all intermediate dates lie between its endpoints. The components are the required tracks. For finite traces this only needs propagating pairs of reachable vertices and checking both coordinates for functionality, not searching machines. [Tracks.lean](Tracks.lean) proves the iff, including construction of the quotient relation.

**Relaxation.** Put a directed arc on every individually foldable pair, earlier first. Connect consecutive vertices of any actual track: these edges form a matching between left and right copies of $V$. If the largest matching has size $\nu$, every realization needs at least $|V|-\nu$ tracks. Even requiring all pairs on each proposed track to pass the single-fold test is insufficient.

## 2. Signed-rotation law and exact separation after reoptimization

For any real or finite input alphabet invariant under $u\mapsto1-u$, replace $R$ by $-R$. Complement $u_t$ exactly when $T-t$ is odd, writing the transformed word as $C(u)$. Then

$$
 Z_R(C(u))=Z_{-R}(u)+T^{-1}\!\!\sum_{\substack{0\le k<T\\k\ {\rm odd}}}R^ke_1.
$$

The same identity at each prefix in final coordinates has a date-dependent constant. Within-date differences, all probe tests on whole sets, and the absolute sines and cosines of **every** date difference agree after the relabeling. A public machine can implement that bijection for free, add the appropriate component of the terminal constant to the receipt, then subtract the requested component from the answer. Applying the inverse proves exact equality of the public optima. Either stationary machine can simulate the other with one charged parity bit, initialized using the known horizon and flipped on each input. Hence their optimal union widths differ by **at most a factor two**. Projective geometry alone need not give exact costs. This bounded distortion does not invalidate a constant-factor asymptotic invariant.

**Primary pair.** $T=4,\ U=\{0,1\}$ and $R_\pm=\pm\frac15\left(\begin{smallmatrix}4&-3\\3&4\end{smallmatrix}\right)$, $\sigma=35/1000,\ \varepsilon=16/1000$. For plus, write the bits $a,b,c,d$ in chronological order. Multiplying $Z$ by 500 and translating by $(44,0)$ gives

$$
 (44(1-a)+35b+100c+125d,\;\;117a+120b+75c).
$$

For minus complement $a,c$ in this formula; the corresponding translation is $(100,192)$. Thus the two **closed** integer thresholds are 35 and 16. Every individual pair admits a probe for each question; that does not give one probe for a label.

Both public machines use three labels: ignore $a$, retain $b$, ignore $c$, then write $0,1,2,0$ for $(b,d)=00,01,10,11$. For stationary loading start at 0 and use the following rows, in order of physical name, listing children at letters 0 and 1. For all three witnesses use direct probes at terminal name 0 and probe $x$ for both questions everywhere else. Decode over the actual receipt fiber.

| Plant | Stationary rows | Reachable cardinalities, dates 0 through 4 | Union |
|---|---|---|---:|
| plus | (1,1), (0,2), (2,0) | 1,1,2,3,3 | 3 |
| minus | (1,1), (0,2), (3,3), (1,0) | 1,1,2,2,3 | 4 |

**Two colors fail even offline.** Number words 0 through 15, big-endian. For target $x$, an edge bad under the probe assigned to the current color forces the other endpoint to change color. If both colors use $x$, the plus plant has the odd cycle $1,2,6,13,14,1$; if both use $y$, it has $4,5,8,4$. In the mixed case, if 5 has the $x$ color, follow $5,6,11,5$; if it has the $y$ color, follow $5,8,12,13,9,5$. Each step is bad for the forced incoming color. The last color disagrees with the first. For minus use bitwise XOR 10 on the word indices.

**Three stationary colors fail on minus.** A palette of at most three can be padded and renamed so the initial name is 0. Its table is six ternary digits. The 17 quadruples in [ORACLE.json](ORACLE.json) and [Signed.lean](Signed.lean) are a short infeasibility certificate. In each tuple $(i,j,k,l)$ the first pair rules out probe $x$, the second rules out probe $y$, both for question $x$. Every one of the $3^6=729$ update tables makes at least one entire tuple monochromatic. For example $(5,1,13,1)$ alone excludes 469. The certificate is checked against actual terminal runs, not a fixed template for sensor choices. The independent direct oracle finds respectively 4 and 0 successful width-three stationary tables on plus and minus when counting all table entries and all state renamings fixing 0. The width-four minus oracle finds 1,452 successes out of 65,536. These counts include unused rows.

Consequently $W_{\rm pub}=3$ on both, $W_{\rm aut}=3,4$ respectively. Both stationary costs round to two bits. The negative plant even admits an optimal autonomous machine with layer peak three: charging only that peak would hide the separation.

## 3. Same full single-fold graph; different simultaneous cost

Stay in the **same plus plant**. Two public traces have layers $A; B; C,D; E,F,G; X,Y,Z$. In order of letters 0,1 their rows are

| Vertex | Easy trace | Hard trace |
|---|---|---|
| A | BB | BB |
| B | CD | CD |
| C | EE | EE |
| D | FG | FG |
| E | XY | XY |
| F | YX | **ZX** |
| G | ZZ | ZZ |

In both traces terminal $X$ uses direct probes and $Y,Z$ use probe $x$ for both. The exact interval oracle checks both. The complete single-fold graph is identical: all earlier vertices point to all terminals, and its remaining arrows are $A\to C,G$; $B\to E,F$; $C\to G$; $D\to E,F$. These follow by propagating equal-length word pairs in §1. In particular the three tracks $\{A,C,G,X\},\{B,E,Z\},\{D,F,Y\}$ pass **all** individual pair tests in both graphs. The matching lower bound is three in each case.

Those tracks realize the easy trace. In a three-color realization of the hard one, $E,F,G$ exhaust the palette, and only $G$ has a constant row. Therefore $A=C=G$ as colors, forcing $B=E=Z$. Row $B$ then forces $C=X$ and $D=Y$, so $D=F$. Their zero transitions demand $F=Z$, contradicting $Y\ne Z$. Four colors suffice in vertex order:

$$
 (0,1,0,2,1,3,0,0,2,1).
$$

This is a statement about realizing a **specified** public trace, not a second proof of the optimal width of the plus plant. In the primary pair, each plant has 187 distinct canonical safe traces under public cap three; five on each side survive the matching bound. Full simultaneous closure accepts two of those five for plus and none for minus. Thus the obstruction also survives minimizing the matching relaxation over all traces of width at most three.

## 4. Algorithms, verification and scope

[tracks.py](tracks.py) starts at the root. Given one layer, the next partition coarsens the units (current cell, letter). Enumerate each partition once by first-occurrence numbering; reject a cell if, on a zero completion, some question has no probe surviving **all** pairs. This is necessary because a common future acts on that cell together, and differences are unchanged. It is sufficient at the last cut. For each surviving full trace, compute the single-fold graph and bipartite matching bound. For exact gluing, try identifying the next unassigned vertex with each existing component or opening a fresh one within cap. Whenever two components are joined, enqueue all pairs of equal-letter children across the joined components. Reject collisions within a date. Every target realization admits a consistent branch since all enqueued identifications are forced. This finite algorithm may be exponential or worse. It is not an asymptotic search proposed in place of a proof. [EXACT.json](EXACT.json) includes physical names per layer, actual public/stationary rows, sensor assignments, the graph pair and negative counts. Cap-four trace counts stop at first success.

[oracle.py](oracle.py) independently iterates raw physical states, enumerates literal tables and tests intersections of permitted answer intervals at all receipt left endpoints. Any simultaneously present finite group is also present at its greatest left endpoint. This procedure uses no prescribed partitions, matching, or probe assignment from the first solver. For the public lower bound all 65,536 width-two tables are tested at $T=4$; width three omits unused rows and stops at a first witness. For each stationary width through optimum all rows are enumerated. Only after independent search does it replay the first solver's tables, including the two hard/easy traces. A third direct typed-color check fixes the names at date 3 and tests every injective naming of the other layers, 324 at cap three and 4,608 at cap four per trace.

| Binary calibration | $(\sigma,\varepsilon)$ | Public minimum | Autonomous minimum | Peak of exhibited autonomous table |
|---|---|---:|---:|---:|
| $+R_{4,3}$, four loads | (.035,.016) | 3 | 3 | 3 |
| $-R_{4,3}$, four loads | (.035,.016) | 3 | 4 | 3 |
| $+R_{3,4}$, four loads | (.085,.075) | 3 | 4 | 4 |
| $-R_{3,4}$, four loads | (.085,.075) | 3 | 3 | 3 |
| prior $+R_{3,4}$, three loads | (.1,.05) | 2 | 3 | 2 |

Here $R_{c,s}$ has first column $(c,s)/5$. The second pair is deliberately **outside** $\varepsilon\le\sigma/2$, so even the direction of the sign effect in the examples is not a general law. The last row reproduces a [known calibration](https://github.com/20171806011/EM-FloatFormer/blob/b4454ee4197bd8a9852fa47f645abcd750d29d7f/research/causal-rotation-round3-risk/README.md#6-finite-separation-and-reproducibility). None is an independent continuous lower-rate test.

**Continuum boundary.** Restricting any feasible continuous controller to a finite alphabet preserves all constraints with no width increase. Hence finite lower bounds apply to the same dynamics, horizon, noise and tolerance in the full-interval model, but finite upper bounds and ratios do not transfer that way. For normalized linear coordinates the prior fixed-noise result gives, at fixed capacity, $e_N\le E\le(e_N+d)/(1-d/\sigma)$, $d=1/(2N)<\sigma$ on regular grids. Reject when $e_N>\varepsilon$, accept when the upper bound is at most $\varepsilon$. No finite stopping assertion holds here at equality. No such transfer is used to infer the main-sequence exponent.

**Related methods.** [Heule and Verwer, §§2–3](https://www.cs.utexas.edu/~marijn/publications/DFA_ICGI.pdf) already describe prefix-tree merge propagation, pair incompatibility and additional equality constraints for deterministic transitions. The general need for closure is not a priority claim. Here the final condition is a joint choice of one probe per label and question under closed noise, not binary acceptance of a labeled sample; we decompose by fixed public traces, prove the single-fold characterization, and exhibit the signed-rotation and one-transition separations. [Borkar, Mitter and Tatikonda](https://mitter.lids.mit.edu/publications/94_optimal_seq_SIAM.pdf) study causal quantization of stationary Markov sources via conditional laws and stochastic control; the present result uses every legal input, no prior, a late adversarial question and a charged union of finite labels.

## 5. Independent annular estimate for the continuous lower bound

[Annuli.lean](Annuli.lean) does not use the binary examples. Let a finite planar set of $n$ points have diameter at most 1 and mutual distances strictly above $2\sigma$, where $0<\sigma\le1/12$. For any $0\le b\le1$ count **ordered** pairs with $|\operatorname{dist}(i,j)-b|\le6\sigma^3$, allowing loops. Then

$$
 E^2\le15 n^3 .
$$

Indeed fix two centers and rotate and translate them to $(0,0),(d,0)$ with $d>2\sigma$. Each common neighbor $(x,y)$ has squared distances to both centers within $12\sigma^3$ of $b^2$. Subtract the two conditions at each of two neighbors, then compare: $2d|x-x'|\le48\sigma^3$, so $|x-x'|\le12\sigma^2\le\sigma$. Also $|y^2-y'^2|\le24\sigma^3+24\sigma^2\le26\sigma^2$, so the absolute ordinates differ by less than $7\sigma$. Partition by sign and seven consecutive bins of length $\sigma$ starting at the smallest absolute ordinate. At most one point fits per bin and sign by separation. Thus there are at most 14 common neighbors of distinct centers. The sum of squared in-degrees is at most $n^2+14n(n-1)\le15n^2$ by counting common neighbors. Cauchy–Schwarz gives the claim. No approximate-as-exact circle substitution or external incidence theorem is used.

## 6. Reproduce

Python 3.12.16 standard library; Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With Lean and leanchecker on PATH and the prepared checkout's absolute Mathlib dependency paths in LEAN_PATH, run **bash replay.sh** here. It checks hashes, both CPU outputs, compiles at trust 0 with warnings as errors, compares the full axiom log and independently runs leanchecker on all modules.

- [Tracks.lean](Tracks.lean): common-row iff, common-word induction, necessary and sufficient single-fold theorem for a fixed typed trace, and the hard-trace contradiction. The latter is a statement about the indicated row equations.
- [Signed.lean](Signed.lean): actual signed recurrence and integer translation, closed-noise real decoder equivalence, every-pair test, public two-color impossibility, all 729 three-state stationary tables for minus via 17 obstructions, capacity checks and real admissibility of both constructive final maps. The table encoding starts at 0. Renaming/padding, the public implementation of the explicit final map and identifying 0–15 with all four-bit words are written bridges.
- [Annuli.lean](Annuli.lean): full finite geometric bound from distance identities, including orthonormal coordinate conversion, common-neighbor packing and incidence counting. The application to streaming alias representatives is separate.
- [LEAN.txt](LEAN.txt) has 40 axiom reports using only subsets of propext, Classical.choice and Quot.sound. [CHECKER.txt](CHECKER.txt) records successful exits. Neither solver, the 187-trace counts, exact graph comparison, general parity simulation nor the asymptotic theorem is claimed as end-to-end verified by these modules.
