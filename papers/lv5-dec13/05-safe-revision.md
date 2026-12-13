# The Price of Never Writing a Wrong Bit

*Safe revision under causal evidence and limited write capacity*

**Research manuscript · 13 December 2026 · Pre-submission draft**

## Abstract

A controller learns what to correct while its earlier corrections are already in use. Does requiring every intermediate revision to preserve every previously correct decision delay an otherwise feasible update? We study a deterministic two-branch deployment model in which a wrong guess costs two bit flips to reverse. For a given evidence process, protected deployment is feasible exactly when the unresolved rows at every observation prefix fit into the remaining write slots. With one flip per tick and unrestricted external hints, protection costs no time on every process if and only if the coordinatewise majority of any three target words is one of those three words. Under address-by-address audits, affine corrections incur no protection penalty, while a nonlinear family has an exact, unbounded penalty. We then allow an arbitrary finite signal alphabet and nonuniform write budgets. A formula in terms of the times of paired write slots gives the exact universal cost of converting terminal correctness into intermediate protection. In particular, with $A\ge 2$ fixed signal symbols and deadline $T$, converting a one-flip-per-tick controller can require a peak rate asymptotic to $T/\log_A T$. These are pathwise results about one specified deployment interface, not energy estimates or guarantees for arbitrary model edits.

## 1. Why a correction is not yet an update

Suppose an audit identifies the exact rule that must change, but only on the final tick. If the correction needs one flip, the audit can still succeed. If it releases the last ten corrections together, no improvement in the accuracy of that final answer can make ten flips fit into one slot. A controller judged only at delivery might have installed guesses earlier. A controller whose intermediate output is already in use may not be allowed to do so.

There are three different questions here:

1. **Given the evidence stream**, at what times can individual corrections safely take effect?
2. **Given the possible target words**, when will protection be free regardless of how evidence arrives?
3. **Given only the signal alphabet and the write schedule**, how much extra capacity guarantees protection for every process that permits terminal correction?

The order of the quantifiers matters. The first question fixes one signal process. The second varies the process but holds the target codebook fixed. The third varies both, including the number of rows, while requiring the replacement controller to use exactly the same signals and deadline on each instance. Sections 2, 4 and 5 answer these questions, respectively. Section 3 treats a complementary protocol in which the controller chooses which address to audit. Section 6 extracts the peak-rate law. The appendix separates deployment from two related tasks: maintaining a summary of changing data and retaining a valid witness when evidence is withdrawn.

### 1.1 A concrete meaning of protection

For a single rule, take the 16 equally weighted cases $(s,a,b,\ell)\in\{0,1\}^4$. The old prediction is $s$, with positive score $1/4$ when $s=0$ and $3/4$ when $s=1$. For an unknown direction $p\in\{0,1\}$ let truth be

$$
Y_p=s\oplus\bigl(\ell\,\mathbf{1}\{a\oplus b=p\}\bigr).
$$

A patch with two bits $h_0,h_1$ predicts $s\oplus(\ell h_{a\oplus b})$. Among cases with fixed $s$ and with at most one of $a,b$ fixed, every case at $\ell=0$ was correct and exactly half at $\ell=1$ were correct. Thus the old accuracy, calibration and these marginal counts do not reveal $p$, even with repeated queries. Joint labels at fixed $(a,b)$ or feedback on a trial patch would be a different interface.

All old correct cases remain correct precisely when $h_{1-p}=0$. Correcting every case also requires $h_p=1$. This example motivates a model in which a missing correction is permitted temporarily but a change to a protected branch is not. The tests use external truth, not the patch's own report of success. The marginal ambiguity itself is elementary; the scheduling question starts once independent evidence is available [S1].

### 1.2 Relation to earlier mathematical objects

The static center problem below is a special case of [closest string](https://arxiv.org/abs/cs/0002012) on words of length $2m$ with complementary column pairs. The [Chebyshev-radius formulation of Mazumdar, Polyanskiy and Saha](https://mazumdar.ucsd.edu/papers/radius_isit.pdf) provides a useful comparison with continuous relaxations. A static center need not be reachable at the time it is needed, however, and its possible future corrections must share a causal schedule. The three-word condition in Section 4 is metric degeneracy in Hamming space. [Richmond and Richmond](https://doi.org/10.1080/00029890.1997.11990706) classified metrics in which every triangle is degenerate, including the exceptional four-point case. The issue here is why this geometry characterizes *costless intermediate protection* for a particular causal interface. We do not claim the underlying metric classification as new.

## 2. A fixed evidence stream: charge only the slots still available

There are $m$ rows and two physical bits per row. A board $Q$ is a subset of $[m]\times\{0,1\}$; membership means a bit is on. For a target word $w\in\{0,1\}^m$, define

$$
F(w)=\{(j,w_j):j\in[m]\},\qquad
H_w(Q)=|Q\setminus F(w)|,\qquad
D(Q,Q')=|Q\mathbin{\triangle}Q'|.
$$

The board starts empty. Both bits in a row may be off or both on. A double-on row harms one protected branch. Reversing a single-on row costs two flips. A harm limit $h$ means $H_w(Q_t)\le h$ after **each** commit, not an average over time or a cumulative count. Terminal correctness requires $Q_T=F(w)$. A protected controller has $h=0$; a terminal-only controller has no intermediate harm restriction.

An exogenous process consists of complete trajectories $x$, each with a target $w(x)$ and a sequence of observed symbols. Its target image is exactly a specified nonempty codebook $C$. Distinct trajectories can share a target. The process need not have independent noise, full branching or a probability law. At tick $i$ the controller receives one symbol and then commits its board. Equal length-$i$ signal prefixes require identical committed boards. The clock, full observed prefix, process description and temporary computation are free; none can substitute for the deployed bits. Writes do not change the signals. A cumulative integer schedule $V_0=0\le V_1\le\cdots\le V_T$ allows at most $\Delta V_i=V_i-V_{i-1}$ flips at tick $i$. Unused slots expire.

At cut $s$, after the first $s$ commits, write $S_s(x)$ for the set of target words on complete trajectories with the same first $s$ symbols as $x$. For any nonempty $S$, let $d(S)$ count the rows on which both directions occur, and put $d_s(x)=d(S_s(x))$. These are the **active rows**. This definition uses feasible complete trajectories, so it never splices incompatible fragments of future evidence.

**Theorem 1 (fixed-process feasibility [S4, S7]).** A protected controller exists exactly when

$$
m\le V_T,\qquad
d_s(x)\le V_T-V_s \quad\text{for every trajectory }x\text{ and }0\le s\le T.
\tag{1}
$$

**Proof.** At an active row either choice of a lit bit would be wrong on some trajectory sharing the prefix. Both bits must therefore be off. Each such row requires a later flip, and all $m$ rows require a flip from the initial board. This proves necessity, including the separate total-capacity condition for rows that were never uncertain.

For sufficiency, after each symbol add as many resolved but unfilled rows as the new budget allows, in a fixed order. A resolved direction cannot change on a continuation. On any path the number $a_i$ filled satisfies

$$
a_0=0,\qquad a_i=\min\{m-d_i,\ a_{i-1}+\Delta V_i\}.
$$

Induction gives $a_i\ge m+V_i-V_T$: the claim starts from the total-capacity condition, and each argument of the minimum is at least this bound by (1) or induction. At $T$ all rows are filled. The fixed order makes this a single controller for all trajectories, not one schedule per hidden world. $\square$

**Proposition 2 (same protection level [S4]).** Fix the deadline and an alphabet with at least two symbols. For every process and dimension, a controller feasible under supply $U$ can be replaced by one under $V$ at the same fixed harm limit if and only if

$$
V_T-V_s\ge U_T-U_s\qquad (0\le s\le T).
\tag{2}
$$

The assertion holds separately for each limit, including no intermediate limit.

**Proof.** Simulate the original board $Y_i$ on the received prefix. Move the replacement board $Z_{i-1}$ as far as possible toward $Y_i$, deleting surplus bits before adding missing ones. Harm never exceeds the larger endpoint harm. If the new lag $e_i=D(Z_i,Y_i)$ is positive, then $e_i+\Delta V_i\le e_{i-1}+\Delta U_i$. If the terminal lag were positive, summing after the last zero lag would contradict (2).

Conversely, if the suffix after $s$ is short, take $n=U_T-U_s$ rows with two opposite target words, distinguished only at tick $s+1$. The original controller can wait, then fill every row safely. The alternative has a common board at $s$ and needs at least $n$ flips to one of the two remaining targets by the triangle inequality. Its suffix is too small. $\square$

This is an order on schedules **at a common protection level**. At a fixed deadline it allows moving slots later. If all possible deadlines must be preserved simultaneously, taking one-tick suffixes recovers tickwise dominance. Neither comparison answers how many additional slots are needed when the protection requirement itself changes.

## 3. Chosen audits: identifying a correction and installing it

### 3.1 Exact deployment time

There are $d\ge1$ independent binary degrees of freedom $z_1,\ldots,z_d$, meaning that every binary vector is allowed. On each tick the controller may choose one address, receive its next answer, then flip at most one deployed bit. Each address has at most $e$ false answers over its entire read tape. There is no independence assumption about errors. There are $m\ge1$ correction functions $f_j(z)$ with nonempty dependency sets $B_j\subseteq[d]$ covering all addresses. The functions depend only on those sets. Assume a **common sensitive input**: changing only $z_i$ from the all-zero vector reverses every $f_j$ with $i\in B_j$. XORs of the indicated inputs have this property. Separate sensitivity at unrelated inputs is not the assumption.

Let $L=2e+1$. For an address permutation $\pi$, let $F_\pi(k)$ count rules whose dependencies lie among its first $k$ entries.

**Theorem 3 (audit and service [S1]).** Identifying every correction direction takes exactly $Ld$ reads in the worst case. Installing every correction with no intermediate harm takes exactly

$$
T_*=\min_{\pi}\max_{0\le k<d}
\left\{L(k+1)+m-F_\pi(k)-1\right\}.
\tag{3}
$$

**Proof.** Consider the all-zero truth and a tape at every address that first returns $e$ ones, then zeros forever. Until address $i$ has been read $L$ times, the same observations are consistent with flipping only its truth bit and giving it $e$ ones, $e$ zeros, then ones forever. Both tapes are legal. A deterministic adaptive policy follows the same prefix in these two worlds. An affected rule has opposite directions there, so a protected board must leave both its bits off. All addresses must eventually reach $L$ reads even for identification alone.

Take $\pi$ in the order addresses reach $L$ on this hard path. By the end of tick $L(k+1)-1$, at most its first $k$ addresses have reached $L$, so at least $m-F_\pi(k)$ rules remain blank. This proves the bound for an arbitrary adaptive strategy, without assuming a fixed order in advance.

For the reverse direction read each address $L$ consecutive times in a minimizing order and take majorities. Rule $j$ is available from tick $Lr_j$, where $r_j$ is the last position of a dependency. Sort the rules by nondecreasing $r_j$, calling the $a$th rule $j_a$, and install them in the last $m$ ticks. Because $F_\pi(r_{j_a}-1)\le a-1$, (3) gives $T_*-m+a\ge Lr_{j_a}$. Each write is safe and on time. Identification uses exactly $Ld$ reads. The minus one in (3) is essential: the final vote releases a write on the very same tick. $\square$

**Two full-rank designs.** In [S1], $32$ groups of even size $b$ index both addresses and rows. Each output is its own bit XOR all bits in five neighboring groups. Every row and column has weight $5b+1$. The group parities are preserved because $b$ is even, so applying the map twice is the identity. Both designs have full rank. With $e=1$, taking the group graph to be a cycle with offsets $\pm1,\pm2,16$ or the five-dimensional cube gives, respectively, $3d+5b$ and $3d+6b$ ticks, $d=32b$. At $b=2$ both require 192 reads, yet the deployment times are **202 and 204**. The graph orders and matching suffix bounds are given in [S1, Section 5]. This gap compares two dependency graphs. It is not a charge for intermediate protection.

### 3.2 Why affine corrections are special here

**Proposition 4 (affine conversion [S2]).** In the address-audit model, if the correction map is affine over $\mathbb F_2$, any feasible terminal-only deadline is attainable by a protected controller with a predetermined address sequence. Neither full rank nor the sensitivity assumption of Theorem 3 is needed.

**Proof.** Fix the sequence chosen by a successful controller on all-zero truth and the hard tapes above. At time $s$, form the subcube with zeros at every address read at least $L$ times, the other bits arbitrary. Every completion can reproduce the observed prefix by choosing the corresponding hard tapes. All must therefore be reachable from the common current board in at most $T-s$ flips.

Every nonconstant affine row is balanced over this subcube: translation by a vector that changes the row pairs opposite targets. From any of the four two-bit states, the sum of distances to the two opposite single-on targets is two. Averaging across completions therefore charges one remaining flip per unresolved row, regardless of the speculative board. The number of unresolved rows is at most $T-s$. This averaging is a counting argument, not a prior on truth.

Now replay the fixed address sequence on the actual tapes. Majority establishes the values at every address read at least $L$ times. Affinity makes the set of directions determined by those addresses independent of their values: the difference of any two completions belongs to the zero-based subcube. Thus at most $T-s$ rows remain unresolved on any path. Since $T\ge m$, the greedy construction of Theorem 1 succeeds. $\square$

### 3.3 Nonlinear corrections can benefit from controlled mistakes

Let the two hidden bits name one of four groups, each containing $s\ge1$ rows. Only that group has target direction one; all others have target zero. Each address again tolerates $e$ errors. Let $h$ be the number of simultaneously wrong branches allowed.

**Theorem 5 (four-group price [S2]).** The optimal worst-case time is

$$
T(s,e,h)=\max\left\{
4s+2e-2\min(h,\lfloor e/2\rfloor),\quad
2s+4e+1
\right\}.
\tag{4}
$$

Dropping the harm limit replaces the minimum by $\lfloor e/2\rfloor$.

**Proof.** Give each address $e$ ones, then $e$ zeros, then its truth forever. At time $t=\min(T,4e+1)$ at least one address has been read at most $2e$ times. Flipping that truth bit yields the same prefix and a target at distance $4s$ from the first. Consequently $T-t\ge2s>0$, proving the second term and ensuring that the earlier cut at $2e$ exists.

At that cut all four targets remain possible. Let $w=|Q|$ and $a$ be the largest harm over the four worlds. Each lit bit is wrong for at least one world, so $w\le4a$; also $w\le2e$ and $a\le h$. The largest remaining distance is $4s-w+2a$. Since

$$
w-2a\le 2\min(a,e-a)\le2\min(h,\lfloor e/2\rfloor),
$$

the first term follows.

For achievability put $u=\min(s,h,\lfloor e/2\rfloor)$. Read one address $L$ times and then the other $L$ times. In the first $2e$ ticks install the zero branch on $u$ rows in each group. This costs $4u\le2e$ and harms at most $u$ rows. The first majority rules out two groups. From ticks $2e+1$ through $4e+1$ install another $K=\min(2e+1,2(s-u))$ zeros there. The second majority arrives at tick $4e+2$. Starting on that tick, clear the wrong bits before filling the missing ones, using exactly $4s-2u-K$ additional flips. The total is $\max(4s+2e-2u,2s+4e+1)$; if $s$ caps $u$, the second term dominates. All intermediate harms obey the limit. $\square$

For $s=3,e=2$, zero harm requires 16 ticks; allowing just one wrong branch reduces the deadline to 15, already optimal even without protection. For $s=3k+1,e=2k$ the saving from dropping protection is $2k$. The point is not that every nonlinear map has a penalty. It is that installed guesses can reduce the worst remaining distance to a non-balanced family of targets.

## 4. Which target families make protection free?

Return to **exogenous** evidence, one flip per tick. Call $C$ universally free if for every exogenous process with target image exactly $C$, and every common deadline, terminal feasibility implies protected feasibility. For now the signal alphabet is unrestricted. Write $z\in[u,v]$ when $z$ agrees with $u,v$ wherever they agree. Equivalently, the Hamming distances satisfy $d_H(u,z)+d_H(z,v)=d_H(u,v)$. A pair $u,v\in S$ spans $S$ if $S\subseteq[u,v]$.

**Theorem 6 (three words decide universal protection [S3]).** For a finite nonempty binary codebook, the following conditions are equivalent:

1. The codebook is universally free.
2. For every such process and deadline, feasibility with harm limit one implies feasibility with harm limit zero.
3. For every triple in the codebook, its coordinatewise majority is one of the three words.
4. Every nonempty subfamily has a spanning pair.
5. After complementing a fixed set of coordinates in every word, the supports form either an inclusion chain or the four corners $\{\varnothing,A,B,A\cup B\}$ for disjoint nonempty blocks $A,B$.

**Proof.** Condition 1 implies 2 by restriction. We first prove that 3 implies 4. In a nonempty subfamily take a pair $u,v$ at maximum distance. For three binary words, belonging to the interval of the other two is equivalent to being their three-way majority. If $w\notin[u,v]$, condition 3 places either $u$ between $w,v$ or $v$ between $w,u$, giving a strictly larger distance. Thus $u,v$ span the subfamily.

For $4\Rightarrow1$, take a successful terminal-only controller. At any prefix choose spanning endpoints of its compatible target family $S$, and complete trajectories giving those endpoints. Their current board $Q$ is identical. Hence

$$
2d(S)=D(F(u),F(v))
\le D(F(u),Q)+D(Q,F(v))\le 2(T-s).
$$

This allows every possible speculative board, including double-on rows. Theorem 1 supplies a protected controller.

To prove $2\Rightarrow3$, suppose a triple $a,b,c$ fails 3. Write $d=d(\{a,b,c\})$. Each word must be the unique dissenter on some coordinate, or it would be the majority word. Choose one such coordinate per word. They are distinct, so $d\ge3$. Give **every** word of the original codebook a trajectory. The three offending words share the same unrevealing symbol for the first $m$ ticks. Outside the triple the first symbol identifies the word. Starting at tick $m+1$ every word is revealed. The extra words can finish by $m$; the triple cannot finish before being distinguished.

A protected controller fills the $m-d$ common rows first and needs exactly $d$ more ticks after the cut at $m$. With harm limit one, also install the majority branches on the three dissent coordinates during the first $m$ ticks. This introduces exactly one mistake for each possible target and at most one at every earlier tick. After revelation, reverse that row in two flips and fill the other $d-3$ rows. Thus $m+d-1$ ticks suffice.

This latter bound is exact. At the common cut abbreviate the three harms by $H_a,H_b,H_c$ and let $H=H_a+H_b+H_c$. At most $m-d$ lit bits are correct in all three worlds, so $|Q|\le m-d+H$. As $D(Q,F(v))=m-|Q|+2H_v$, summing gives

$$
3(T-m)\ge 3m-3|Q|+2H\ge 3d-H\ge3(d-h).
$$

Consequently the two deadlines are $m+d$ and $m+d-1$ for $h=0,1$. We do not assert that an unrestricted intermediate board always needs $m+d-1$. This proves the contrapositive.

For the normal form, choose a spanning pair for the whole codebook and complement coordinates to make it $\varnothing,D$. Every support lies in $D$. If two supports $A,B$ are incomparable, the triples $(\varnothing,A,B)$ and $(D,A,B)$ force $A\cap B=\varnothing$ and $A\cup B=D$. Any other support incomparable with $A$ must be its unique complement $B$, and conversely. A support comparable with both is either empty or all of $D$. If there is no incomparable pair, the supports form a chain. Conversely a chain has a middle word in every triple, and three different rectangle corners contain opposite corners. This proves 5 and its converse. $\square$

For example, $100,010,001$ have majority $000$. Its membership in the **whole** three-bit cube is irrelevant. It is not a member of the triple. Revealing only this triple until tick four gives optimal protected, one-harm and terminal-only deadlines of $6,5,5$. The unrestricted lower bound follows because two distinct triple targets have physical distance four at the end of tick three. The same three-bit identity map is affine in Section 3. There is no contradiction: independently unresolved addresses generate subcubes, whereas an external hint can single out this triple.

### 4.1 Alphabet size and the meaning of a local obstruction

A binary symbol stream does not permit all the revelations used above. The exact unit-flip binary condition [S5] requires a spanning pair in each subfamily with **at least four active rows**. It suffices to test such subfamilies of at most four words. With three or more symbols, the three-word condition returns. Enlarging the alphabet expands the class of processes over which the implication must hold; it does not make a fixed stream less informative.

For $b\ge2$ flips per tick and alphabet size $q\ge2$, let $K(b,q)$ be the least uniform test size for universal freedom: a codebook passes if and only if every subcodebook of at most that size passes, where a new process may be chosen on the subcodebook. The sharp locality result of [S6] is

$$
\ell=\min\{i\ge1:q^i\ge bi+1\},\qquad
K(b,q)=
\begin{cases}
b\ell+1,&2\le q\le b,\\
b+2,&q\ge b+1.
\end{cases}
\tag{5}
$$

We cite the full locality proof rather than deriving it here. A different question, sometimes confounded with (5), is whether failure on a **particular** process can always be witnessed by deleting all but a bounded number of its trajectories. It cannot.

**Proposition 7 (no bounded trajectory restriction [S6]).** For fixed $b,q\ge2$ there are arbitrarily large processes that meet a terminal deadline, violate protection, and become protectable on every proper nonempty trajectory restriction with the same rows, symbols and deadline.

**Proof.** Take $R\ge3$ arbitrarily large with $N=bR+1\le2^R$. Use the $N$ unit words of length $N$, one trajectory each. All share $N$ initial symbols. The next $R$ symbols send the index $0,\ldots,N-1$ in binary, least significant bit first. A terminal controller installs the zero branch on each row in the first $N$ ticks, then reverses one row using two flips on the last tick. Protection is impossible at cut $N$: $N>bR$ rows remain active.

After deleting at least one word there are at most $bR$ active rows during the initial phase. After $i$ index bits, $1\le i<R$, the remaining indices lie in a single residue class modulo $2^i$, so their number is at most $\lceil N/2^i\rceil\le b(R-i)$. The inequality follows since $(R-i)2^i$ is nondecreasing on this range and starts at $2(R-1)\ge R+1$. The final symbol resolves all rows. Total capacity is sufficient, so Theorem 1 applies to every restriction. $\square$

For $b=q=2$, (5) gives seven words. Yet with $R=4$ the fixed process above needs all nine trajectories to preserve its failure. The two results differ only in what may be changed when producing a smaller instance.

## 5. Exact universal conversion on a clock with expiring slots

Now fix a finite signal alphabet of size $A\ge2$, a deadline $T$ and two cumulative supply schedules $U,V$. The **source** is a terminal-only physical controller with schedule $U$. The **replacement** must be protected and has schedule $V$. It may use a different strategy, but must preserve the target, initial condition, information tree and deadline. The conversion is universal if, for every dimension and process, existence of the former implies existence of the latter.

At cut $s$, let $p=U_s$ and $r=U_T-U_s$. Count the $r$ remaining physical write slots backwards, starting at one. Define $\lambda_s(k)$ to be the number of symbols received **after** the cut by the time the $k$th slot from the end is used. All slots in one tick share a depth. A tick without writes still contributes a symbol. Write $W_s$ for the greatest number of active rows at a prefix of any source-feasible process, letting the dimension vary.

**Theorem 8 (paired-slot formula [S7, finite-alphabet proof]).** For physical sources,

$$
W_s=\max_{0\le L\le\lfloor r/2\rfloor}
\left\{
r-2L+\min\left(p,\sum_{j=1}^{L} A^{\lambda_s(2j)}\right)
\right\}.
\tag{6}
$$

Universal conversion holds if and only if $V_T-V_s\ge W_s$ at every cut $s$. This arbitrary-clock formula is a written result; the formal evidence is specified in Section 8.

**Proof: upper bound.** Fix an actual prefix. Discard inactive coordinates; this cannot increase costs. Complete missing branches of the suffix tree by copying an existing child subtree, including its board and targets. Such copies add no new requirements on an original trajectory and do not change which rows are active. Source feasibility implies unique targets at leaves. Replace batched transitions by a fixed shortest sequence of bit changes, padding with idle slots and adding no observations.

At the cut let $n$ active rows have both bits off or both on, and let $k$ have exactly one bit on. On every continuation the first $n$ rows cost at least one flip each. The $k$ single-on rows required at least $k$ past flips, so $k\le p$.

For each of these $k$ rows choose a continuation on which its final direction is opposite to the current one. Mark the slot and signal prefix at which it first leaves its current single-on state on that continuation. Every path through this marked point pays the departure and at least one more flip on that row to finish single-on, even if it returns to the original direction. Different marked rows use disjoint flips. Hence at most $L=\lfloor(r-n)/2\rfloor$ marks are encountered on a path. The $j$th latest mark cannot occur later than the $2j$th slot from the end, because from that mark onward the $j$ marked rows together still require at least $2j$ flips, including their departures.

Temporarily weight the completed tree by independent uniform symbols. A mark at depth $i$ occurs with probability $A^{-i}$, so its contribution $A^i$ has expectation one. The expected total over a path is $k$, while every path contributes at most $\sum_{j=1}^L A^{\lambda_s(2j)}$. This is a counting device, not a distributional assumption. Combining the two bounds on $k$ and $n\le r-2L$ proves the upper bound.

**Proof: attainment.** Fix any admissible $L$. Leave $n=r-2L$ rows blank and preinstall the positive direction on

$$
k=\min\left(p,\sum_{j=1}^{L}A^{\lambda_s(2j)}\right)
$$

other rows, using a common prefix and the actual pre-cut slots. Use the first $n$ remaining slots to fill the blank rows according to a nonconstant binary function of the first new symbol. Pair the remaining $2L$ slots consecutively. Assign each preinstalled row a different pair of labels: a slot-pair number and one signal prefix visible at its first slot. The $j$th pair counted from the end offers precisely $A^{\lambda_s(2j)}$ possible prefixes. If the observed prefix matches the assigned one, the controller clears the positive bit and then sets the negative bit in that pair. Otherwise that row is left untouched.

At most one row is reversed per slot pair on any path. Each assigned prefix can be matched or missed, so all $k$ preinstalled rows as well as the $n$ blank ones really are active at the cut. Use the resulting terminal words as the targets of these trajectories. The construction is causal even when the two slots are in one tick. For $r=0$ the value is zero. This proves (6).

Finally $W_0=U_T$ by (6), so the initial inequality includes total capacity. A feasible source always has $m\le U_T$. The other inequalities suffice by Theorem 1. If one fails, the corresponding attaining process violates that theorem. The process witnessing failure need not maximize the widths at any other cut. $\square$

**A small timing test.** Let $p=4$ and allow two remaining binary symbols with three slots in all. If the tick budgets are $(2,1)$, the second-to-last slot has depth one, so (6) gives $W_s=3$. If they are $(1,2)$ it has depth two and $W_s=5$. The total budget and alphabet are unchanged. What matters is how many histories can already be distinguished when a reversal must begin.

### 5.1 A large alphabet and the fractional comparison

If $A\ge\max(2,U_T-1)$, the physical formula reduces to $r$ for $r\le1$ and $r+(p-2)_+$ for $r\ge2$, where $u_+=\max(u,0)$. Indeed, when an extra pair is possible, one pair can already address every preinstalled row.

A fractional source replaces each pair by $z_j\in[-1,1]$, starts at zero, charges $\ell_1$ motion and must finish at signed endpoints. This is not a randomized error budget. The replacement remains physical and protected. In the same large-alphabet regime, its maximum active count exceeds the physical value by one precisely when $2\le p<r$, and is otherwise equal [S7].

To see the bound, on the active rows let $M=\sum|z_j|\le p$, $a=\max |z_j|$ and $d$ be their number. If $d>r$, a continuation opposing a largest component gives $d+2a\le r+M$, with $M\le da$. Thus $a>0$, $r\ge2$ and $d\le p+r-1$. Equality forces $a\le1/2$ and $p-1\le(d-2)/2$, hence $p<r$. When $2\le p<r$, take $d=p+r-1\ge2p$ rows, with exactly one negative row in each target. Preload $2p$ rows to $1/2$. The next symbol identifies the negative row and the remaining cost is at most $d-p+1=r$. This is a reachable fractional state, not a board with half of a physical bit.

## 6. How fast must a protected controller be?

Give the source one flip per tick for $T$ ticks. For fixed $A$, let $c_H(A,T)$ be the smallest integer number of physical flips **per tick** sufficient for a protected replacement on every such terminal-feasible physical instance. Define $c_F$ by allowing the source one unit of fractional motion per tick. The projection $z_j=Q_{j,+}-Q_{j,-}$ cannot increase motion, so $c_H\le c_F$. These are universal peak rates, not the minimum total flips on one path.

**Theorem 9 (fixed alphabet [S8]).** Put $a=\lfloor\log_A T\rfloor$. For $a\ge2$,

$$
\frac{T-2}{a+2}\le c_H(A,T)\le c_F(A,T)\le
\left\lceil\frac{T}{a}\right\rceil.
\tag{7}
$$

Consequently both rates are asymptotic to $T/\log_A T$ at fixed $A$. For every deadline, $c_F\le c_H+1$.

**Proof of (7).** For the lower bound give the source $r=a+2$ remaining ticks. The first $T-r$ ticks install positive directions on $T-r$ rows. The first $r-1$ suffix symbols can name any one of those rows, since $A^{r-1}\ge T-r$. A match causes a reversal in the last two slots. The first $r-2$ slots fill $r-2$ additional blank rows with directions depending on the first suffix symbol. This is the $L=1$ construction in (6); $T-2$ rows are active at the cut. A protected controller must perform at least that many flips in the final $r$ ticks.

For the upper bound take any prefix, with $r\ge1$ ticks left, of a feasible fractional source. Complete the tree as in Theorem 8. For each active row the tree contains two leaves with signed values $-1$ and $1$, so the sum of the absolute changes on all edges for that row is at least two. Summing across rows, and using the unit budget per edge,

$$
2d_s\le \sum_{i=1}^{r} A^i\le 2(A^r-1).
$$

For $1\le r\le a$, monotonicity of $A^r/r$ gives $d_s/r\le A^a/a\le T/a$. For $r\ge a$, the source can have at most $T$ rows because its total motion starts at zero and ends at a unit magnitude in each row. Again $d_s/r\le T/a$. Apply (1); the leading asymptotic follows by squeezing. $\square$

**Proof of the one-flip gap.** We first strengthen the tree bound for a fractional source to

$$
(A+1)d_s\le\sum_{i=1}^r A^i+r.
\tag{8}
$$

Orient one active row so that its root value in the suffix tree is $v\ge0$. If $v=0$, every first branch costs at least one along a path to an endpoint, for total tree cost at least $A$. If $v>0$, follow a path ending negative and identify its first crossing $b\to-e$, with $b>0$, $e\ge0$, $b+e\le1$. The path through the crossing has cost at least $v+e$. Below the crossing the $A$ branches each cost at least $1-e$ on a path to a leaf. If the crossing reaches a leaf, $e=1$ and this term is zero. Its $A-1$ sibling branches each cost at least $1-b$. These edge sets are disjoint. The total is at least

$$
v+e+A(1-e)+(A-1)(1-b)
=A+v+(A-1)(1-b-e)\ge A+v .
$$

Separately, a single actual continuation costs at least $1-v$ on this row. Sum tree costs and actual-path costs over the active rows to get (8).

Set $L=\lfloor r/2\rfloor$, $n=r-2L$, $p=T-r$ and $N=\sum_{j=1}^L A^{r-2j+1}$. The physical construction from (6) achieves $D=n+\min(p,N)$ active rows. For $p\le N$ the total dimension bound gives $d_s\le p+r\le D+r$. For $p>N$ the tree edge count is $(A+1)N+An$, so (8) also gives $d_s\le D+r$. The physical witness forces $D\le c_H r$. Thus $d_s\le(c_H+1)r$ at every cut, and (1) proves the claim. The case $T=0$ is immediate. $\square$

**Binary example.** Take $T=2060$, with the last 12 ticks as the suffix. Preinstall 2,048 positive rows. Eleven binary symbols name one of them; the final two ticks suffice to reverse it. Ten further rows can be written during the first ten suffix ticks and can all depend on the first suffix symbol. At the cut all 2,058 rows are active. A protected replacement needs at least $\lceil2058/12\rceil=172$ flips per tick. This example alone proves a lower bound. The matching **universal** upper bound for both source classes is the separate result recorded in [S8, BandEdges]. At $T=5$ the binary rates differ: $c_H=1$, $c_F=2$ [S8, Section 4].

The leading law does not admit a single constant correction to its denominator. For fixed $A$, put $B_A=A^2/(A^2-1)$. The written refinement in [S8, second-order analysis] shows that for either rate $c$ the limit points of $T/c-\log_A T$ form precisely

$$
[\,1-\log_A B_A,\ 2-\log_A B_A\,].
$$

This last statement uses the refined integer bounds in that source, not just (7).

## 7. What changes when the controller has to remain useful?

The proofs above count writes to a prescribed deployment board. They do **not** give the controller a priced internal representation. The converse distinction is equally important: retaining a correct answer need not retain the ability to cite evidence after a later withdrawal. Appendix A gives two concrete cases where the quantity being charged is instead an autonomous register. They illustrate why a joint theory of memory and revision needs both the feasible future answers and the allowed transitions between stored states.

Three limitations are essential. First, the same received prefix must admit one common board. If the system can question the auditor about its own tentative patch, the set of possible continuations depends on the control actions; the fixed-tree conversion proof no longer applies. Second, (1) relies on an unresolved row being blank, a resolved direction staying resolved, and each correct installation having unit cost. Arbitrary recoding or a different definition of harm removes those premises. Third, every guarantee is deterministic, pathwise and exact. No lower bound here prices circuit energy, working memory, average risk, or a permitted probability of temporary damage.

The central distinction survives each example: **a correction can be known too late to write safely**. On this interface, the relevant obstruction is the number of rows still in dispute at an actual prefix compared with the unused opportunities that follow it. The timing of the evidence, not merely the accuracy of the terminal answer, determines whether speculative work was dispensable.

## 8. Verification and provenance

This manuscript synthesizes commit-pinned research packages, not a new kernel run. “Lean” below refers to declarations and checker records at the cited snapshots. A theorem in this prose may combine a checked argument with a written interpretation. The counts include auxiliary and shared declarations and must not be added to estimate independent results.

- **Address audits [S1, S2].** The audit package records 12 modules and 65 named theorems, including the deadline inequalities and finite graph bounds. The hard-path lower bound is verified for a relaxed class satisfying necessary prefix constraints; the inclusion of ordinary deterministic strategies is explained by prefix replay. The intermediate-protection package records 9 modules and 59 named theorems, including (4), the physical schedules, and the affine conversion.
- **Codebooks [S3, S5, S6].** The unrestricted package records 11 modules and 77 named theorems, including the spanning-pair argument, the two exact deadlines for a bad triple and the normal form. Identifying the coordinatewise majority with betweenness is a written binary observation. The alphabet and locality packages record the binary criterion and the two quantifiers of Section 4.1, including the sharp threshold and fixed-process obstruction.
- **Timing and conversion [S4, S7, S8].** The protected criterion and same-level order are checked. The conversion package records 40 modules and 265 named theorems including 211 reused statements. Its general finite-alphabet physical formula (6) is a **written proof** with separate finite-board checks. The large-alphabet orders are checked. The peak-rate package records 63 modules and 375 declarations, including the preceding 265. Its quantitative bounds, one-flip gap and binary $T=2060$ values are checked. Passing to real logarithmic asymptotics and the second-order limit interval are written steps. The proofs of (7) and (8) do not require the arbitrary-clock upper bound in (6).
- **Evidence and summaries [S9–S13].** The cited packages distinguish kernel results, constructions checked by finite enumeration and asymptotic interpretations. Appendix A uses the indicated exact reductions, not an extrapolation from a small-case search.

The principal packages provide source, checksums, independent exact CPU outputs and per-module checker logs. From the corresponding pinned research directory, their documented replay commands are:

~~~bash
python3 -B checks.py | diff -u EXACT.json -
M2_TOOLS=/absolute/path/to/m2-tools bash replay.sh
~~~

The source packages specify Python 3.12, Lean 4.36.0 and a matching prebuilt Mathlib installation. The replay scripts check the manifests, rebuild in a fresh output directory, run the module checker and compare recorded axiom reports. Read the pinned verification notes before treating any statement as covered. This draft makes no priority claim and has not undergone external peer review.

## Appendix A. Changing data and withdrawing evidence are different updates

### A.1 When the originals themselves change

Consider $d$ raw bits kept at fixed addresses. An arbitrary finite sequence of overwrites can include writing the same value again. An autonomous update table maintains a separate summary, and a final query can probe $r$ current raw bits adaptively to answer their OR. Initial data may be encoded at installation. With $k=(d-r)_+$, the exact minimum numbers of summary states for two interfaces are [S9]

$$
W_{\mathrm{blind}}=2^k,\qquad W_{\mathrm{old}}=k+1.
$$

The first update sees the address and new value only. The second also receives the true overwritten value. No additional update probes are available in either case. To attain the bounds reserve $\min(d,r)$ coordinates for the final scan. Store the rest verbatim in the blind model, or maintain their count using the reported old and new values. For $d=64,r=4$, these are 60 and 6 extra bits, respectively, in addition to the 64 raw bits.

Here is the blind lower bound. Call $S$ ambiguous if a common reachable summary can accompany every raw set $X\subseteq S$ of ones, with everything outside $S$ zero. The histories reaching that summary may differ. The zero-answer path of its final query must inspect every address in $S$, or it misses a singleton. Thus $|S|\le r$. Choose a largest such $S$; clearing all bits guarantees an initial example. From that summary set every position of an arbitrary $Y\subseteq[d]\setminus S$ to one in fixed order. The new summary depends on $Y$ but not on $X$. If two distinct $Y,Z$ collide, pick $i\in Y\setminus Z$ after interchanging them if needed. Clear all positions outside $S\cup\{i\}$ in both histories. With no old-value channel the summaries stay identical, making $S\cup\{i\}$ ambiguous, a contradiction. This proves the claimed exponential lower bound. The visible-old-value argument needs a different recurrent-state proof, given in [S9, Section 4].

Allowing a probe at **any** old address is different again. With two bits and no final reads, writing zero leaves the other bit as the answer. Reading that bit before the write and storing the new answer uses two states rather than the three needed with old-value-only access [S10]. For $t$ arbitrary adaptive probes before each overwrite the path-replay bound [S11] gives the necessary inequality

$$
2(d+1)\le 2W(r+1)+tW(W-1).
$$

This is a bound on states, not bits, and not an exact solution of the unrestricted probe problem.

### A.2 When the originals remain but their authority changes

A one-time audit may leave one of four ordinary groups or a reserve group eligible. Each ordinary group contains a record at one of two locations; the reserve has one location. A stable bit $\theta$ and the four choices of location yield 32 initial files. The audit group is seen only during the update. The final answer must contain $\theta$, the ordinary-channel eligibility flag and the unique surviving original address. There are 18 distinct terminal reports. The old and final cuts separately fit in five bits, but a one-flip update needs **six** installed bits. With two flips, five suffice if initial and final readouts may differ [S12].

The obstruction is global. All 32 initial files are distinguishable by some intervention, so five bits would use every vertex of the five-cube. Each of the five terminal address groups must appear in the closed one-neighborhood of every vertex. These disjoint readout sets would each be a dominating set of size at least seven, requiring at least 35 vertices. The finite lower bound and explicit upper tables appear in [S12, Sections 4–5]. Counting the six possible one-flip destinations separately at each starting vertex would miss the obstruction.

For a repeated-withdrawal model [S13], let every original carry the same bit $\theta$, and let the eligible set be any nonempty $S\subseteq[d]$. Each message deletes one named address; deleting an already ineligible address is allowed and unreported. Eligible sets must remain nonempty. A fixed autonomous machine has to output $\theta$ and **some** surviving address after every prefix. It cannot reread the originals or a log. At most one installed bit may change per update.

**Proposition A.1.** With at most one withdrawal the required bits are $2\log_2 d+O(1)$. For arbitrary legal finite sequences the required bits are between $d-\log_2d$ and $d$. At $d=6$ one withdrawal needs exactly five bits, while two already need six.

**Proof.** With up to $k$ withdrawals, two different $j$-element sets for $j\le k+1$ cannot share an initial state: delete their intersection, of size at most $j-1$, leaving disjoint nonempty sets. Distinct stable bits are already distinguishable. Hence the machine needs at least $2\binom dj$ states. For one withdrawal store $\theta$, a primary address, an alternate if available, and a switch bit. Toggle the switch only when the primary is deleted. This proves the one-step order. For repeated use, summing the layer inequalities gives $dW\ge2(2^d-1)$ for $W$ states. Store $\theta$ and the eligibility bits of all but one reserved address; if none of the stored addresses is eligible, the promise of nonemptiness forces the reserve to be valid. This uses $d$ bits and at most one flip per deletion.

For six addresses the two layer lower bounds are 30 and 40 states. The latter rules out five bits even without a flip constraint. For the five-bit one-step upper bound retain $\theta$ and a four-bit index $c$. The following table in [S13] uses addresses $0,\ldots,5$:

~~~text
c       0  1  2  3  4  5  6   7  8  9 10 11 12 13 14 15
owner   5  4  0  2  1  0  2   0  1  1  4  5  2  3  3  3
next    2  0  3  1  5  1  4  15  0  1 14  3 13  9 14 11
~~~

Report the owner of $c$, moving to its next index only upon deletion of that owner. Each transition has Hamming distance at most one. The pairs of owners before and after a move cover every unordered pair of distinct addresses, and each address occurs as a primary. Initialize to any such pair in the eligible set, or just the unique owner for a singleton. This suffices for one withdrawal; the six-bit reserve construction covers any number. $\square$

More generally, the reusable machine admits a description by closed covers, related to the [finite-state reduction method of Higuchi and Matsunaga](https://www.cs.york.ac.uk/rts/docs/SIGDA-Compendium-1994-2004/papers/1996/dac96/pdffiles/30_3.pdf). Associate to each physical state the family of labelled residual sets it may represent. A family must agree on $\theta$ and be a chain under inclusion: deleting the intersection of incomparable members would force incompatible reports. For each state and each deletion, all nonempty residual successors must fit **together** into a single family reachable within the write limit. Conversely these conditions, with coverage of every initial set, suffice. Read a witness from the smallest set of each nonempty chain, choose one common affordable successor per input, and induct on the number of withdrawals. This explains why compatibility for the next question alone is insufficient for reuse.

## Commit-pinned research sources

The numbered sources below are research records in the EM-FloatFormer repository, not separate peer-reviewed papers. Each link selects the version used here.

- **S1.** [Selective audit deadlines and the equal-rank graph comparison](https://github.com/20171806011/EM-FloatFormer/blob/31036bff17a179d526e35db2e62c947f4f4acc34/research/causal-selective-audit-deadline/README.md).
- **S2.** [Intermediate protection in the address-audit model](https://github.com/20171806011/EM-FloatFormer/blob/756d660bef00141049753798e62a57aac1372e94/research/causal-intermediate-protection-price/README.md).
- **S3.** [Exogenous update codebooks: the three-word theorem](https://github.com/20171806011/EM-FloatFormer/blob/cc38da169317360b3efd2dd6e45be9fe52e65f96/research/causal-exogenous-update-codes/README.md).
- **S4.** [Timed capacity and suffix dominance](https://github.com/20171806011/EM-FloatFormer/blob/54686208a0ef497dfcc2d2aa735e59fbf3bc6e1e/research/causal-timed-capacity/README.md).
- **S5.** [Alphabet-dependent safety under one flip per tick](https://github.com/20171806011/EM-FloatFormer/blob/d90d63223572ac69af20cb23c45450c42b1762cd/research/causal-hint-bandwidth/README.md).
- **S6.** [Sharp finite-hint locality versus restriction of a fixed process](https://github.com/20171806011/EM-FloatFormer/blob/0613cb1e0d6b4e84f22205cf4216b2ead385e273/research/causal-finite-hint-locality/README.md).
- **S7.** [Conversion from terminal correctness to zero intermediate harm](https://github.com/20171806011/EM-FloatFormer/blob/d9fc92b949f12b6f170cc0493658a07be4acfb5f/research/causal-protection-conversion/README.md). [Finite-alphabet written proof](https://github.com/20171806011/EM-FloatFormer/blob/d9fc92b949f12b6f170cc0493658a07be4acfb5f/research/causal-protection-conversion/FINITE.md).
- **S8.** [Peak write rates for fixed signal alphabets](https://github.com/20171806011/EM-FloatFormer/blob/c1ee3580dd674dac8a5892b98cd3275297df7987/research/causal-protection-peak-rate/README.md). [Binary rate declarations](https://github.com/20171806011/EM-FloatFormer/blob/c1ee3580dd674dac8a5892b98cd3275297df7987/research/causal-protection-peak-rate/BandEdges.lean); [written second-order analysis](https://github.com/20171806011/EM-FloatFormer/blob/c1ee3580dd674dac8a5892b98cd3275297df7987/research/causal-protection-peak-rate/SECOND_ORDER.md).
- **S9.** [Summary costs for the OR of overwritable bits](https://github.com/20171806011/EM-FloatFormer/blob/703af2a1354dd7d86a2625e87832a0b0aab53e0e/research/causal-revocable-or-summary/README.md).
- **S10.** [One arbitrary-address probe before an overwrite](https://github.com/20171806011/EM-FloatFormer/blob/a9b547c85119e965ccc89de81e2b5d007ab6d9c4/research/causal-overwrite-any-address/README.md).
- **S11.** [Adaptive probes and the clearing-path lower bound](https://github.com/20171806011/EM-FloatFormer/blob/656873dfb835219cff8841256b12300dfd94d715/research/causal-overwrite-probe-replay/README.md).
- **S12.** [One-time updates with a revocable witness](https://github.com/20171806011/EM-FloatFormer/blob/6d2d9b7ad0ba3548ba47330dc18bf9dcb03d3d8d/research/causal-revocable-witness-update/README.md).
- **S13.** [Reusable selection of a live witness](https://github.com/20171806011/EM-FloatFormer/blob/d393730b96e84d042c2569f2840c8c13d5073682/research/causal-live-witness-selector/README.md).

Further details on the distinction between static geometry and timed revision appear in the [batched-write radius criterion](https://github.com/20171806011/EM-FloatFormer/blob/f2689c59414a465acf0ce695235dde451dd1958e/research/causal-batched-writes/README.md), [sharp batch obstructions](https://github.com/20171806011/EM-FloatFormer/blob/b25268dd5644093afb0f63fdb26aa4a3f5406255/research/causal-batch-obstructions/README.md), [codebook capacities by active dimension](https://github.com/20171806011/EM-FloatFormer/blob/10a2fef83fb17ae1d48e04b2eafafd810ea2e4a2/research/causal-safe-code-capacity/README.md) and [physical versus fractional center radii](https://github.com/20171806011/EM-FloatFormer/blob/f7308d2f901bcf6957d85a4db38a525ae07f326a/research/causal-physical-margin/README.md).

## Related literature

- Bettina Richmond and Thomas Richmond. [Metric Spaces in Which All Triangles Are Degenerate](https://doi.org/10.1080/00029890.1997.11990706). *The American Mathematical Monthly* 104(8), 713–719, 1997.
- Ming Li, Bin Ma and Lusheng Wang. [On the Closest String and Substring Problems](https://arxiv.org/abs/cs/0002012). Preprint, 2000.
- Arya Mazumdar, Yury Polyanskiy and Barna Saha. [On Chebyshev Radius of a Set in Hamming Space and the Closest String Problem](https://mazumdar.ucsd.edu/papers/radius_isit.pdf). ISIT, 2013.
- Hiroyuki Higuchi and Yusuke Matsunaga. [A Fast State Reduction Algorithm for Incompletely Specified Finite State Machines](https://www.cs.york.ac.uk/rts/docs/SIGDA-Compendium-1994-2004/papers/1996/dac96/pdffiles/30_3.pdf). 33rd Design Automation Conference, 1996.
