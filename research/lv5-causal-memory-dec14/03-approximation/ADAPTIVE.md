# Spending the schedule: public order, feedback, and the price of a clock

This note uses the [main model](PROOFS.md), including strict support, the two late questions, the same full-history reference, and the rule that **all information crossing between reads is in a finite tag**. A public clock means the current read number only. Unless fixed in advance, the order of earlier reads, the choice of a trigger time, the current per-stream counters, the sequence of actions and the past receipts are **not free observations**. A tag must choose both the next stream (when selectable) and the current cue route. All claims count persistent states, not the computation or transient workspace needed to manipulate a tag.

## 1. Exclusive public schedules: the preferred order reverses

The proof of the margin theorem is local at every cut. Write
$\ell_b(i,j)=|\min(i,b)-\min(j,b)|$.
The same truncated comparator achieves at most $2(2^{\ell_b(i,j)}+2)$ states at all cuts simultaneously with the errors stated in the main proof. Conversely, one cut with fewer than a constant times $2^{\ell_b(i,j)}$ labels violates the appropriate error floor at resolution $b$. Changes of $O(1)$ in the required precision shift every $\ell_b$ by at most that much. This gives an additive-constant **per-stage bit profile** with a simultaneous construction. There is no fresh quantizer or full-history reread at a cut.

If the admissible **public**, preselected schedules are paths in a grid DAG with fixed edge restrictions, substitute the smallest feasible maximum $\ell_b$ in the main theorem. Calculate it by giving the origin cost zero and each reachable vertex the maximum of its local lag and the least predecessor cost. Backtrack a minimizing predecessor to obtain a single working schedule. Multiple mutually exclusive hardware modes can be represented by disjoint copies of the grid. These claims concern selection before the data, not a policy that observes the whole past or freely rereads a trace.

For a concrete reversal take $n=4a$, $\varepsilon=2^{-n}$, $\kappa=1$, with a choice between just two modes:
\[
 \pi_A=(XY)^{2a} X^{2a} Y^{2a},\qquad
 \pi_B=(X^a Y^a)^4.
\]
They are exclusive: switching from one mode to the other in the middle is **not** permitted. At $b=2a$ their peak lags are $1,a$, while at $b=4a$ they are $2a,a$. Thus the two bit costs are $O(1)$ vs $a+O(1)$ for mean regret, but $2a+O(1)$ vs $a+O(1)$ under the worst posterior history criterion. Both keep $V$ exact and use the same $\varepsilon$. The preferred acquisition order reverses by an unbounded additive number of bits. The [audit](evidence/burst.txt) checks the lag arithmetic for the first 100 values of $a$; the scaling conclusion uses the written margin theorem.

## 2. Feedback over the acquisition order

Here $\pi$ itself is **not** public in advance. After a fixed first $X$ read, on each of the next reads the tag chooses the next unused most-significant digit of $X$ or $Y$ and the route. Every observable path must take exactly $n$ of each, then request $T$ (with $D$) once. There is no signal identifying the remaining supply or triggering the final request. A legal finite controller must issue these commands from its own tag and the public stage if supplied. For the proof one may couple all orders on a common draw of the two finite streams, independent of the cues. A physical implementation instead samples each requested coordinate freshly from its strictly positive conditional law given the hidden target and the canonical coordinates generated so far, even if the routed signal was replaced by noise. Thus no noiseless future signal needs to be stored initially. Ordering does not change the correct-route full-information answer. We impose a hardware imbalance condition: **on every path there must be a cut with $i-j\ge D_0$**, for a prescribed $1\le D_0\le n$. This requirement applies even on paths where the comparison is already settled. It is a net unmatched-digit requirement, *not* a demand for $D_0$ consecutive reads. Use $D_0$ rather than $D$ to distinguish the imbalance from the last observation of $V$.

Let $M^\star$ be the smallest peak number of stage tags giving both late reference risks exactly, including the cue. Put $L=\min(D_0,n-D_0+1)$. Then
\[
 \boxed{\quad B^\star_{\rm adaptive,clock}=\lceil\log_2 M^\star\rceil
     =D_0-\log_2 L+O(1).\quad}
\]
The constants are uniform. For $D_0\ge2$ the best **fixed** admissible order requires exactly $2^{D_0+1}$ peak tags, i.e. $D_0+1$ bits: the mandatory cut has $2^{D_0}$ pending words per cue, and the fixed schedule $X^{D_0}Y^{D_0}(XY)^{n-D_0}$ attains that peak by the main compiler ($2^{D_0-1}+2\le2^{D_0}$). For $D_0=1$ the fixed-order discrepancy is bounded by an absolute constant. This adaptive theorem is about exactness; the approximate formulas for preset interleavings must **not** be applied to a data-dependent order without a separate argument.

### A. First-hit lower bound with an arbitrary finite horizon

It suffices to consider deterministic controllers: exact optimality and validity on a finite positive tree force these conditions almost surely over any independent tape, and fixing a good tape leaves a clocked deterministic controller. We freeze a full sequence of routing cues and follow diagonal words $X=Y=x$. The first hit of the imbalance must have counts $(j+D_0,j)$ because counts change by one. With $w$ the common length-$j$ prefix, let $F_j(w)$ be the set of $D_0$-bit words $u$ such that the first hit is there on diagonal strings beginning $wu$. This is well-defined: a diagonal execution reaching this cut cannot have read any later digit of either stream; changing the unknown tail cannot affect the hit.

For each fixed $j,w$, distinct words $u$ in this set require distinct tags at that time. Indeed choose the future $X$ tail identically for two such prefixes. Complete $Y$ identically to the smaller complete $X$, with $T=-1$, same cues and $D$. Both completions preserve the prefixes up to the hit. With one shared label, the policy chooses the same sequence of future streams and routes as the remaining receipts agree. It must give the same $H$ answer, contradicting the required opposite signs. Every chosen observable completion is in support, including under this adaptive order. Thus $|F_j(w)|\le M^\star$. Since each length-$n$ word hits somewhere, elementary counting gives
\[
 2^n\le(n-D_0+1)2^{n-D_0}M^\star .
\]

Counting times alone could falsely suggest that unlimited extra clock ticks remove almost all the cost. To exclude that possibility, let $a_t$ be the count of length-$t$ strings which have not incurred any forbidden occurrence $wu$ with $u\in F_{|w|}(w)$, where the block begins immediately after the prefix $w$. Then $a_0=1$, $a_n=0$. For $t<D_0$, $a_t=2a_{t-1}$ if $t>0$. For $t\ge D_0$,
\[
 a_t\ \ge\ 2a_{t-1}-M^\star a_{t-D_0}.
\]
Each newly lost string has an avoiding prefix of length $t-D_0$ and at most $M^\star$ forbidden endings for that prefix. The forbidden sets may depend on the entire prefix, not only its length. If $0<q\le2$ and $M^\star\le(2-q)q^{D_0-1}$, induction gives $a_t\ge q a_{t-1}$ by applying the prior $D_0-1$ inequalities to $a_{t-D_0}$. This contradicts $a_n=0$. Take $q=2-1/D_0$; Bernoulli's inequality gives $(2-q)q^{D_0-1}\ge 2^{D_0}/(4D_0)$. Together with direct counting this yields $M^\star\ge2^{D_0}/(4L)$. No stationarity or independence of the rule selecting the hit is used.

### B. One controller attaining the logarithmic saving

Choose an integer $\ell\ge1$, $S=2^\ell$, $r=D_0-\ell$ with
\[
 S\le n-D_0+1,\qquad S-1+2\ell\le r.
\]
When $L\ge4$, choose $S$ the largest dyadic integer at most $\min(n-D_0+1,D_0/4)$; if this gives $S<2$, or $L<4$, use the fixed controller instead. Whenever the adaptive construction is used, $S\ge L/8$ and $S-1+3\ell\le D_0$. If no such positive $\ell$ is used, $L$ is bounded by an absolute constant.

1. Read $r$ digits of $X$. Use the last $\ell$ of this initial buffer as an unsigned selector $J\in[0,S-1]$. Until the trigger, at each checkpoint $t=r+2j$ with $j<J$ take one $Y$ and one $X$, comparing the oldest waiting $X$ with that $Y$. This maintains a length-$r$ backlog at checkpoints. If comparison is not yet decided its entire pending word is stored. At these checkpoints the original selector is still among the pending bits, so $J$ is **not** a second register. The count $j$ is recovered from $t$.
2. At $j=J$ append $\ell$ further $X$ reads, reaching $D_0$, then take $\ell$ of $Y$ to return to lag $r$. At expansion phase $1\le k\le\ell$ the stage is $t=r+2J+k$. At drain phase $1\le h<\ell$ it is $t=r+2J+\ell+h$. The tag identifies the phase. The **current public stage and phase** therefore recover $J$; the original selector bits can be omitted from the backlog representation during the excursion. Their location is known and they are still present throughout because $J+h\le r-\ell$. This argument does not give the decoder a public record of when the excursion started.
3. At the end of the excursion restore those bits and resume $Y,X$ alternation while any $X$ remains, then consume the last $Y$ digits. After rejoining at lag $r$, the public time and the post-excursion mode identify all needed counts. Never look up the old choices. If a mismatch has arisen, keep the settled comparison sign; one may still implement the same schedule with the unused payload, or drop it, trigger at the next available checkpoint if not triggered yet, and finish the legal trajectory without consulting the payload again. A final tie is broken by $T$. Always follow the routing cue and return the stored $V$ answer $D$ if asked.

At any stage the waiting and post-excursion modes each have at most $2^r$ possible payloads (initial filling is disjoint in time). At a fixed expansion phase $k$ there are at most $2^{r+k-\ell}$ payloads, and at drain phase $h$ at most $2^{r-h}$. **Different candidate trigger times can overlap at one stage**; one must sum these phase counts, not take the largest. Their sums are below $2^{r+1}$ and $2^r$ respectively. With three comparison signs and two route cues the peak is at most $30\cdot2^r\le240\cdot 2^{D_0}/L$. This is a single finite-width causal policy. The trigger is not known in advance, and it does not change the total number of reads.

### C. Where the clock enters

If there is **no public clock**, use a deterministic time-homogeneous controller whose tag must choose the next stream or final request, with the same receipt alphabet on all intermediate reads. There is no external end marker, physical counter readout or random tape position. The same tag cannot occur at two different times, because a common positive-probability continuation would force a final request too early on the shorter prefix. If it forced a different illegal stream even earlier, that already contradicts validity. Hence at least $2n+1$ command states are required, counting the initial one. More importantly, the sets of first-hit labels at different $j$ are disjoint. Write $M_j$ for their sizes. Replacing $M^\star$ by $M_j$ in the per-time first-hit count yields $\sum_j M_j\ge 2^{D_0}$. Conversely coding the stage into the fixed controller above uses $O(2^{D_0}+n)$ total states (geometric sums during the initial imbalance and its drain, bounded width thereafter). Thus **both** the adaptive and fixed-order autonomous costs are $\log_2(2^{D_0}+n)+O(1)$ bits. This is a model-boundary check on the adaptive construction. With a freely visible schedule log or a pulse telling the controller when to issue the last command, the no-clock proof would not apply.

## 3. What was checked

[Burst.lean](src/Burst.lean) proves the count-recurrence implication, the explicit Bernoulli threshold, the incompatibility with zero survivors, selector-position and clock arithmetic, and a geometric count. The derivation of the recurrence from controlled histories, the controller construction, all-horizon budget assembly, and the no-clock argument above are **written**, not asserted as complete Lean formalizations. The [CPU implementation](burst.py) uses only the current tag and stage to select the stream, then the incoming bit to update. The prescribed cue bit is factored separately, contributing a factor of two in counts. Its independent verification sidecar retains the actual counters, unresolved pending word, comparison sign and whether the mandatory hit occurred. It checks all reachable states and both bit extensions, that each command is determined before the receipt, that a tag has an unambiguous sidecar state, and that all paths finish at $(n,n)$ having hit the threshold. For $n=23,D_0=16,\ell=3$ its 565,554 checked **signal-bit** transitions yield an upper bound of **29,716** total nonterminal labels including cues (15 bits), against **131,072** (17 bits) for the best fixed schedule. This finite adaptive count is a construction, not claimed minimal. The [exact output](evidence/burst.txt) includes smaller cases.
