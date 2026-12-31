## 13. One finite score can have noncomputable value

We now separate two questions that are easily conflated. A family of rational numbers could have no uniform approximation algorithm even though each member, taken alone, is computable. §§13–16 prove a **single-instance** result. They are independent of the proofs of the classifications in §§7 and 12; in particular, no extrapolation from shrinking gaps in E is involved.

Allow the output of a permutation test to be a rational number in $[0,1]$ depending on finitely many word-fix bits. Its value is again the supremum of the **mean** over nonempty finite actions. This small change of interface allows us to pay rewards and charge a fixed penalty for violations of local constraints.

**Theorem W.** For every computably enumerable set $A\subseteq\mathbb N$ there is one finite rational test with value of exactly the Turing degree of $A$. A description is effective from a program enumerating $A$. In particular there is one such test whose value computes the halting problem.

Here an oracle for a real supplies rational estimates to any requested precision; the reductions below work with **any** such answers. The proof has three ingredients: simultaneous finite realizations with just three common letters, a contracting time coordinate with bounded losses, and a late reward for a choice made before a test. An unchecked choice at the end would allow cherry-picking successful vertices even for a NO test.

### 13.1 Three letters, without conditioning the sampled root

Use the explicit $\lambda=1/2$ version of S in §2.1 on the machine waiting for $i$ to appear, for $i=0,1,\ldots$. Write $T_i$ for the resulting Boolean tests. We need new tests $Q_i$ on a common triple $s,a,b$ such that

* if $i\notin A$ then every finite triple scores at most $1/2$ on $Q_i$;
* for any finite subset of $A$, one finite triple passes every indicated $Q_i$ at every point.

We require the second statement on **all** points, not on a subpopulation. Take the number $m_i$ of letters of $T_i$ positive by padding. Choose $d_i$ strictly larger than all previous periods and all previous offsets, divisible by all previous periods (start at 1). Use positions
\[
 p_j=d_i j,\qquad r_j=d_i(m_i+1)(j+1),\qquad
 h_j=r_j-p_j,\quad 0\le j<m_i.
\]
Take period $L_i>\max_j r_j+d_i$. All positive cross differences $r_t-p_j$ are distinct by reduction modulo $m_i+1$ after dividing by $d_i$, and they exceed or equal $d_i$. Replace letter $j$ of $T_i$ by the word
\[
 \prod_{v=0}^{L_i-1} s^{-v}\,[a,s^{-h_j}bs^{h_j}]\,s^v ,
 \qquad [u,w]=uwu^{-1}w^{-1}.
\]
Take the factors in the displayed index order, and invert the whole word for an inverse. This gives $Q_i$. Arbitrary substituted words act by permutations, proving the NO assertion.

For a perfect action $(g_j)$ of $T_i$ on $\Omega$, take the product of a cyclic slot of order $L_i$, the set $\Omega$, and two layers. Let $s$ advance the slot. At $p_j$ use $a$ equal to $g_j$ in layer zero, identity in layer one. At $r_j$ use $b$ swapping layers and applying on both a reversing involution for $g_j$ (negate the index within each cycle). Elsewhere these letters are identity. The commutator above is supported at the single slot $p_j$, where it acts by $g_j$ on **both** layers: conjugating the inverse of the layer-zero action by the swap gives the forward layer-one action. The product acts by $g_j$ throughout. For another test's word this commutator is trivial on our factor: a later offset is divisible by $L_i$, and an earlier one is smaller than $d_i$; all cross differences are positive and below $L_i$. Thus the product of any finitely many desired factors realizes exactly their respective actions, with all foreign factors untouched. Use a singleton for the empty product.

### 13.2 A finite clockwork

Fix $k=32$ **locally in this chapter**. The common letters are $s,a,b$, the clock letter is $S$, and the time letters are $h_1,\ldots,h_k$ (the offsets of §13.1 are no longer in use). Each is a permutation. Use finitely many additional register permutations and colors, the latter implemented by fix bits as in §2.4. Use total binary encodings of colors; illegal states can be assigned a default interpretation and counted as a failed rule. The child index $c$ takes exactly the $k$ possible values. Write $L$ for the leaf set and $p(x)=h_{c(x)}x$. Require locally:

1. $[c(x)=u]=[h_ux\notin L]$ for each $u$. Every $h_u$ commutes at the root with each of the eight signed letters $s^{\pm1},a^{\pm1},b^{\pm1},S^{\pm1}$. The three common letters and their inverses preserve $c$, membership in $L$, and an activation bit $D$.
2. Run a fixed deterministic counter program, starting in its initial state at every leaf. It uses finitely many nonnegative integer counters initially zero. A step branches only on state and zero tests, changes counters by $-1,0,1$ without underflow, and may emit a command. For a counter use a permutation $R$, with zero read as $Rx=x$. Initialize $Rx=x$ on $L$, and for update $\Delta$ require
\[
 R(p x)=h_{c(x)}S^\Delta R(x).
\]
Require the corresponding next state at $p x$. Use one more permutation $V$ initially identity at leaves with the same update $+1$ at every step; require $Vx\ne x$ off $L$. This second check prevents a short clock cycle from faking a zero.
3. The program computes $Q_i$ successively, expanding a finite truth table to a conjunction of clauses. It never queries $A$; it uses the effective construction of S on the waiting program. An instruction stream with finite states and counters suffices: simulate a tape by two stacks of digits in a fixed base larger than the tape alphabet, using positive digits and zero for an empty stack. Keep the current symbol in the state. Push multiplies by the base and adds the digit; pop divides with remainder, returning blank for an empty stack. Transfer to a zero scratch counter by unit steps, counting up to the base in the finite control for multiplication or division, and transfer the result back. Thus each tape step takes finite time using only the stated updates. Extra arithmetic or output steps emit idle commands where necessary. In particular all output times below are computable from $i$ without deciding $i\in A$.
4. For each $i$ emit BEGIN at time $t_i$, setting a conjunction bit to one. Then for each clause clear an OR bit, evaluate its literals and update that bit, and AND the completed bit into the conjunction. For each literal first RESET a permutation accumulator $U$, then emit one LEFT command per signed common letter in the walk, then OR-FIX or OR-MOVE. The update is
\[
 U(p x)=h_{c(x)}W(x)
\]
where $W$ is identity on RESET, $gU$ on LEFT-$g$, and $U$ otherwise. Initialize $U$ to identity on leaves. OR uses $[Ux=x]$ or its negation. Use initial zero work bits at leaves; all changes of bits or registers take effect at the next time, holding unchanged bits otherwise. At time $j_i$ emit REWARD using the completed conjunction $P$. Require $D(px)=D(x)$ from BEGIN through the transition just **before** REWARD, not at REWARD. This uses only an in-progress flag in the state. Initial $D$ and the value for a new computation are free. Pad with idle commands so
\[
 0\le t_i<j_i<t_{i+1},\qquad j_i-t_i\ge i+1+\ell_i
\]
where $\ell_i$ is the total number of signed common letters over all occurrences of literals of the expanded $Q_i$. Empty clauses and empty conjunctions obey the same rules.

Let $B$ be the set of roots failing any of these checks. Set the local reward $G=[\mathrm{REWARD}]D(2P-1)$; it can be negative. All checks and the reward are functions of finitely many word-fix bits. In particular there are no unbounded integers in the local alphabet, and $p$ is used by finite case distinctions only. State, work and color checks concern the root and specified neighbors. The clock comparisons do not presuppose that registers commute with time letters.

### 13.3 Why bad time histories have bounded total effect

Write $\mu$ for uniform probability and $\beta=\mu(B)$. Summing the index rule gives
\[
 \left|\mu(L)-(1-1/k)\right|\le\beta .
\]
For nonnegative measures let $T\nu=k^{-1}p_*(\nu|_{B^c})$. Its total mass is at most $\|\nu\|/k$, and $T\mu\le \mu|_{L^c}$: each good source goes to a nonleaf, and each time permutation has at most one source there. Put $d_0=\mu|_L$ and $d_j=T^j d_0$. By induction $\sum_{j\ge0}d_j\le\mu$. The nonnegative residual $\mu-\sum d_j$ has mass at most $\beta/(1-1/k)$. Indeed it is the sum of all iterates under $T$ of $\mu-d_0-T\mu$, whose mass is at most $\beta$ by summing the individual index equalities on good vertices ($\mu(L^c)-(1-\beta)/k$ is at most $\beta$, since failed vertices contribute at most $k$ each to the count). Thus we sample paths from leaves, discounting by $k^{-j}$ for a path of length $j$. Even if we start with **all** leaf paths of all lengths, the total discounted mass of paths with a first bad source before their endpoint is at most $\beta/(k-1)$: sum over the preceding good segments $d_l$, then over positive extensions.

There is a stronger estimate because verifying an accumulator can require commuting a long word. Let $\mathcal R$ consist of identity and the register letters, including $U,V$, and put $r=|\mathcal R|$. Define $B_m$ to contain roots $x$ from which one can reach $B$ by first applying some $R\in\mathcal R$, then a word of at most $m$ of the eight signed letters. It has mass at most $r9^m\beta$, by padding with idle letters. For a path $x_l=p^l x$, $x\in L$, of length $j$, discard it if some $x_l$ belongs to $B_{j-l}$, $0\le l\le j$. Counting the **first** obstruction, and using $\sum d_l\le\mu$, the sum of discounted discarded masses over all lengths is at most
\[
 E_0\beta,\qquad E_0=\frac{r}{1-9/k}.
 \tag{13.1}
\]
Indeed with $m=j-l$ the contribution is at most $k^{-m}\sum_l d_l(B_m)$. The number of different time-letter sequences does not multiply this bound. There is just one path from each starting point.

On a retained path freeze its chosen time letters. A register updated by left multiplication by one signed letter or identity at each step, starting at the beginning or at its last RESET, has value at time $u\le j$ equal to the frozen product of the first $u$ time steps applied to the corresponding accumulated word at **the leaf**. To verify this formula, expand the register updates backwards. At step $l<u$ move the already expanded future suffix, of length at most $u-l-1$, past $h_{c(x_l)}$ at the new letter applied to $R x_l$ (or at $x_l$ on reset). The required commutations are at distance at most $u-l$ from a permitted starting register image. Before a reset, carry just the word past the earlier time steps at $x_l$ with the same radius bound. This argument uses the actual instructions, even before confirming they are correct. The frozen product is bijective, so equality to the current vertex is exactly fixation of the leaf by the accumulated word.

Every point of the path past time zero is a nonleaf. Thus the clock test forces $S^u x\ne x$ for $1\le u\le j$. Induction now makes all zero tests correct, as counters at time $u$ are between 0 and $u$. Hence the emitted commands are the intended ones and each literal in the computation is evaluated at $x$. The conjunction is correct, and the activation at REWARD is the one at BEGIN. This proves
\[
 \int G\,d\mu\ \le\
 \sum_i k^{-j_i}\!\int_L D(p^{t_i}x)(2Q_i(x)-1)\,d\mu(x)
 +\left(2E_0+\frac1{1-1/k}\right)\beta .
 \tag{13.2}
\]
For clarity, replace $\mu$ by $\sum d_j$, at the stated residual cost; on retained paths the integrands agree and on discarded paths either term has magnitude at most one. This also accounts for paths dropped by $T$.

### 13.4 Charging the possible selection bias, then attaining the bound

For $i\notin A$ put $W=L\cap\{x:D(p^{t_i}x)=1\}$. For a common letter $g$ or its inverse, the implication $x\in W\Rightarrow gx\in W$ holds except on a set of $\mu$-mass at most
\[
 \sum_{l=0}^{t_i} k^l\beta\le 2 k^{t_i}\beta .
\]
Indeed, if all the roots $p^l x$ through that time are good, invariance of $c$ and commutation propagate $p^l gx=g p^l x$, and the leaf and activation checks give the assertion. The bound uses indegree at most $k$, with **no** assumption about correctness of the program. Complete the internal arrows of each letter on $W$ to a permutation. Forward and inverse differ from the original arrows there on at most the displayed mass. For nonempty $W$ the modified $Q_i$ accepts at most half of $W$; the measure of starting points in $W$ with a changed walk is at most $2\ell_i k^{t_i}\beta$ by measure preservation of each modified prefix within $W$. The integral in (13.2) is therefore at most $4\ell_i k^{t_i}\beta$, also true for empty $W$. Its discounted bound summed over NO indices is at most $4\beta$, using $\ell k^{-\ell}\le1$ and the padding. For YES indices use the upper bound $\mu(L)$. Because the $j_i$ are distinct positive integers, their weights sum to at most $1/(k-1)$.

Choose the integer
\[
 K=\lceil 2E_0+1/(1-1/k)+6\rceil,\qquad
 \tau_A=(1-1/k)\sum_{i\in A} k^{-j_i}.
\]
Then the mean of $G-K[B]$ is at most $\tau_A$. Conversely, truncate a full $k$-ary tree at depth $N$, pointing from the leaves toward the top; there are $k^{N-j}$ vertices at time $j$. Give siblings distinct indices. For each index the designated arrows are a bijection onto the nonleaves; extend to a permutation by any bijection of the complements. Use arbitrary top index. Take the product with a common model from §13.1 for the finitely many completed YES tests, a cyclic clock of length $>N$, and a spare bit for the colors. Time letters act on the tree only. At each level give each counter and the clock register their actual powers of the clock shift, and $U$ its accumulated common word within that level. The control and work colors are the true generated values at every point. Put $D=1$ on the intervals for YES tests, zero on the others, constant over each level. No decision procedure for $A$ is needed to show existence of these finite witnesses. All checks succeed off the top. The top's mass tends to zero, and the weights of all other levels converge in sum to the geometric weights $(1-1/k)k^{-j}$ (the omitted geometric tail vanishes). Thus the supremum is $\tau_A$.

Normalize the local score to
\[
 h=\frac{G-K[B]+K+1}{K+2}.
\]
Its values are rational in $[0,1]$; its value is $(\tau_A+K+1)/(K+2)$. Given $A$ as an oracle the sum is computable by its geometric tail. In the other direction, subtract earlier contributions in order and divide by $(1-1/k)k^{-j_i}$. The remaining NO case is at most $1/(k-1)$ and the YES case is at least one. Fixed accuracy $1/4$ at this rescaled step suffices to decide each bit. This proves Theorem W. $\square$

### 13.5 Nonattainment and a sharp boundary for the test alphabet

In fact on **every** $n$-point action,
\[
 v(h)-E h\ge\frac{6-5/(k-1)}{(K+2)n}.
\]
The discounted NO loss term in the upper estimate was at most $4\beta/(k-1)$ before rounding up, and the YES bias at most $\beta/(k-1)$. Also $\beta\ne0$: otherwise there is a leaf, all lengths of its path are retained and the clock at that leaf could have no finite period. Thus $\beta\ge1/n$. Conversely the raw witness mean at depth $N$, activating only completed YES tests, is exactly
\[
 \left(\sum_{i\in A,\ j_i\le N} k^{-j_i}-Kk^{-N}\right)
        \bigg/\sum_{j=0}^N k^{-j},
\]
since each top vertex violates the index rule and all lower vertices pass. Its deficit is at most $(K+1/k)k^{-N}$ by the geometric tail. This is **not** an effective size bound; the completed YES indices and their witnessing models need not be computably selectable.

A rational test with common denominator $d$ can be changed to a Boolean test without changing its supremum. Add a permutation $z$ and colors $0,\ldots,d-1$. Check that the root belongs to a cycle of length exactly $d$, the colors advance by one modulo $d$ throughout that cycle, and the old scores are constant there. Reject on failure, otherwise accept if the root color is less than $d h$. These are fixed finite walk checks. Each whole cycle contributes at most its old mean. Conversely lift any old action by a $d$-cycle and a spare bit for the color readers; the means agree.

For any finite list of $m$ generators (pad to $m\ge1$), just **two** new permutation letters suffice to preserve the supremum. Use slots of period $L=2^{2m+1}$ with shift $s$ and put the two local operations of §13.1 for generator $j$ into a **single** letter $c$, at $p_j=2^{2j}$ and $r_j=2^{2j+1}$ respectively. Their difference $h_j=2^{2j}$ occurs only once among the directed differences of active slots: factor a positive difference as $2^b(2^{a-b}-1)$, and negative differences modulo $L$ are too large. Hence replace that generator by
$\prod_{v=0}^{L-1}s^{-v}[c,s^{-h_j}c s^{h_j}]s^v$.
As in §13.1 this realizes any given old action on every slot and both layers. Arbitrary pairs evaluate to permutations in the other direction. Both conversions preserve the nonattainment lower bound above since the comparison from an arbitrary new model uses its same $n$ points. They need **not** preserve the optimum at each fixed size in the reverse direction.

With only one permutation letter all mean scores are mixtures over cycles; the bit for exponent $e$ on a cycle of length $l$ is $[l\mid e]$. The maximum is attained among lengths up to $1+\max |e|$ (empty maximum zero). Thus one letter is decidable while two already suffice for all the degrees in W, even with Boolean output. This generator boundary concerns the **source** model, not the number of answer columns of the compiled table.
