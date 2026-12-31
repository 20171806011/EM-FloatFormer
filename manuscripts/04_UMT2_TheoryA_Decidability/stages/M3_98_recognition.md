## 20. Recognizing the decidable cases is itself hard

A finite-block witness and a way to approximate the answer are different kinds of positive structure. We classify the recognition problems as well. All the classifications here are many-one classifications for ordinary finite inputs. They apply at **each** fixed rational $0<D<1$.

**Theorem Z.**

1. The language $R_J=R_b/b$ **for some finite $b$** is $\Sigma^0_2$-complete. The lower bound holds even on a family with uniformly approximable rates, and needs **no** outside game theorem.
2. Each of “$R_J$ is a computable real”, “$R_J$ is rational”, and “$R_J$ is algebraic” is $\Sigma^0_3$-complete. The lower bounds use S. Moreover there is a single reduction with cofinite indices giving rational answers and all other indices in a specified hardness construction giving **noncomputable transcendental** answers.
3. In each case fixed dimensions suffice on rational tables, even with a fixed zero pattern, transitive inputs and entries affine in a single rational parameter. For binary losses the same classifications follow with growing dimensions. The complements have the dual classifications.

The statements about rational and algebraic numbers concern the **rate in bits**, not its exponential. These recognition problems do not assert that a positive answer automatically supplies an effective witness. We write $\Sigma^0_3$ for $\exists\forall\exists$ on a recursive predicate and $\Pi^0_3$ for its dual.

### 20.1 Upper bounds

By §8.3 and (8.2), the first condition is
\[
        \exists b\ge1\ \forall n\ge1:\quad R_b/b\le R_n/n .
\]
The inner comparison is decidable since the exponentials are algebraic; compare cross powers. In contrast at $D>0$ even one equality $R_J=(\log K_b)/b$ is equivalent to zero rate, by §16.4 and §8.1.

Let $u_i$ be a computable decreasing sequence (allowing ties) of rational upper bounds tending to $R_J$. It exists uniformly by §7.2. The rate is computable exactly when some program enumerates rationals $q$ satisfying both:
* every emitted $q$ is $\le u_i$ for all $i$;
* for every $k$ some emitted $q$ and some $i$ satisfy $q+2^{-k}>u_i$.

One direction follows by enumerating certified lower estimates, the other by dovetailing until the gap is small. With a program index existentially quantified these are $\Sigma^0_3$ conditions: use bounded-time enumeration records. For rationality or algebraicity instead existentially specify a rational or a real algebraic number. Equality with that computable target is $\Pi^0_2$ by using the two conditions above with its own lower estimates tending to the target. Algebraic targets are effectively listed by the root procedures of §8.3, including rational roots.

### 20.2 Two elementary index sets, with explicit reductions

Let $A_e$ be the set enumerated by program $e$ (ignore repetitions and ill-formed outputs). The predicate “$A_e$ finite” is $\Sigma^0_2$-complete. Boundedness of all outputs gives membership. For $\exists i\,\forall j\,P(e,i,j)$ enumerate at stage $s$ the least $i\le s$ passing all $j\le s$, or $s+1$ if none. A good index bounds the outputs eventually; otherwise they escape every bound.

We also need an effective map from
\[
                    \exists i\ \forall j\ \exists k\ P(a,i,j,k)
 \tag{20.1}
\]
to a c.e. set $A_e$ that is cofinite in the true case and **not computable** in the false case. For each $i\le s$ track the greatest $m\le s$ such that every $j<m$ has a witness $k\le s$. This nondecreasing length grows without bound exactly for a good $i$. Maintain markers indexed $0,\ldots,s$, each a distinct number currently outside the enumerated set. At stage $s$:
* for each length increase at $i$, cancel all existing markers of index at least $i$;
* for each new appearance $h$ in a fixed enumeration of the halting set do the same from index $h$ onward;
* enumerate every canceled marker, and refill missing indices through $s$ by successive fresh naturals in order, never reusing a number.

At least one new number is allocated per stage. Thus the complement consists precisely of the markers never canceled after allocation. A good $i$ leaves at most $i$ such markers. Without one, each marker index $j$ suffers only finitely many cancellations, from the finitely many lengths and halting indices at most $j$. With an oracle for the resulting set search stages $s\ge j$ for a current marker of index $j$ outside that **final** set. At the first such stage, no later appearance of $j$ in the halting enumeration is possible. This decides halting, proving the claim. All operations in the construction itself were effective. In particular this also proves $\Sigma^0_3$-hardness of cofiniteness (membership follows from a bound beyond which every number is eventually listed).

### 20.3 A clock that may stop, without rewarding short trees

We first prove part 1. This detail is necessary: simply cutting off the top of the trees in §13 changes the normalizing denominator. Let $k=4$, $x=k^{-e}$ for $e\ge1$. Use a fixed counter program with the two payments of S₁ at $t$ and $2t$ for a selection at time $t$. It then simulates enumerator $t$, emitting $+1$ at a separate later step for each **new** integer printed. Store previously printed numbers on the simulated tape. After a computation ends, idle. Write $J_t$ for the (possibly finite) list of emission times; all are distinct and exceed $2t$. If no selection is made, pay nothing. The reference total for choice $t$ is
\[
             2xy-y^2+\sum_{j\in J_t} k^{-j},\qquad y=k^{-t}.
\]
It is uniquely maximized at $t=e$: the tail is at most $y^2/(k-1)$, less than $(x-y)^2$ for $t\ne e$. Write $F_e=x^2+\sum_{j\in J_e}k^{-j}$, so $0<F_e<1$. This is **uniformly computable** from $e$: simulate the clock program through the desired time and use the geometric bound on the rest.

Use the register, state and clock rules of §17.4 with the waiting bit of §17.1, no common letters, and the following modified geometry. Partition the vertices into active vertices $A$ and dummies $Z$; leaves $L$ and terminals $T$ are subsets of $A$ (their intersection is allowed). Give every active vertex an index $c$ in $[k]$, and each terminal an extra color $b$ in $[k-1]$. Require at **every** vertex
\[
 [x'\in A\setminus T,\ c(x')=u]=[h_u x'\in A\setminus L],\quad u\in[k],
 \qquad
 [x'\in T,\ b(x')=v]=[f_v x'\in Z],\quad v\in[k-1],
\]
where the $f_v$ are extra permutation letters. Here $x'$ denotes a vertex, not the parameter. Use total bit encodings, with defaults and a rule failure on illegal codes. The time letters $h_u$ commute with the two signed clock steps at all vertices. Check initialization on leaves, nonzero elapsed time off the leaves in $A$, and the state and register updates **only from active nonterminals** to their selected parents. At a terminal require an idle waiting step without selection, the initial step, or a state at or after payment of the negative reward: it is forbidden to stop on the positive selection step or before paying back the scheduled $-1$ once selected. In particular a terminal at $2t$ still pays $-1$. Test the payment command itself (including its zero test), not just a countdown state. The reward $G$ is read on every active vertex including terminals, and zero on dummies. These are finite rules using a finite number of colors. Let $\beta$ be the failed fraction.

The first family of indicators gives
$|k\mu(A\setminus L)-\mu(A\setminus T)|\le k\beta$.
The second gives $|\mu(T)-(k-1)\mu(Z)|\le(k-1)\beta$. Combining,
\[
                   |\mu(L)-(1-1/k)|\le2\beta. \tag{20.2}
\]
Use the contraction of §13.3, now $T_0\nu=k^{-1}p_*(\nu|_{A\setminus(T\cup B)})$ where $B$ is the failed set and $p$ is the selected parent. We have $T_0\mu\le\mu|_{A\setminus L}$ by the index rule, and the residual $\mu|_A-\mu|_L-T_0\mu$ has mass at most $\beta$ by counting the right-hand index indicators with source in $B$. Thus $\mu|_A-\sum_{j\ge0}T_0^j(\mu|_L)$ is nonnegative with mass at most $\beta/(1-1/k)$, by the geometric series.

For each leaf follow the deterministic path **through** the first terminal if present, with discount $k^{-j}$ at depth $j$. In the last sum only paths with all earlier sources good occur. Discard a path of length $j$ if it meets an obstruction $B_{j-l}$ at level $l$ as in §13.3, now with just the two signed clock steps. For $r$ register images including identity, the total discarded mass is at most $E\beta$ with $E=r/(1-3/k)$ by the first-obstruction argument there. At a retained endpoint the actual state and payment equal their reference values on this path. **For a given leaf, retained lengths form an initial segment**: the forbidden radii only increase with the length and a terminal has no successor. At a genuine retained terminal the partial reference sum is $\le F_e$, since no negative payment remains if a choice was made. The same bound holds on an infinite retained path. A path truncated by an obstruction could be missing its negative payment. If $j$ is the first nonretained length after a nonterminal (including $j=0$ for a bad start), its prefix overshoots $F_e$ by at most $k^{-j}/(1-1/k)$ by extending the reference computation arbitrarily. Such a length $j$ is counted in the discarded mass: its earlier sources are good. Charging also the actual discarded endpoints and the residual proves
\[
 E_\mu G\le (1-1/k)F_e+
 \left(2+\frac1{1-1/k}+\left(1+\frac1{1-1/k}\right)E\right)\beta .
\]
Choose a fixed integer $K$ strictly larger than this coefficient and use $(K+1+G-K[B])/(K+2)$ as local score. An action with any failed point scores strictly less than the proposed value
\[
                 v_e=\frac{K+1+(1-1/k)F_e}{K+2}.
 \tag{20.3}
\]

For a matching model take $k-1$ full $k$-ary trees of equal depth $N\ge2e$ and **one dummy**. All top vertices are terminals, one of each extra color. Complete the child arrows to permutations as in §13.4 and the color arrows to permutations onto the dummy from each designated singleton, matching complements. Use the product with a cyclic clock of length $>N$ and a spare bit. Put the genuine computation selecting $e$ at every leaf, using the same program and waiting colors at a given level, **not** the same child indices or terminal colors. Assign the registers identically on the dummy fiber. All rules pass; the active leaves are exactly fraction $1-1/k$ and the higher active levels have fractions $(1-1/k)k^{-j}$ up to the top. The means tend to (20.3). If $A_e$ is finite this is an equality for every sufficiently large depth. Conversely in a **finite** error-free action every leaf path must stop, since otherwise the clock would have no finite period there. If $A_e$ is infinite, choosing $e$ loses some positive tail, and every other choice has strictly smaller total even with its full tail. Positive leaf mass then forces strictness.

This proves finite attainment of the permutation supremum exactly on finite enumerations. The local scores have fixed ordered levels with increments affine in $x$ as in §17.3. Apply the weighted identity (14.1) justified in §18.1 **without the outer selector buffer**. The resulting $R_n/n$ equals $P_0-\alpha v_n$ for the exact $n$-point optimum. Hence a finite block attains $R_J$ precisely on those finite enumerations. The price entries are affine in $x$, since the normalizer of §16.4 does not change. The approximation algorithm for this family also works given a promised table alone: search for a matching generating index by exact comparison. This proves part 1.

### 20.4 A single template coding the complement of each enumeration

For part 2 return to the ordinary, **nonstopping**, $k=32$ geometry of §§13 and 17. Set $x=k^{-e}$, $e\ge1$. Combine the selector and two payments in §17 with the optional activation rule of §13. Use §2.1 and §13.1 for **all** pairs $(t,i)$ in computable order: test $Q_{t,i}$ comes from the machine waiting for integer $i$ in enumeration $A_t$. The three common letters suffice. The bit $D$ used for selection may be reused for activation after the negative payment. It is invariant under each signed common letter as before, but outside actual test intervals is free in time.

After a selection at $t$ and the two payments, generate and evaluate the tests $Q_{t,0},Q_{t,1},\ldots$ in sequence. Use times $a_{t,i}$ for BEGIN, $j_{t,i}$ for REWARD, so that $2t<a_{t,0}<j_{t,0}<a_{t,1}<\cdots$. Check every update as in §13.2, including carrying $D$ unchanged from BEGIN through the step preceding REWARD. At REWARD the new payment, for conjunction result $P$, is
\[
                        -1+D(2P-1).
\]
It is always nonpositive. Require padding
\[
 j_{t,i}-a_{t,i}\ge i+1+\ell_{t,i},\qquad
 j_{t,i+1}\ge(i+2)j_{t,i},
\]
where $\ell_{t,i}$ counts common letters in all literal walks. These times are computable from $t,i$, as the generator never branches on the evaluated tests. The first bound follows by inserting idle steps. For the second one may use extra timers in the counter program. Count the first interval from time zero, subsequent intervals between consecutive rewards. Increment a fresh timer once at every step of the interval. During the next interval transfer the preceding count back and forth by unit steps between two registers at least $2(i+2)$ times before issuing reward $i+1$, then clear it. There are only two alternating timer banks, each cleared before reuse. Inductively the preceding interval has length at least half of $j_{t,i}$, so this suffices. Loop indices and any extra idle steps use the same counter model. This avoids an assumption that the simulated program can read its own absolute time for free.

We claim the mean-score supremum, normalizing by $f_x=(K+2+G-K[B])/(K+3)$ for a sufficiently large fixed integer $K$, is exactly
\[
 v(x)=\frac{K+2+(1-1/k)(x^2-T_e)}{K+3},\qquad
 T_e=\sum_{i\notin A_e} k^{-j_{e,i}} .                         \tag{20.4}
\]
Here $G$ is the payment at the current step (including waiting and selection). Since $|G|\le2$ and its maximum is at most one, $f_x$ is in $[0,1]$.

Indeed the leaf comparison (17.1) holds with coefficient $C_0=4E_0+2/(1-1/k)$ at this reward bound. On an arbitrary action the reference path is defined using the first positive waiting choice from $D(p^s z)$, then the activation bits $D(p^{a_{t,i}}z)$ and the tests $Q_{t,i}$ on the original permutations at the leaf $z$. These reproduce the actual payments at retained endpoints by the update checks. In the reference computation on a leaf not choosing $e$, the total is $\le x^2-(1-1/k)^2 x^2$, even with no further penalties. Since $T_e\le x^2/(k-1)$, this is strictly below $x^2-T_e$. On the set $W$ of leaves choosing $e$, ignore all later terms except those for $i\notin A_e$. Each such term before discount is $-1$ plus a potential benefit supported on
$W_i=W\cap\{z:D(p^{a_{e,i}}z)=1\}$.
For each signed common letter, points of $W_i$ leaving $W_i$ have mass at most $2k^{a_{e,i}}\beta$: membership is determined by leaf membership and the waiting and activation bits up through that depth, so the commutations, invariances and indegree bound of §13.4 apply. Completing arrows on $W_i$, the mean of $2Q_{e,i}-1$ there for the completed permutations is nonpositive. The undiscounted integral of the potential benefit on the original permutations is at most $4\ell_{e,i}k^{a_{e,i}}\beta$, also valid for empty $W_i$. Summed after discount this costs at most $4\beta$ by padding. Thus
\[
 E_\mu G\le\mu(L)(x^2-T_e)+(C_0+4)\beta
          \le(1-1/k)(x^2-T_e)+(C_0+5)\beta .
\]
Taking $K=\lceil C_0+8\rceil$ gives the claimed upper bound. Conversely choose $e$ on every branch of the truncated trees of §13.4. Use a common perfect action for the completed YES tests, activating exactly those intervals. All other completed tests pay $-1$ everywhere. The tops have vanishing mass, and the discounted sums converge absolutely. This proves (20.4). The list of raw payment levels $-2,-1,0,2x$ is fixed in order; with the rule penalty and endpoints adjoined, all threshold increments are nonnegative and affine in $x$. The weighted version of (14.1) therefore gives **one fixed-dimensional family** with
\[
                         R_J=P_0-\alpha v(x)
\]
and affine rational prices. The program, the indexed family of schedules and the local predicate list are fixed. The particular schedule executed depends on the selected time $t$, while the external index $e$ enters only through the coefficient $x$.

### 20.5 Reading the answer

The computable sequence of distinct positions $j_{e,i}$ is known even when membership in $A_e$ is not. The number $T_e$ computes the complement bits, by subtracting the earlier terms, multiplying by $k^{j_{e,i}}$ and separating a remainder at most $1/(k-1)$ from one at least 1. Conversely an oracle for the bits computes the sum by the geometric tail. Consequently the fixed-shape family just constructed realizes **all c.e. degrees** by varying only one rational parameter.

If the complement is finite, $T_e$ is rational. If it is infinite, $T_e$ is transcendental. To verify the latter take truncations ending at included positions $u=j_{e,i}$, so the truncation is $a/k^u$ and the error is positive and at most $k^{-(i+2)u}/(1-1/k)$. If an integer polynomial of degree $h$ vanished at $T_e$, at all but finitely many distinct truncations its absolute value would be at least $k^{-hu}$ by clearing denominators (take a nonzero polynomial). Yet its derivative is bounded on $[0,1]$, contradicting the error bound. Rational affine transformations of nonzero slope preserve these distinctions by substitution and preserve computability by inversion.

Apply the cofinite-or-noncomputable construction of §20.2. It gives simultaneously all three $\Sigma^0_3$ lower bounds. For both parts of the theorem the shape is fixed within the reduction; take common dimensions if desired as in §18.5. The zero pattern is constant because the only changing raw costs are strictly positive passive prices. The exact binary transfer of §19 applies to every information block at the given $D$, proving the remaining statements. $\square$

These lower bounds also distinguish two meanings of “a decidable subclass.” A structural restriction such as one price and two actions is recognizable from the input. In contrast, the class of tables **whose individual rate admits some approximation program** has no computable membership test. Existence of an individual program on every member is not itself provision of a single algorithm on that class.

### 20.6 The first optimal block can be unfindable, even under a promise

For finite $A_e$ set $m_e=\max(\{2e\}\cup J_e)$ in the stopped construction. The least attaining block $b_*$ obeys
\[
                   k^{m_e+1}\le b_*\le2(m_e+1)k^{m_e+1}.
\]
Indeed every leaf in an attaining action must choose $e$ and reach a terminal no earlier than $m_e$. There is a terminal, hence at least $k-1$ of them and at least one dummy, by the indicators. Each active nonleaf has exactly $k$ **distinct** active nonterminal children by the time permutations and the unique child index. Unroll backwards from every terminal to distance $m_e$. No earlier vertex can be a leaf. All these vertices are disjoint, including across distances, because a starting point has a unique first terminal and distance whenever one is reached. This gives at least $1+(k-1)\sum_{i=0}^{m_e}k^i$ vertices. The upper bound uses the explicit forest, a clock of length $m_e+1$ and the spare bit.

Even on the promise of an **empty or singleton enumeration**, no partial computable function is guaranteed to return any upper bound on $b_*$ on all promised inputs. Given a machine let the enumerator emit zero just once if that machine halts. A bound would let us simulate the selected clock through that many steps: any pulse must have happened by then. This would decide halting. This proof uses no S, and every promised rate here is rational. Conversely in the nonstopping construction (20.4) the absence of any clean finite model implies
\[
                   R_n/n-R_J\ge 3\alpha/((K+3)n)
\]
by $\beta\ge1/n$ and the penalty slack. Thus all three third-level hardness assertions persist on a family with this explicit quantitative failure of attainment. This is a **lower** bound on an approximation error, not a convergence modulus.

### 20.7 One affine line for all four recognition problems

The two separate families suffice for Theorem Z. They can even be combined into **one** line of tables. The combined template uses S. Use $k=32$ and the stopped geometry, now with the common letters, activation, accumulator, and all eight signed commutations. Extend $p=h_c$ as a total reference map even at dummies and terminals. Enforce the invariance of $c,L,D$ under the signed common letters everywhere, assigning default child indices where needed. Track parity of the waiting time in the state. At $t=2d-1$ take the pulse branch on enumeration $d$, and at $t=2d$ the test branch on $d$, computing $d$ after payback. Keep the respective schedules measured from time zero, with padding as before. Allow stopping initially, when waiting without selection, and after selection **only in the odd branch** at or after its negative payment.

At $x=k^{-e}$ let $M_e$ be $x^2$ plus the pulse series if $e$ is odd, minus the NO series if $e$ is even. For every wrong choice $y=k^{-t}$,
\[
          2xy-y^2+y^2/(k-1)<x^2-x^2/(k-1)\le M_e .
\]
Indeed $\min(x,y)\le\max(x,y)/k$ and $(k-1)^3>k^2+1$. This compares even the largest wrong-index bonus to the worst target penalty.

For each leaf $z$ take the whole reference path on the extended map, using the waiting and BEGIN bits, even past any terminal. Bound its sum from above by $H(z)=M_e$ except on leaves choosing the even target $e$, where we set
\[
 H(z)=M_e+\sum_{i\notin A_{e/2}}k^{-j_{e,i}}D(p^{a_{e,i}}z)(2Q_{e/2,i}(z)-1).
\]
This drops only nonpositive YES terms. In the exceptional case $H(z)\ge x^2-2x^2/(k-1)>0$. Thus even a terminal reached while still waiting scores at most $H(z)$, whatever the extended continuation. A retained terminal after selection has no pending negative payment and lies on the odd branch, so the same bound holds. The extra charge at a first discarded endpoint $j$ is at most $2k^{-j}/(1-1/k)$. Therefore the residual, discarded payments and overshoots as in §20.3 together cost at most
\[
 \left[2/(1-1/k)+(2+2/(1-1/k))r/(1-9/k)\right]\beta ,
\]
where $r$ counts register images including identity. The extended parent has indegree at most $k$ and carries the requisite commutations and invariances everywhere off $B$. The activation estimate of §20.4 costs at most $4\beta$, and the leaf mass replacement at most $2\beta$. Take a fixed integer $K$ strictly exceeding the sum of the error coefficients, and normalize as in (20.4), now with possible raw levels $-2,-1,0,2x,1$.

For odd targets use the stopped witnesses with common letters identity. For even targets take ordinary nonstopping approximants, $T=Z=\varnothing$, all vertices active. The second indicators are automatic, and top errors vanish. They realize the stated limits, with no clean finite model attaining an even target since a leaf in such a model must stop and cannot take the even branch. For a finite clean model with odd target the attainment argument of §20.3 applies unchanged. Thus the same weighted list and fixed risk family gives all four lower bounds on its odd and even subsequences. This last combination is not needed for the game-independent part of the theorem.

### 20.8 A single scaled question switches to a decidable table

Here is a general structural boundary in **the given loss coordinates**, not just an index-set classification. Even the full one-letter upper polytope, all positional label counts and all causal *rates* as functions of budget, plus the entire zero pattern, can be identical on the two sides.

Start from any normalized table $T$ of §1 with $q=|Q|$. Compute its clipped one-letter upper polytope $\mathcal L_1\subseteq[0,1]^X$. Use its vertices as the action columns of **one additional question** $G$, padding all questions to a common action count by repetitions. In $T_s$ multiply just the entries of $G$ by $s\in[0,1]$. This is an affine path of tables, rational for rational $s$. A zero at each letter is attained at some vertex, so no row subtraction changes the new question. Redundant vertices dominated by others may be discarded.

For all priors the penalty of the unscaled question is precisely $\widehat g$, by (1.2) in its one-letter weighted form. Explicitly the minimum of $p\cdot l$ on $\mathcal L_1$ is the least expected worst loss on that prior: by minimax the adversary chooses a kernel from the letter to the question, exactly the envelope split. Every vertex is implementable, and every one-letter strategy has a clipped worst vector in the polytope. Since $\sum_i h_i$ is a concave majorant of $g$ and each $h_i\le g$,
\[
          g_s=\max(g,s\widehat g),\qquad
          g\le\widehat g\le qg,\qquad
          \widehat{g_s}=\widehat g. \tag{20.5}
\]
All the following conclusions are simultaneous.

1. The clipped one-letter polytope is identical for every $s$, by (1.3) and linear majorization of the envelope. For every word length and every budget the L families and label counts are identical by (1.2); the C and L rates are unchanged. The entire ordered zero pattern of $T_s$ is fixed for $s>0$.
2. For $0\le s\le1/q$, $g_s=g$; all J upper regions, feasible families, label counts, information games and rates are those of the **arbitrary** original table, by (1.2)–(1.3). For $s=1$ the penalty is concave. Even the finite J label counts then equal the L counts. The resulting rate is exactly decidable by §8.
3. Fix $0<D<1$ rational. Write $R(s)=R_J(T_s,D)$ and $C=R_C(T,D)$. This nondecreasing function bounded by $C$ is continuous by the exact-letter padding bound of §18.6 (the same proof works for real $s$). Thus there is a critical $a\in[0,1]$ with
\[
                R(s)<C\ \Longleftrightarrow\ s<a,\qquad
                R(s)=C\ \Longleftrightarrow\ s\ge a .
\]
It is zero if the original table is additive at this budget, and **at least $1/q$** otherwise. This is a closed-endpoint statement, not necessarily strict monotonicity below $a$.

In particular the cut, approximation, individual-rate and recognition results for general tables are not removed by supplying an additive comparison table coinciding in all but **one question**, even with the identical one-letter data of item 1. Use $s=1/q$ and supply $T_1$. The change consists of one common factor on the entire question, not a claim about changing one cell. This transfer is for rational entries, not a binary-loss preservation assertion. For fixed original dimensions one may keep the new dimensions fixed: the extended LP before projection has a bounded number of variables and inequalities, hence a uniform computable vertex bound by enumerating candidate active bases. Projection cannot have more vertices. Pad by repetitions to that bound. On a family with fixed zero pattern even the new zero pattern can be held fixed across the family: for each feasible one-letter zero set $F$ (including the empty set) reserve a full complement of slots for vertices with exactly this zero set. Fill unused slots with the vector zero on $F$ and one elsewhere, which is in $\mathcal L_1$ and so preserves its linear minima. Feasibility of a zero set depends only on the old zeros. These dimension bounds need not be efficient.

The function $T\mapsto a$ is uniformly lower semicomputable. Dovetail the c.e. tests of $R(s)<C$ at rational $s$, using §8.4 and starting with lower estimate zero. A halting oracle therefore suffices for arbitrary approximations. Conversely take the fixed dimensions of §18.7 with $N_0=1$. On this family $q$ is constant and $a$ is zero on nonhalting and at least $1/q$ on halting. Even one prescribed absolute error $e<1/(2q)$ for this scalar on that family solves halting. Thus the critical parameter function has oracle strength $0'$ **without S**. There is no contradiction with §18.6: that statement is about estimating the numerical rate itself at fixed accuracy, not locating the onset of exact equality. The same pair can have **all** initial $R_b/b$ equal at the fixed budget through any prescribed $N_0$, by using the corresponding family in §18.7; monotonicity sandwiches every intermediate $s$ at these lengths.

**Concrete path.** Take the two-question table of §11.5. In original raw units put $H=10^{16}$ and raw budget $d=991/100$; after dividing by $H$, the normalized budget stored in `certificates/two_questions.json` and `certificates/guard_path.json` is $D=991/(100H)=991/1000000000000000000$ (not $991/100$). In raw units the clipped one-letter polytope has five needed non-box inequalities
\[
 H l_0+9 l_1\ge9H,\quad H l_0+9l_2\ge9H,\quad
 2l_0+3l_1\ge36,\quad l_1+2l_2\ge30,\quad
 9l_1+(H-12)l_2\ge9H,
\]
intersected with $[0,H]^3$, yielding 13 box-clipped vertices and precisely the following six undominated columns for the extra question:
\[
 \begin{array}{lll}
 (0,H,H),&
 (9(1-10/H),10,10),&
 (9(1-9/H),12,9),\\
 (9(H-12)/(H-6),\,6H/(H-6),\, (12H-90)/(H-6)),&
 (9,H,0),&
 (18,0,15).
 \end{array}
\]
Here the displayed list uses the same divisor $H$ as that table. For a direct finite way to verify the list, cut the posterior triangle at the action ties of both questions. On each cell every fixed-question Bayes loss is affine, so testing all its vertices in (1.3) suffices for both questions. Intersect those halfspaces with the box; solve all independent triples of boundary equations, test all remaining inequalities and discard dominated vertices. The exact enumeration and complete path endpoints are in `check_guard.py` and `certificates/guard_path.json`.

Three thresholds on this path must not be conflated:

1. **Penalty threshold $s=1/2$:** On the unnormalized prior $(H,9,2H-12)$, each original question pays $g=9H$ while splitting into $(H,0,9)$ on $U$ and $(0,9,2H-21)$ on $W$ gives $\widehat g=18H$; hence $g_s=\max(g,s\widehat g)$ changes the penalty immediately above $s=1/2$.
2. **Feasibility threshold $s_L$ of vector $L$:** The symmetric pair upper vector $L$ of §11.5 remains feasible **exactly through**
\[
 s_L=\frac{67H-252}{105H-810}>\frac{67}{105}.
\]
At $s=s_L$, put $t=31/30-s_L$; use $(12,4,13)$ on $G$ with $U$ column zero on $(G,U)$, $(9,6,12)$ on each guard on $(G,G)$, and mix $W$ columns zero and one to cost $(18t,12-12t,9+6t)$ against guard row caps $y=(1+12t,13-18t,9-6t)$ on $(G,W)$ (where $y/s_L$ lies in the upper polytope, and any dominated vertex in a decomposition can be replaced by a smaller undominated one; these bounds hold for all smaller $s$). Conversely, on $(G,W)$ with unnormalized masses $(5H,2H+18,4H-54)$ at $(0,1),(1,0),(2,2)$, the weighted allowance from $L$ is $163H-738$, whereas $W$ costs at least $96H-486$ and unscaled $G$ costs at least $105H-810$ (splitting the guard marginal into $(5H,45,0)$ on $U$ and $(0,2H-27,4H-54)$ on $W$), forcing $s\le s_L$. Since both the product strategies and $L$ required by §11.5 remain available at $s_L$, the strict separation gap persists at $s_L$.
3. **Additivity threshold $a > s_L$:** By continuity of $R(s)$, the additivity threshold satisfies $a>s_L$, with $R(s)=C$ for $s\ge a$. Failure of this single vector $L$ above $s_L$ does **not** prove additivity—additivity holds only for $s\ge a$.
