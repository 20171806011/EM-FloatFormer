## 7. Which problem is complete for which class?

We use ordinary effective encodings of finite rational tables and rationals, with correctness required on valid instances. “Complete” means many-one complete for languages. A promise problem does not specify outcomes off its promise. $\Sigma^0_1$ means an existential natural-number quantifier over a recursive predicate (c.e.); $\Pi^0_1$ is its dual. $\Pi^0_2$ uses $\forall\exists$ and $\Sigma^0_2$ uses $\exists\forall$. The halting set is c.e.-complete: to realize any existential predicate just search for its witness. Its undecidability follows by running a supposed halting decider on a program that loops exactly when predicted to halt on its own code.

### 7.1 Exact input and fixed comparison

**Theorem A (classification).** For the whole-query model, on variable-size rational tables, the following classifications hold at **every fixed rational $0<D<1$**, in particular $D=1/4$. They hold both for comparison to an input rational and for comparison to **each fixed positive rational** $r_0$.

| Language | Classification | Lower bound |
|---|---|---|
| $R_J<r$ | $\Sigma^0_1$-complete | halting gap, oriented downward |
| $R_J\ge r$ | $\Pi^0_1$-complete | complement |
| $R_J\le r$ | $\Pi^0_2$-complete | $v=1$ in H, exact contact |
| $R_J=r$ | $\Pi^0_2$-complete | same reduction; no cases below the target |
| $R_J>r$ or, separately, $R_J\ne r$ | each $\Sigma^0_2$-complete | complements |

**Proof.** Put $a_n=(\log K_n)/n$. For $r=p/b$ with $b>0$, $a_n<r$ is an integer comparison $K_n^b<2^{np}$ (clear any negative power). Hence $R_J<r$ iff such an $n$ exists. Also $R_J\le r$ iff $\forall j\ge1\ \exists n:\ a_n<r+2^{-j}$. Conjoin the first comparison's complement for equality. This proves all upper bounds. First fix $D=1/4$ (the general normalization is §7.5). Theorems H and F at $r_t=r_0$ give the $\Pi^0_2$ lower bounds. For the strict language, take S with gap $\lambda$; in F choose
\[
 \Delta=\min(r_0/2,\ (\lambda/L_F)^2/2),\qquad r_t=r_0-\Delta .
\]
The constants of F use $r_0$, not the subsequently chosen $r_t$. Halting gives $R_J=r_t$; nonhalting gives $R_J\ge r_0+\Delta$. Thus the strict language is c.e.-hard, and complementation gives the rest. The variable-threshold versions contain these sections. $\square$

For $r<0$ all comparisons are trivial by nonnegativity; at $r=0$ see §8 for the finite LP. Similarly a threshold above $\log|X|$ on one instance is trivial. The fixed-$r_0$ statements let the alphabet grow; they are not assertions about one fixed table. The words “for each fixed rational” refer to that number being held fixed **across a family**.

### 7.2 Numerical approximation and gaps

Given a table, form its $b$-fold parallel alphabet, query and action, with the mean of its $b$ losses. The row minimum is zero. Flattening a sequence of $n$ new positions into $bn$ old ones is an exact bijection for J strategies up to irrelevant action correlations: the entire query is available, and the allowed expected sum is unchanged. Thus $K^{[b]}_n(D)=K_{bn}(D)$ and $R^{[b]}=bR$. This is not the false assertion that an optimal length-$b$ code tensorizes.

**Theorem B (fixed precision).** For every prescribed constant $e>0$ there is no total algorithm computing a rational answer within $e$ bits of $R_J$ on all such tables. Even a comparison promised $R_J<r-e$ or $R_J>r+e$ is undecidable when the rational threshold is part of the input. Indeed use Theorem P (or F at one), take $b$ with $b(\lambda/L_*)^2>2e$ (use $L_F$ with F) and center the threshold at $b(r+(\lambda/L_*)^2/2)$. Replace a nonrational constant $e$ by any larger fixed integer for the reduction. The low side is semidecidable and the high side co-semidecidable **on the promise** for rational margins, via $R_J<r$. A comparison algorithm correct only on promised inputs would still decide halting. This argument does not establish a constant gap when **both** threshold and tolerance are fixed. For example a promise with $r-e\le0$ has no low side. §18.8 separately treats fixed thresholds with shrinking margins.

More precisely the two-sided gap problem just described is complete for promise pairs $(Y,N)$ admitting a c.e. separator $S'$ ($Y\subseteq S'$, $N\cap S'=\varnothing$, with inclusion not necessarily strict). Membership was just shown. For hardness take the machine semideciding $S'$ and apply the reduction; it lands on the correct promised side on each of $Y,N$. Equivalently the gap oracle has degree $0'$ in the sense that any total extension returning the correct bit on the promise solves halting, and one such extension can be computed in $0'$. The same reasoning applies to the supplied-margin version of §18.8.

The real-valued map is uniformly upper semicomputable: compute running minima of $a_n$ with certified upper rounding. To approximate it in the presence of a halting oracle, bisect $[0,\lceil\log |X|\rceil]$ using $R_J<r$, never needing to decide equality. Conversely even fixed-error approximations solve halting by the gap. Thus the oracle strength for approximating the **function** is exactly $0'$, not $0''$; an equality oracle for the full family is strictly stronger. A uniform enumeration of converging lower bounds would meet the upper bounds, a contradiction. The stronger exact classification also implies, for instance, that no uniform algorithm can decide equality even given a standard halting oracle. For the strict separation of oracle levels, consider halting on one's own index by machines with oracle $0'$. This problem belongs to $\Sigma^0_2$: guess a finite halting transcript and finite witnesses for all positive oracle answers, then require universally that no negative answer has a halting witness at any time. Conversely a predicate $\exists j\forall k\,P(j,k)$ is solved by halting relative to $0'$: search for a $j$ for which the oracle denies that the search for a counterexample halts. No $0'$-machine decides its own relative halting problem, by the same opposite-behavior diagonalization as above. Thus completeness for the second level cannot be reduced to deciding with $0'$. None of this alone exhibits a single numerically noncomputable table value; that separate question is settled in §16.

There cannot be a computable selection of a blocklength with $a_b\le R_J+e$ for every table, even with a preassigned constant positive $e$. Evaluating this block to one more bit of slack would violate Theorem B. The same holds for the regularized $R_b/b$ of §8. A common tail bound is stronger than a first-good-block guarantee. Conversely with an approximation algorithm search for the strict comparison $a_b<R_J+e/2$ by dovetailing approximations; concatenate and use $a_n\le a_b+b\log|X|/n$ for the remainder. The same tail works for $R_n/n$. A lucky early block need not be the start of that tail.

### 7.3 Binary loss at the cost of an unbounded action alphabet

We first audit the approximate argument. A **different** lift using (19.1)–(19.3) below preserves equality as well.

Here is a proof in the style of U §19 with the error exposed. Clear the original denominator $K$, writing loss $k_{xqa}/K$. Add an input tag $s\in[T]$. Questions specify $q$ and **any** function $f:X\times[T]\to\mathbb Z/K$; actions specify an original action $a$ and a shift $j\in\mathbb Z/K$. Charge
\[
 [(f(x,s)+j)\bmod K < k_{xqa}].
\]
The row minimum stays zero. Ignoring tags and using uniform $j$ simulates the old table. Conversely, for each tagged posterior $p$, at each $x$ lay the conditional tag probabilities consecutively around the unit interval; assign $f(x,s)$ by the grid cell containing the left endpoint, modulo $K$ (zero-mass tags arbitrary). For any initial segment of grid cells the discrepancy in mass is between zero and the largest conditional atom. By subtraction the absolute discrepancy for any cyclic interval is at most this largest atom. Choose an old worst question. Hence
$g'(p)\ge g(p_X)-\sum_x\max_s p(x,s)$.

An optimal tagged code has at most $m^n$ labels, $m=|X|$, by sending the untagged word exactly. Select, for each untagged word, its most frequent label across tag words. At least $T^n/m^n$ choices remain. For an arbitrary posterior on words choosing the same label, draw tags uniformly from their retained sets. Given the entire word, the sum of the tag entropy deficits is at most $n\log m$. The bound $H(p)\le1+(1-\max p)\log T$ gives an average best-guess probability at most $\delta=(1+\log m)/\log T$. Conditioning only on the current untagged letter cannot improve guessing. By the one-label test the original words therefore share a label at budget $D+\delta$. Time sharing with exact transmission for a relative extra length $\delta/D$ (round upward) gives, for $D>0$,
\[
 R(D)-(\delta/D)\log m\le R'(D)\le R(D).
\]
One may choose $T$ by integer logarithm bounds to preserve either gap above. This gives strict c.e.-completeness and fixed-absolute-error impossibility also with binary losses, with growing action counts. The operation need not preserve equality. Transitivity of the earlier tables is preserved by relabeling the functions. A constant loss-one refusal may be added without effect. The positive result for **two** nontrivial binary actions in §9 is therefore a real restriction.

### 7.4 A finite chart for running the compiler on small instances

The general compiler's role list is finite but even its smallest instances have impractical dense sizes. A useful exact specialization of the **same source decision problem** makes full materialization possible on a syntactically recognizable chart. It does not infer undecidability within that chart.

If each tested word involves at most one generator, let $e$ be its signed exponent. For generator $i$ try all cycle lengths from one to one more than the maximum absolute exponent queried on that generator. At a vertex, the tested power fixes exactly when its length divides $e$ (zero is always divisible). Larger lengths behave like the last representative. Conversely any tuple of lengths is realized everywhere by shifts on the Cartesian product of the cycles. Thus $v=1$ iff at least one of these fix vectors is accepted, and otherwise $v=0$.

The compiler emits columns for **all** such length tuples, all accepting bit patterns, and all six cyclic shifts, without branching on existence of a winning tuple. Write $d$ for the Hamming mismatch fraction between the tuple's computed bits and the pattern (zero for empty lists). The single question on six inputs uses raw loss offsets
\[
 (0,\ 2+2d,\ 4,\ 4,\ 4,\ 4),
\]
rotated by the shift, then divided by four. Include all six rotations with $d=1$ as fallback. This table also has budget $1/4$ and threshold $1$. Its one-column exponential average at raw slope one is at most
\[
 (1+2^{-2-2d}+4/16)/6\le 1/4-d/32
\]
by the chord on $[0,1]$. Randomized columns satisfy the same worst bound by convexity. With one question, uniform independent inputs and multiplication across positions give $R_J\ge1$ by exponential Markov and counting. If there is no match, $d\ge1/\max(1,|\mathcal W|)$ in every column, so the lower bound improves by at least $1/(8\max(1,|\mathcal W|))$, since $-\log(1-z)\ge z$. A match gives six shifts of a column whose tilted law $(16,4,1,1,1,1)/24$ has raw mean one and entropy $\log(3/2)+1$. The type and translation argument gives $R_J\le\log 6-\log(3/2)-1=1$.

For $s,s^2$ the patterns $(0,1)$ and $(1,0)$ thus yield actual $6\times1\times24$ matrices on opposite sides. The distinction is checked by integer and rational arithmetic, not by simulating a bounded number of machine steps. 
**A noncommuting dense chart.** Suppose there are two generators $a,b$, the words $a^2,b^3,abab$ are explicitly tested, and the predicate requires all three to fix the root. Other bits can be arbitrary mixed words. Enumerate *all* labeled transitive actions on one through six vertices in which those three relations hold everywhere. They form a nonempty list, including the trivial action. For each such action take $d$ equal to its fraction of rejecting vertices and emit the six columns just used with this $d$, with no other fallback. This list does not depend on which actions pass.

To see why this suffices even for a supremum, suppose all vertices reached from $z$ by positive words of length at most three pass. The set $\{b^j a^i z:0\le j<3,\ 0\le i<2\}$ is closed. Closure under $b$ uses the cube relation at $a^i z$. For $a$, at a passing $y$ we have $ab y=b^{-1}a^{-1} y=b^{-1}a y$ using $abab$ and $a^2$ there. Apply this at $a^i z$ and, for the second power, at $b a^i z$. Thus the set is invariant under the permutations and their inverses and is a perfect orbit of size at most six. If a finite model has defect less than $1/15$, such a $z$ exists by the union bound over $1+2+4+8$ words. Therefore $v=1$ if and only if some listed orbit passes perfectly. Otherwise every column has $d\ge1/6$, giving a rate gap at least $1/48$ by the same moment argument.

In the concrete YES test also require $aba^{-1}b^{-1}$ to move the root; NO additionally requires $a$ to fix it. A transposition and a three-cycle give a perfect YES action and pass NO on **one third** of the vertices. But no NO action can be perfect: $a$ would be identity and the commutator would fix every vertex. This distinguishes local acceptance from simultaneous global acceptance. The checker independently compares the enumeration with relabelings of the four coset actions: the group has at most six elements by the normal forms above, and the displayed three-point action generates six distinct permutations. Its subgroups have orders $1,2,3,6$ by partition into cosets, the order-two subgroups are conjugate transpositions, and the order-three one is the alternating subgroup. Every transitive action is identified with the cosets of a point stabilizer by the orbit map. The enumeration finds $1+1+6+120=128$ labeled actions, producing two literal $6\times1\times768$ tables. Neither dense chart claims undecidability in its decidable guard.

**From actual finite games to dense tables.** The implementation also accepts explicit finite games at the input of §2.1. Form one clause for each rule 1 equality, cancelling adjacent inverse letters, one negative literal for $J$, and one disjunction of positive fix literals for each prohibited assignment in rule 2. Loop answers use the same variables twice. A positive empty-word literal makes its clause redundant. This compact Boolean description can always be expanded to a truth table and passed to the previous compiler.

Here is a third dense chart, using a purely syntactic guard: every pair of letters, including repeats, occurs together in at least one $D_e$. This need **not** mean one edge contains all the letters. Write $m$ for the letter count including $J$. If $v=1$, a finite action has a root passing everywhere in its positive walk ball of radius $m+1$: use the union bound over all those walks with a small enough defect. At every site of this ball every letter squares to identity and every pair commutes there by rule 1 on its covering edge. Consider the images of the root by all $2^m$ ordered subset products. They are closed under each letter: move the new letter through the product to its designated location and cancel any double occurrence. The suffix to its right always has length at most $m$, so each individual equality is valid at the required site. Hence on this whole orbit the action factors through an elementary abelian group, and $J$ is free. Its antisymmetric subspace is nonzero. A simultaneous sign pattern there, obtained by the character argument of §2.1, satisfies **every** edge by rule 2. So a consistent deterministic answer assignment exists. Conversely such an assignment is realized by $J$ interchanging two points and each answer bit acting by the appropriate identity or flip.

Enumerate all answer assignments, using $d$ equal to the fraction of violated edges **by count**. Emit six rotated columns per assignment as above. Thus $v=1$ gives rate one, whereas $v<1$ gives rate at least $1+1/(8|E|)$, regardless of edge weights. There is no branch on solvability. For input not satisfying the guard, use the Boolean test compiler. This proves a total reduction on explicit games at the perfect-versus-small-value promise of §2.1.

A small genuine promise pair has three binary-answer questions arranged in a directed triangle, uniform on its three edges. The YES instance requests answer pair $11$ on every edge. The NO instance requests $10$ on each; every individual edge is satisfiable. For the NO game let $P_i$ be the answer-one projections of any synchronous strategy and $T=\sum_iP_i$. With normalized trace, cyclicity gives
\[
 \sum_i\operatorname{tr}(P_i(1-P_{i+1}))
 =\operatorname{tr}\big(\tfrac32 T-\tfrac12 T^2\big)
 =\tfrac98-\tfrac12\operatorname{tr}\big((T-\tfrac32 I)^2\big)\le\tfrac98 .
\]
Thus the NO value is at most $3/8$ even without cross-question commutativity. The all-one assignment is a perfect signed strategy for YES. The alphabet has six inputs, one question and $8\cdot6=48$ actions **on both sides**. For NO each assignment violates at least two edges, so even $1/12$ is a valid rate gap. These dense examples are inside a decidable subclass of the source promise, not claimed to be outputs of an executed machine compression.

**General output.** For all remaining mixed words, or on explicit request for the general chart, the implementation uses §6. Its buffer need not be reduced: with $Z_{\rm num}=\prod_\ell(2^{a_\ell}+q-1)$ the integer counts are
\[
 N=Z_{\rm num}(2^{2h}-1),\qquad Np_0=2^{1+S_a+h}-Z_{\rm num}.
\]
These counts are positive and the latter is smaller than the former. A valid $D_1$ is $(4+l)k+16(B+1)+S_a+2h+2$. The formal enumerator uses every main letter, buffer index, ordered question and action. Its normalized entries depend on the buffer indices only through membership of their difference in the zero set. The mixed-word certificates evaluate exact strata, **not** all entries of this matrix. The specializations and the general construction all map $v=1$ to equality at one and $v<1$ to a larger rate.

### 7.5 A sharp budget boundary: every interior rational budget

The denominator $4(P_0-r_t)$ was a convenience. Scaling the whole table by $4D$ works immediately for smaller positive budgets but may put some entries above one for larger budgets. Here is the extension without that defect.

Fix rational $0<D<1$ and $r_0>0$. In §6 choose integers
\[
 s_0\ge2^{14}qB+\lceil4r_0\rceil,\quad h\ge s_0,\quad
 (1-D)h\ge 2qB+s_0+r_0+5,\quad 2(h+s_0)<2^{s_0}.
\]
Increase $s_0$ from its lower bound, taking the least $h$ satisfying the two lower bounds on $h$ until the last test passes. This terminates since $h$ grows at most linearly in $s_0$ for the fixed data. Use the same $Z_b=2^{1-h}/Z_s$ and $P_0=B+lk+h-1$, but positive buffer price $H=h+s_0$,
\[
 p_0=(Z_b-2^{-H})/(1-2^{-H}),\qquad
 d_b=H(1-p_0)2^{-H}/Z_b<1 .
\]
These are rational, $0<p_0<Z_b$, and the same cyclic realization works. For $r_t\in[r_0/2,r_0]$ divide all prices by $(P_0-r_t)/D$. Indeed $D(2qB+H)\le P_0-r_0$ and $DP_0\le P_0-r_0$. Thus every entry is in $[0,1]$ and the raw budget remains $P_0-r_t$. The signal and buffer entropy formulas are unchanged with the new $d_b$, so the same time sharing is feasible.

Use $\theta=[b_p\le h]$ and $H_0=s_0/8$. In §6.2 the entropy estimate now has $1-b_p/H$. In the active case $C_b-l_p\ge(s_0/H)(h-1)-1\ge s_0/2-2$; in the passive case $b_p-l_p\ge h(1-h/H)-1\ge s_0/2-1$ and still $b_p>C_b$. These inequalities suffice verbatim for the two branch estimates since $s_0\ge2^{14}qB$. The rest of §6 uses only those estimates and the size of $H_0$; choose $D_1=(4+l)k+16(B+1)+S_a+H+2$ by the unreduced counts $N=Z_{\rm num}(2^H-1)$, $Np_0=2^{1+S_a+s_0}-Z_{\rm num}$. This yields the same computable gap coefficient rule independently of $r_t$. Equations (6.1)–(6.3), extraction, strict finite-length inequality and the lower bounds for Theorems A and B follow. The binary conversion uses only positivity of $D$, not its value.

The same change works in §10 with $r_0=1$, keeping $\sigma=\zeta/(4h)$ since $H\le2h$ and normalizing there by $(P_0+1)/D$. The extra four units fit by the displayed slack. The external six-letter component still uses raw costs and raw slope one. Thus (10.1) also holds at each interior budget. At $D=0$ the entire problem reduces to a finite fractional cover (§8.1), while at $D=1$ every normalized table has zero rate. This is an exact budget dichotomy for the **unrestricted variable-size** class.
