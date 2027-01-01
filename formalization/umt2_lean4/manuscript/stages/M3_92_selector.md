## 17. Encoding an index in one rational parameter

An individual noncomputable real need not have a many-one complete strict cut. In fact no upper cut of rationals can be many-one complete for the c.e. sets. To see this enumerate partial computable maps to rationals; for map $i$, if its values on $2i,2i+1$ both appear, enumerate just the argument with smaller value (choose the first in a tie). Dovetailing gives a c.e. set not reducible by any total such map to an upper cut. Reverse the choice for a lower cut. We next obtain the full many-one classification while keeping **all three alphabet sizes fixed**. Only finitely many prices, varying rationally with a single parameter, will be needed. In particular strict undecidability itself admits a proof without the outside game theorem.

### 17.1 Two finite score templates

Fix an effective numbering of programs by positive integers. Let $k=32$ as in §13 and $x_e=k^{-e}$, $e\ge1$. We construct two fixed lists of word-fix bits with rational scores depending on $x=x_e$. Write $v(x)$ for the supremum of the mean and $t(x)$ for a rational target.

**Lemma S₁ (no game premise).** There is such a template with
\[
 v(x_e)>t(x_e)\ \text{if program }e\text{ halts on blank tape},\qquad
 v(x_e)=t(x_e)\ \text{otherwise}.
\]
**Lemma S₂ (using S).** Another template has
\[
 v(x_e)=t(x_e)\ \text{if program }e\text{ halts on every natural-number input},
 \qquad v(x_e)<t(x_e)\ \text{otherwise}.
\]
This second source is $\Pi^0_2$-complete: to compile any $\forall i\exists j\,R(a,i,j)$ with recursive $R$, specialize the program on input $i$ to search for $j$ with $R(a,i,j)$. Its number is effective from $a$. Conversely testing for a halt by a given finite time is recursive.

Use the finite geometry, leaf initialization, registers and clock of §§13.2–13.3, changing the program and the bit $D$. Keep invariance of $D,c,L$ under the common letters. There is **no** rule carrying $D$ in time. The program reads it only while waiting to select a positive index. It never reads $x$ and never branches on a clause evaluation. Use a total interpretation of state colors, defaulting on illegal cases and recording a failed rule. Each state emits at most one reward per step, with magnitude at most one.

At the leaf enter the waiting state for the next step with two counters set to one. At each time $t\ge1$ spent waiting both counters equal $t$. If $D=0$ increment both and wait. At the first $D=1$ select this $t$, emit $2x$ immediately and decrement the second counter. Keep the first counter and continue decrementing the second on successive steps; at time $2t$ its first zero emits $-1$. No selection is allowed thereafter. A path never selecting has no rewards. All tests at particular times mean a fixed state plus color and zero tests, not a word of length specified by the input. The power $x=k^{-e}$ occurs **only as a coefficient** of a reward.

The two programs then differ:

* For S₁ use the stored $t$ to run the universal simulation of program $t$ on blank tape. If it halts, emit one $+1$ at some time $u_t\ge2t+1$, then idle forever. No machine-to-game map occurs in S₁.
* For S₂ use one fixed computable list of tests indexed by **all pairs** $(t,j)$, $t\ge1,j\ge0$, in a computable order. Apply §2.1 with soundness $1/2$ to the machine running program $t$ on input $j$, and substitute the three common letters by §13.1. Denote the Boolean results by $Q_{t,j}$. For the selected $t$ compute and evaluate $Q_{t,0},Q_{t,1},\ldots$ in order by the finite clauses, accumulator and work bits of §13.2. Give a reward of $-1$ for each failed test, zero for success. The time $u_{t,j}$ of each check is deterministic given $t,j$, strictly increasing in $j$ and exceeds $2t$. Pad if necessary to have $u_{t,j}\ge t+1+\ell_{t,j}$, where $\ell_{t,j}$ counts signed letters in all literal evaluations for that test. The program merely generates tests, not solutions to the halting problems.

These are fixed finite programs, including their counter, tape-simulation and work registers. All constraints again have a finite word-fix description by §13.2. For S₁ the common letters may be unused apart from the geometry.

### 17.2 Upper bounds on arbitrary actions

Use $G$ for the emitted reward and the definitions of $B,\mu,\beta,p,L,E_0$ in §13 with the register list for the chosen program. Analyze a leaf $z$ by running an infinite **reference computation** with the successive bits $D(p^i z)$ in its waiting state and evaluating all word tests at the leaf. Write $F(z)$ for the sum of its rewards discounted by $k^{-i}$ at time $i$. On every retained path of §13.3 the reward at the end equals the reference reward there. This follows by the clock induction: the additional waiting decision uses exactly the same bit, and updates still change a counter by at most one. All tails converge absolutely. Thus the proof of (13.2), including all discarded paths, gives
\[
 \int G\,d\mu \le \int_L F(z)\,d\mu(z)+ C_0\beta,\qquad
 C_0=2E_0+1/(1-1/k).
 \tag{17.1}
\]
No distribution on the selected index has been prescribed.

For a selection at $t$ set $y=k^{-t}$. The two scheduled payments contribute exactly
\[
                   2xy-y^2=x^2-(x-y)^2 .
\]
In S₁ the bonus is at most $y^2/k$. If $t\ne e$, then $|x-y|\ge(1-1/k)y$, so even with that bonus $F(z)<x^2$. A path not selecting contributes zero. Thus if $e$ does not halt, $F\le x^2$ everywhere; if it halts, selecting $e$ attains reference reward $x^2+k^{-u_e}>x^2$.

For S₂ every additional reward is nonpositive. If a test $Q_{e,j}$ comes from a nonhalt, let $W\subset L$ be the leaves first selecting $e$. Its indicator uses just leaf membership and the first $e$ waiting bits along $p$. For each signed common letter $g$, the implication $z\in W\Rightarrow gz\in W$ holds except on mass at most $\sum_{i=0}^e k^i\beta\le 2k^e\beta$, exactly as in §13.4. Completing partial permutations within $W$ and following each word prefix bounds the mass of $Q_{e,j}$ failures in $W$ below by
$\mu(W)/2-2\ell_{e,j} k^e\beta$,
also true for empty $W$. On $L\setminus W$ the cost of a missed selection relative to $x^2$ is at least $(1-1/k)^2 x^2$, including no selection. With $u=u_{e,j}$ put
\[
 \delta_e=\min\{(1-1/k)^2x^2,\ k^{-u}/2\}>0 .
\]
By the padding $2\ell_{e,j} k^{e-u}\le2$. Hence
\[
                \int_L F\,d\mu\le \mu(L)(x^2-\delta_e)+2\beta.
\]
This is a finite uniform-in-model loss for **that** failed input, not a promised computable loss for an unspecified non-total program.

### 17.3 Matching constructions and fixed predicates

Take $K=\lceil C_0+10\rceil$ in each template. Since $|\mu(L)-(1-1/k)|\le\beta$, charging $K[B]$ gives an upper bound on the raw mean of $(1-1/k)x^2$ in the S₁ nonhalting case and in both S₂ cases. In the S₂ non-total case subtract at least $(1-1/k)\delta_e$. Use the finite trees, clocks and spare bits of §13.4, selecting $e$ uniformly across every branch at time $e$. Then S₁ realizes the geometric limiting average of precisely the two payments and its bonus if it exists. For S₂ in the total case the finitely many tests checked through any truncation depth have simultaneous perfect actions by §13.1. All those penalties vanish. The top mass tends to zero in every case. No infinite action or time-stationarity assumption is used.

Finally set the local score and target to
\[
 f_x=\frac{G-K[B]+K+1}{K+2},\qquad
 t(x)=\frac{(1-1/k)x^2+K+1}{K+2}.
\]
This proves the two lemmas. At a root the raw reward lies in $\{-1,0,2x,1\}$. For $0<x\le1/k$ the order of all possible normalized scores, including the failed-rule bit, is fixed. Use their sorted levels with endpoints zero and one adjoined. Assign to each threshold predicate “score at least this level” the weight given by the increment from the preceding level, starting from zero. These are **fixed Boolean predicates** on the local cases with nonnegative rational weights summing to one, affine in $x$. Zero increments or an impossible last level cause no problem. Neither the integer $e$ nor a denominator for $x$ is encoded in a growing number of words, actions or modes. $\square$

### 17.4 Executable direct halting interface

For clarity we give a second, **variable-size**, self-contained strict reduction with an especially simple compiler. Source programs have finitely many nonnegative counters initially zero, start at instruction zero, and use increment with jump, zero-test with jump on zero and decrement with jump otherwise, unconditional jump, halt and a nonhalting sink. Halt and sink are absorbing. These programs simulate any blank-tape machine by the two stacks and scratch counter of §13.2; finite control implements the division and multiplication loops. Conversely each step is computable. The ordinary diagonal argument of §7 therefore applies. No game, group-theoretic undecidability or approximation theorem is needed here.

**Unrestricted chart.** Use §13.2 with four children, no common letters, no $D$, no clauses and no accumulator. The two signed clock letters are the only letters commuted past a time step. Initialize the counter registers and clock at leaves and use the written program directly. Let $m$ be the number of counters, $r=m+2$ (identity, counters, clock), $K=8r+6$, $G$ the bit for the halt state, and $B$ the failed-rule set. Use the score
\[
                 f=(K+G-K[B])/(K+1).
\]
Read all state colors including the two-bit child index by the spare-letter convention. Check index equivalences for every child, the commutations, initialization, nonzero clock and next-state and register equalities at the selected parent, rejecting illegal state codes. All these are fixed Boolean tests of a literal finite word list; a word for $A(x)=B(x)$ is $B^{-1}A$.

If $j$ is the first halting time, put $z=4^{-j}$; for a nonhalt put $z=0$. The supremum of the mean of $f$ is **exactly** $(K+z)/(K+1)$. Indeed §13.3 applies with $k=4$, $3^u$ instead of $9^u$ for the radius bound, and $E_0=4r$. On each retained path at time $i$ the reward is the exact halt bit, and the sum of the discounted reference bits is $z/(1-1/4)$. Thus the mean of $G$ is at most
\[
 \mu(L)\frac{z}{1-1/4}+
     \left(8r+\frac1{1-1/4}\right)\beta
 \le z+K\beta .
\]
The finite four-ary tree of §13.4 with a clock longer than its depth and a spare bit realizes the reverse limiting bound, with no extra action factors. In particular the genuine core of this reduction reduces exact strict comparison, **not** an approximation gap: the value of $z$ alone is computable to precision $4^{-N}$ by bounded simulation.

Apply Theorem V at $D=1/4$, with strict rate cut $P_0-\alpha K/(K+1)$. This gives an unrestricted finite algorithm from counters to all entries of a rational risk table. The executable interface `counter_to_risk.py` uses a finite, evaluable fix-bit formula for this chart. `expand_score` and `expand_risk` specify the exhaustive truth table, cut and full cell expansion. These are finite enumeration rules on the unbounded-integer, unbounded-storage model, not promises that the full tables fit a particular Python runtime. Even the zero-register single jump-to-self example has 20 tested words and $q=2^{65}$: a full probe tuple cannot have that length in 64-bit CPython.

The program also produces an executable **factored** kernel without that expansion. For each cell, return a triple of exact rational coefficients for $a+b\epsilon+c\alpha$ with the same two positive rationals of §§14–16 defined once by a finite arithmetic circuit. Thus the computation need not store the digits of $(10^5q^4)^{64q}$. In addition to pairs and explicitly indexed lists there is a closed form for a useful class of probes: role $u$ has tag $u$, each base field is either zero or $u$ according to a flag, and the associated marker is the field times $2j+1$ modulo $q$ for datum $j$. Pure and Latin lists have $V=0,-1/q$ respectively. If $z_r$ denotes the raw flag, $b_\ell$ the signal flag and $r(\ell)$ its designation, the unperturbed height is $B+\sum_\ell a_\ell(z_{r(\ell)}-b_\ell)/q$. The perturbation is zero on all-pure probes, and otherwise given by the actual control polynomial evaluated at the flags and modes. In particular on an all-Latin probe with all modes zero all differences vanish and its coefficient is exactly the integer numerator of the local clock score. Computing this coefficient uses the letter and successor comparisons, not knowledge of the halting time. The two looping examples in Appendix C have $q=2^{138}$ and exercise this formula as well as the actual clock simulation. The small ranked chart below instead prints every single cell as an ordinary fraction.

**Ranked dense chart.** If every nonterminal jump points strictly forward, enumerate every binary assignment to the branch instructions. Trace the candidate path using those branch choices. Mark it invalid at a false zero/positive test or if it ends at the sink. The simulation is defined even for invalid choices by never decrementing a zero. Every valid assignment ending in halt follows the genuine path and a halting path has such an extension. There are no repetitions because of the guard. For each assignment output the six rotations of $(0,2+2d,4,4,4,4)/4$ with $d$ equal to the invalidity bit, plus six fallback columns with $d=1$. At $D=1/4$, §7.4 gives rate one if some candidate is valid, at least $1+1/8$ otherwise. Use the strict cut $17/16$. This is an exhaustive column generation rule, not a claim of hardness on acyclic programs. Together the two charts are a single total reduction to a rational **input** threshold. Both charts can be run on the ranked controls, and the unrestricted chart also tests actual loops.

In the two stored ranked examples start with an increment of counter 0. The next instruction tests a chosen counter and goes to a sink on zero, otherwise decrementing it. The following instruction halts on zero of counter 0 and otherwise decrements it and goes to the sink. Choosing counter 0 at the first test gives YES; choosing counter 1 gives NO. Each full table has six inputs, one question, thirty actions. These controls are deliberately small enough for every cell to be inspected.
