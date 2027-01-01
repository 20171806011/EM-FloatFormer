# Specialist referee R — recognition, time truncation and index coding

**Verdict.** I get all four classifications in Theorem Z, at the stated interior budgets, with the stated distinction about reliance on S. I found **no blocking defect**. In particular the extra terminal indicators really do fix the lost normalization, and the mixed-index argument charges only the tests of the selected *target* index. There are two places to clarify the construction and one misleading variable name in the finite checks. I give the details, independent checks, and some stronger consequences below. The stronger consequences are referee deductions, not hypotheses used to validate the text.

**Scope.** This is an independent review of §20, not a whole-book pass. Line numbers R refer to `stages/M3_98_recognition.md` as read (125 lines, SHA-256 `2ECE08362C9B3355A73E5E6F1B0EFE1BD42202DDA13E23F0AF5B121D6366F098`); C refers to `repro/check_recognition.py` (176 lines, `41AA833B34DB21E74E37D152398FF7B64F36A8074FACC20ED069A9A1AC40F8BB`). I checked the interfaces to §§2, 7–8, 13–14 and 16–19. I take the previously proved finite-block identity V, its weighted version, the binary transfer Y, the finite-block decision algorithm and, where marked, the imported source result S as inputs. I did not redo the compression theorem or the entire underlying entropy extraction. Unless explicitly noted, measures below are uniform on the **original** finite set, not renormalized on a selected subset.

## 1. Upper bounds and reductions between index sets

**R3–19.** At a fixed positive budget (8.2) is an infimum even when the block sequence is not decreasing. Thus existence of a minimizer is precisely $\exists b\ge1\,\forall n\ge1$ with recursive matrix $(2^{R_b})^n\le(2^{R_n})^b$ by §8.3. Taking a logarithm need not preserve algebraicity, but this comparison does not take one. For finite operational counts, if $K_b>1$ then $R_J\le R_b/b<(\log K_b)/b$ by §16.4; if $K_b=1$ then $R_J=0$. Conversely zero rate gives a one-label one-letter strategy by §8.1. This last equivalence would not follow merely from subadditivity.

**R21–25.** One can compute the upper sequence by taking the running minimum of rational upward enclosures to $(\log K_i)/i$ with errors $2^{-i}$. For a given enumerator index, the first test is universal over a bounded-time output record and an upper-bound index. The second has the form $\forall k\,\exists(s,i)$ with a check on the rational output by time $s$ and $u_i$; use an output position as well for multi-output stages. Ignore malformed outputs. If successful, a dovetailing search gives $q\le R_J\le u_i<q+2^{-k}$, so the enumerator computes the real without needing a rate of convergence for either one-sided sequence. A computable real supplies such a lower enumeration by subtracting certified errors. For a fixed computable target $a$ use its canonical rational lower estimates with supremum $a$: the first test says $a\le R_J$, the second implies $R_J\le a$, and equality implies both. Real algebraic targets have an effective total list, e.g. isolate all real roots of successive nonzero integer polynomials. Prefix the index of a program, a rational, or a listed root respectively, giving $\Sigma^0_3$ in all three cases. The existential index is not a purported effective output on members. Complements give the stated dual languages.

**R29.** Finiteness is boundedness for subsets of the naturals; test all outputs up to every finite stage for the bound. For the reverse direction, any good candidate bounds the stage outputs after its introduction. If no candidate works, for any given bound there is one stage beyond all the individual counterexample stages for the finitely many candidates up to that bound. The fallback also exceeds the bound eventually. This proves the required many-one reduction; the source need not be decidable at any finite stage.

**R31–41.** The search for length is finite even when $P$ is total recursive rather than primitive recursive. Use a halting enumeration with finitely many new events per stage and cancel from the *minimum* changing index if there are several events, always before filling. At stage end all assigned numbers form an initial interval split disjointly between the enumerated set and the live markers. The interval grows by at least one, so no permanently unassigned number accidentally survives in the complement. If index $i$ is good, its length changes infinitely often and kills every allocation to every index at least $i$. Otherwise each fixed $j$ is injured only finitely often (only indices $\le j$ can act on it), so eventually its marker is outside the final set. With a membership oracle for that set, search for such a stage-end marker, and answer whether $j$ has halted **up to and including** that stage. A new halt at $j$ later would enumerate this marker, a contradiction. The construction uses no such oracle. In fact in the negative case $A_e$ has degree **exactly $0'$**, since every c.e. membership question also reduces to halting. Not every noncofinite c.e. set is noncomputable; the stronger alternative comes from this particular construction, as R8 requires.

## 2. The stopped geometry

**R45–49 and §17.1.** At time 1 both waiting counters are one; at selection time $t$ they are $t$. The first decrement is on the selection transition itself, so the first zero is read and $-1$ emitted at time $2t$, including $t=1$. No halting detection is needed to insert a later output pulse: simulate one fixed universal enumerator with its own duplicate list, pausing simulation to check and record each well-formed natural number. A new number yields exactly one pulse, and every finite piece of the simulated computation eventually finishes if the corresponding piece of the original enumeration does. After an actual halt use idle steps. The clock measures *these* simulation steps, not an assumed constant slowdown. By §13.2 this is a fixed finite register program with unit changes. For $x=k^{-e}, y=k^{-t}$ the post-payment tail is at most $y^2/(k-1)$; $|x-y|\ge(1-1/k)y$ when $t\ne e$, and $9/16>1/3$ at $k=4$. Thus every wrong choice scores strictly below $x^2$, including no choice. For the right choice $0<F_e\le x^2 k/(k-1)<1$. Simulating through step $m$ leaves at most $k^{-m}/(k-1)$ unknown in the positive series. This gives uniform computation, not eventual knowledge that the last pulse has happened.

**R51–57.** Use total decoded colors (including on illegal bit patterns) with $L,T\subseteq A$ by definition. The indicators are checked even at dummies, leaves and terminals, and the commutations also at roots outside the actual time paths. The register and next-state checks, unlike these indicators, need a parent only for $A\setminus T$. There is no reason to impose the nonzero clock test at a dummy. A terminal is legal at time zero, on a waiting step **without** selection, on the actual $-1$ command, or in the post-payment phase. In a countdown implementation the end check must use the actual command, e.g. the zero test in that state, not merely membership in a countdown state which might be shared with earlier steps. A terminal still gets its current reward; it skips only the transition. The condition and every compared equality are finite word-fix tests via the rules of §§2 and 13. No unfixed-length walk or growing set of colors is needed.

**R59–64.** Write $a,l,t,z$ for the masses of $A,L,T,Z$. Summing over each permutation's targets gives
\[
 \Delta_1=k(a-l)-(a-t),\quad
 \Delta_2=t-(k-1)z,\quad
 \Delta_1-\Delta_2=k-1-kl .
\]
Their absolute bounds are $k\beta,(k-1)\beta$ respectively. No assumption $L\cap T=\varnothing$ was used. In fact the pointwise summand for the difference is
\[
 m(x)+n(x)-[x\in A],\quad
 m(x)=\#\{u:h_u x\in A\setminus L\},\quad
 n(x)=\#\{v:f_v x\in Z\}.
\]
It vanishes off $B$ and lies between $-1$ and $2k-1$. Thus
\[
 -(2-1/k)\beta \le l-(1-1/k)\le\beta/k ,
\]
a useful one-sided improvement to (20.2). The second family of indicators is not redundant: omitting it permits a forest with all its tops terminal but no dummy and a strictly excessive leaf fraction.

**R65.** For $D_0=\mu|_L$, $D_j=T_0^jD_0$, put $Q=\mu|_A-D_0-T_0\mu$. Every good active nonterminal sends to $A\setminus L$, and each target has at most one incoming edge for each of the $k$ child letters. Hence $Q$ is a nonnegative **measure**, not just a positive total. Since the sum of target indicators on good roots equals the number of good active nonterminals,
\[
 \|Q\|=\frac1k\int_B m(x)\,d\mu(x)\le\beta .
\]
Use $T_0\mu=T_0(\mu|_A)$ and $\|T_0\|\le1/k$ to telescope:
\[
 \mu|_A-\sum_{j\ge0}D_j=\sum_{j\ge0}T_0^jQ,\qquad
 \Big\|\sum_{j\ge0}T_0^jQ\Big\|\le\frac{\beta}{1-1/k}.
\]
This also handles regions disconnected from all leaf paths. The last coefficient can be tight: take four nonleaves each selecting a different letter and pointing to itself, and three bad leaves. Each $h_u$ fixes its own nonleaf and exchanges the other three with the three leaves. All four target indicators hold at each bad leaf. There are no terminals or dummies. For the remaining checks one may take the product with a bit, the clock shift identity and the elapsed register flipping that bit on nonleaves only. Use a post-payment idle state and unchanged zero counters there. Only the leaves need fail. Then $D_j=0$ for positive $j$, and the missing fraction $4/7$ is exactly $(3/7)/(1-1/4)$.

**R67, first-obstruction estimate.** Count pairs (leaf, length $j$) with mass $k^{-j}d\mu$ only through the first terminal and only if all earlier sources are good. This is exactly the measure $D_j$ at their endpoints; endpoints themselves may be failed. For each discarded pair choose the first level $s\le j$ witnessing $B_{j-s}$. With $m=j-s$ its charge is at most $k^{-m}D_s(B_m)$. Summing first over $s$ costs at most $k^{-m}\mu(B_m)$ by the preceding measure inequality. Thus there is no loss for the number of possible time histories, and no assumption of forward injectivity of the selected parent map. The stated $r3^m\beta$ bound is valid. Even $r(2m+1)\beta$ suffices because all clock words reduce to a single signed power. Accordingly $E$ can be replaced here by $r k(k+1)/(k-1)^2$.

**R67, why retained paths are real.** Freeze the realized sequence of child letters on each path. To expand a counter register at depth $u\le j$ back through step $s$, move the suffix of at most $u-s-1$ clock steps through the time letter at the updated register image of the source. Each commutation needed is within $u-s$ signed clock steps from a listed register image. The same holds for elapsed time. All these roots pass on a retained path. The register at $u$ is therefore the frozen time permutation product applied to $S^q$ of the leaf for the accumulated update $q$, initially zero. The leaf itself maps to the actual depth-$u$ endpoint under that same product. This makes the elapsed test precisely $S^u x\ne x$ for all $1\le u\le j$, since good selected edges do not lead to leaves. Inductively every nonnegative counter at step $u$ is at most $u$, so all its zero tests are correct. The waiting decision reads exactly the actual local bit. The program, including the current command at a terminal, is therefore the reference program until the retained endpoint. This argument does not move a register permutation through a time letter as though they commuted. In the nonstopping test case below the same induction uses §13.3's RESET and signed word expansion for the accumulator.

**R67–76, the boundary charge.** For a given leaf the retained lengths are an initial segment: a previously witnessed obstruction persists under every larger radius, and the earlier-source requirement cannot be restored once lost. Through a retained terminal the prefix is at most $F_e$; no negative term can be pending. The same holds for a complete infinite path. For a proper retained prefix followed by an obstruction, let $j$ be the *first omitted endpoint*. Its previous endpoint was a good nonterminal if $j>0$, so the length-$j$ path exists in $D_j$ and is discarded. A bad start is counted at $j=0$. This remains true when the first obstruction is behind the endpoint at a positive radius. Extend the reference computation by arbitrary waiting choices if necessary. Its whole sum is bounded by $F_e$, so the prefix exceeds $F_e$ by at most $k^{-j}/(1-1/k)$. In fact $k^{-j}$ alone suffices, since there is at most one future negative pulse. The total cost of the latter bound is at most the discounted discarded mass. The actual discarded endpoints cost at most the same mass again; the residual costs at most $\beta/(1-1/k)$ and dummies have reward zero. Using the manuscript's weaker bounds gives exactly R70. Any strictly larger $K$ forces strict loss whenever there is a failed root. The normalization really is between zero and one even on failures.

**R78–80.** The prescribed forest has $k^{N+1}-1$ active vertices and $(k-1)k^N$ leaves before taking the clock product. The domain of each child map and its intended image each have size $k^N-1$; the complementary image is precisely all leaves and the dummy. Each extra map may exchange its own top with the dummy. Extend these permutations trivially on the clock and spare bit. On every level the register is a fixed clock shift and hence a permutation, including at the top. Take identity register assignments on the dummy. The clock period $N+1$ suffices. The spare factor realizes all Boolean colors by local flips. **Editorial clarification:** the words “using the same color choices at a given level” must mean the program, waiting and work colors only. Child indices must distinguish siblings, and terminal colors must distinguish the tops. A literal common value for **all** colors on a level would fail the indicators. The immediately preceding construction already specifies the needed distinctions.

At depth $N\ge2e$ the mean raw reward is precisely $(1-1/k)(x^2+\sum_{j\in J_e,\ j\le N} k^{-j})$. This proves both limiting sharpness and equality when the set of pulses is finite and $N$ sufficiently large. Conversely any attaining action must be clean. An infinite path from a leaf in such a finite action would force its clock orbit to have no period. A finite path with no selection scores zero, one with a wrong selection scores strictly below $x^2$, and one selecting $e$ loses a positive omitted tail when the set is infinite. The leaf mass is exactly $1-1/k$; each leaf has positive mass. Thus equality is then impossible, even on actions with nonuniform terminal depths.

The exact identity at **each** $n$ of (14.1) rather than merely equality of infima is indispensable. See §4 of this report below.

## 3. Nonstopping mixed indices and sparse dates

**R84–95.** Use a fixed effective ordering of all pairs, independent of the external price parameter. To generate a finite requested test, generate all its finitely many predecessors as needed. The construction requires an effective game for the *waiting machine*, not a decision on its output. With the $\lambda=1/2$ version of S and §13.1, every NO test has mean at most $1/2$ on every triple. For the YES direction, the distinct cross differences isolate one slot for each commutator and the two layers make its action the same on both. A foreign offset is either smaller than the current spacing or zero modulo the current period; neither can match a positive cross difference below that period. Products therefore realize any finite list of completed YES tests on every point. No infinite simultaneous finite action is being inferred.

Use $D$ here for the bit, not the risk budget. Waiting ends at first selection, before any activation. The bit may change in time outside the locked intervals; it is invariant under each signed common generator at all roots. Holding it on transitions from BEGIN up to but not including REWARD gives the intended value at REWARD. Branches of the program generator do not depend on the Boolean answers. The timer prescription is implementable: count transitions in $[0,j_{t,0})$ and then $[j_{t,i},j_{t,i+1})$. This includes the waiting steps and does not count a reward transition twice. Increment the current bank simultaneously with each ordinary unit update, using a separate preceding bank and its scratch register for the unit transfers. At the first reward the preceding count is $j_{t,0}$; inductively at reward $i$ it is at least $j_{t,i}/2$. The required transfers alone then take at least $(i+2)j_{t,i}$ transitions, more than needed for the next inequality, and the next difference is again at least half the new date. Clearing and loop bookkeeping add time and do not invalidate the lower bounds. No unbounded alphabet or query to the absolute time is required.

**R97–105.** For precision it helps to define the reference even on arbitrary corrupt actions. From each leaf $z$ choose $t$ by the first positive-time one among $D(p^l z)$, or never. For each test of that $t$ use $d_i(z)=D(p^{a_{t,i}}z)$ and the value $Q_{t,i}(z)$ computed by the original common permutations at the leaf. Then its infinite reference sum is zero for no selection, otherwise
\[
 2xy-y^2+\sum_i k^{-j_{t,i}}\big[-1+d_i(z)(2Q_{t,i}(z)-1)\big].
\]
On retained endpoints the clock, accumulator and carrying checks give exactly these rewards; even on other endpoints the magnitudes are at most two. Thus replacing actual means by these reference sums costs at most $2/(1-1/k)$ times $\beta$ for the residual and $4E_0\beta$ for the two sides on discarded paths, including extensions beyond a failed source. Absolute convergence justifies all sums, without requiring a common schedule across leaves. The penalty rule with base $K+2$ and denominator $K+3$ covers both the minimum $-2$ and the maximum $\le1$.

Write $M_e=x^2-T_e$, $W=\{z\in L:t=e\}$. Since all post-selection tests are nonpositive and $T_e\le x^2/(k-1)$, each other choice including no selection contributes strictly below $M_e$. In particular **no sum of errors over wrong indices** is necessary. On $W$ discard the nonpositive YES terms. This leaves
\[
 \mu(W)M_e+\sum_{i\notin A_e} k^{-j_{e,i}}\int_{W_i}(2Q_{e,i}-1)\,d\mu
\]
as an upper bound on that part. The baseline $-1$ for each NO test applies to **all of $W$**, not just $W_i$. The improvement term can have either sign, and conditioning on the activation bit without a repair would be invalid.

**R106–110.** If $z,pz,\ldots,p^a z$ all pass, then for any signed common generator $g$, $p^l(gz)=g p^l z$ through depth $a$, by the checks at the sources along the original path. No check at $gz$ is needed. Leaf membership and all the relevant bit values agree for these two starts. As $a=a_{e,i}>e$, at most $\sum_{l=0}^a k^l\beta\le 2 k^a\beta$ mass can leave $W_i$. This uses indegree at most $k$ even on corrupt roots, not independence of choices or tests. Restrict each common permutation to the internal arrows on $W_i$ and biject the missing sources to missing targets. Its inverse has the same number of changed arrows. Any changed literal walk must have a first changed step, whose preceding modified prefix is a measure-preserving permutation of $W_i$. The total changed-root mass is at most $2\ell_{e,i}k^a\beta$, where $\ell$ counts all occurrences, including inverses inside substituted words. The changed integrand has oscillation two. Apply S to the completed triple on all of $W_i$ (zero contribution when empty), to bound the integral by $4\ell_{e,i}k^a\beta$. Discounting first gives
\[
 4\beta\sum_{i\notin A_e}\ell_{e,i}k^{a_{e,i}-j_{e,i}}
 \le4\beta\sum_{i\ge0} k^{-i-1}
 =4\beta/(k-1),
\]
using $\ell k^{-\ell}\le1$, including $\ell=0$. This is stronger than the manuscript's $4\beta$. Since $0<M_e<1$, replacing the leaf fraction by its limiting value costs at most $\beta$. This verifies the full mixed-index bound.

**R111–115.** In the matching ordinary truncated tree the unextended child arrows hit every nonleaf exactly once per letter. The completion maps unused sources to leaves; the top fails the ordinary index check. Give every branch the same selection and activate only intervals for completed YES tests. A single finite product as above realizes them. On incomplete intervals it suffices to carry the chosen bit and run the actual updates through the top. NO intervals pay $-1$ by inactivation whatever their truth values on that product. The total weights are $k^{-j}/\sum_{l=0}^N k^{-l}$, and the top penalty vanishes in the limit. This proves exact contact with (20.4), not an oracle-free construction of near-optimal models. **Clarification:** “Neither the schedule ... depends on $e$” means the *program* and the indexed family of schedules $(a_{t,i},j_{t,i})$ are fixed. The particular subsequence read after selection $t=e$ certainly can depend on $e$.

**R119–125.** With exact previous digits subtracted, the next rescaled value is either $\le1/(k-1)$ or $\ge1$. Requesting error at most $k^{-j_{e,i}}/4$ before scaling suffices to distinguish these at threshold $1/2$. In the opposite direction, computing until the geometric remainder is small is effective from a membership oracle. Thus $T_e$ and $A_e$ have precisely the same Turing degree, including computable coinfinite cases. If the complement is infinite, each truncation ending on a one has numerator $1\bmod k$ and is followed by a nonempty tail bounded by $k^{-(i+2)u}/(1-1/k)$, $u=j_{e,i}$. The truncations are distinct. A nonzero integer polynomial of degree $h$ can vanish at only finitely many of them, while at the rest its magnitude is at least $k^{-hu}$. A zero at the limit would force an upper bound of the derivative maximum times that tail, impossible even on the sparse subsequence of one digits. This argument includes degree one. All finite complements give rational values. The outer affine coefficient of $T_e$ in the **rate** is positive and rational, so all properties survive. The marker alternative proves the simultaneous lower bounds with the negative answers even of degree $0'$; other noncofinite indices need not have that degree.

## 4. Shape, budget and finite-block transfers

**R7–11, 80, 111–125.** The lists of payments are respectively $(-1,0,2x,1)$ and $(-2,-1,0,2x)$, with fixed order for the indicated $x$. The failed-rule levels are strictly separated from the good levels because $K$ is fixed sufficiently large. Threshold increments with zero and one adjoined are affine, sum to one and may include zeros. Each threshold can be defined by the order of the cases alone, not by a comparison of an unbounded index coded inside a test. Use one predicate per increment, **not** a repeated list of length equal to a varying common denominator.

In §§14–16 replace the mode savings by $\alpha\lambda_b$ as in the first paragraph of §18.1, without the outer buffer. The mismatch still costs the full unweighted count. The buffer dominance only needs $\alpha\lambda_b\le1$, and the discrepancy in the weighted gain in (16.6) is bounded by that unweighted count. The Gibbs contribution in (16.8) is $H-\alpha\lambda_b$ at passive bit $b$. All dimensions, the budget-fixing extra component, $P_0,\alpha$ and the normalizing factor are fixed because the lists are fixed. Thus $R_n/n=P_0-\alpha v_n$ for the optimum on **exactly $n$ points**, giving finite attainment equivalence, and $R_J=P_0-\alpha v$. Only positive passive prices vary, so the zero pattern and the transitive relabelings are preserved. Uniform computation in the first family is also possible from promised tables rather than generator indices: search for a matching generated table by exact finite comparison. Equivalently use a single nonconstant affine entry, e.g. a mode with only one varying-weight buffer passive. Recover $x$ and test for a negative integral power of the base.

If taking common multiples of the widths for the two reductions, repeating input letters, questions and columns preserves **each $R_b$**, not only $R_J$. In the moment game of §8.2 lift an old strategy ignoring copies and push any new prior onto old letters for one direction. For the other, place an old prior on chosen representatives, restrict new strategies to representative questions and project their actions. This gives an old strategy of no larger losses on those representatives, hence no smaller exponential mean. The game values agree at every slope. The same statement for the binary transfer instead follows from §19 with $d_0=D$. It need not preserve $K_b$; it need not preserve an affine line or bounded alphabet sizes. No hardness claim for a finite set of binary tables at one fixed budget results.

## 5. Further consequences and adversarial checks

These deductions are optional; they do not repair a missing premise in Theorem Z.

### 5.1 Least attaining block, with no effective choice even on a simple promise

For finite $A_e$ define $m_e=\max(\{2e\}\cup J_e)$ in the stopped template. Its least attaining information block $b_*$ satisfies
\[
              k^{m_e+1}\ \le b_*\ \le 2(m_e+1)k^{m_e+1}.
\]
Indeed any attaining model is clean. Every leaf must select $e$ and stop no earlier than $m_e$: stopping before payback is illegal, and missing a later pulse strictly decreases the total. There is a terminal, so there are at least $k-1$ terminals since their number is exactly $(k-1)|Z|$. Every active nonleaf has exactly $k$ distinct active nonterminal children, one per time permutation. Unroll backwards from each terminal to distance $m_e$. No vertex at smaller distance can be a leaf. These trees are disjoint, including across distances: a vertex has at most one selected successor and hence a unique first terminal and distance if it ever reaches one. Together with at least one dummy there are at least $(k-1)\sum_{d=0}^{m_e} k^d+1=k^{m_e+1}$ points. The upper bound is the explicit forest at depth $m_e$ with a period-$m_e+1$ clock and spare bit. Apply the exact finite-block identity.

There is **no partial computable procedure guaranteed to return even an upper bound for $b_*$ on all promised empty-or-singleton enumerations** in this family. Given a machine, form the enumerator that emits zero once if that machine halts, and otherwise never emits. Its index is always promised. A returned bound lets us simulate the selected clock through that many steps. Any pulse that will ever occur must already have happened, deciding halting. This conclusion needs no S and holds with uniformly approximable, individually rational rates. It also transfers to the growing binary tables by exact preservation of the information sequence. It is stronger than the general language hardness alone.

Conversely the nonstopping family of §20.4 has **no** finite attaining block, even for the rational answers. A clean finite action there is impossible by the leaf clock argument and the ordinary positive leaf fraction. Thus $\beta\ge1/n$. R109–111 imply
\[
        R_n/n-R_J\ \ge\ 3\alpha/((K+3)n).
\]
Consequently the three third-level recognition bounds hold on a family with this uniform quantitative failure of finite attainment. This lower bound on the deficit is not an upper bound or a modulus of convergence.

### 5.2 An elementary simultaneous second-level variant

One can optionally space the *successive distinct output pulses* in §20.3 so that if $u_i,u_{i+1}$ exist then $u_{i+1}\ge(i+2)u_i$. Use the two timer banks of R95, suspending the simulation to insert the requisite delay before the next pulse; the current timer still counts every transition. Every pending pulse occurs after only finitely many extra steps, and no decision whether another pulse will occur is made. The program remains fixed and the geometric approximation algorithm is unchanged. Then an infinite output set gives a transcendental sum by the argument of R121. On this computable sequence, **finite attainment, rationality and algebraicity coincide**, and are $\Sigma^0_2$-complete on indices without S. Uniform computability of the rates on the sequence makes equality to each specified computable target $\Pi^0_1$ there (a strict separation is semidecidable), giving the matching upper bound for the last two. This is not the general third-level lower bound.

### 5.3 One and the same affine line for all the hardness results

R9,123 allow a separate template for each reduction. A stronger simultaneous reading also works, using S for the combined family. Here are the details since simply equating the dimensions would not imply it.

Use $k=32$, the stopped geometry of §20.3, and all three common letters and the clock. Give even dummies a default index $c$, and extend $p=h_c$ everywhere for **reference** purposes only. Check all usual commutations at every root; require $c,L,D$ invariant under signed common generators everywhere. Use one program tracking the parity of the waiting counter in finite control. For $t=2d-1$ use the positive-pulse program on enumeration $d$, for $t=2d$ the negative-test program on enumeration $d$ after the two payments. Compute $d$ in unit steps after payback. The tests are generated for all $(d,i)$ as above, with dates measured from time zero for the corresponding choice $2d$. Allow stopping initially and when waiting without selection. After selection allow stopping **only** for odd $t$, and then only at or after the negative payment. This is a finite local command test. Initialization and updates on active nonterminals are as before, with the accumulator and activation rules in the test branch.

Set $x=k^{-e}$. The desired leaf target $M_e$ is $x^2$ plus the positive pulse series for odd $e$, or $x^2$ minus the NO series for even $e$. It lies strictly between zero and one. For $t\ne e$, $y=k^{-t}$, one has
\[
 2xy-y^2+y^2/(k-1)<x^2-x^2/(k-1)\le M_e .
\]
Indeed $\min(x,y)\le\max(x,y)/k$ and $(k-1)^3>k^2+1$. This compares the **largest positive wrong-index bonus** with the **worst negative target tail**, not just each in isolation.

Define a whole reference path even past terminals using the extended $p$ and the previously specified waiting and activation bits; ignore actual post-terminal transitions. Bound its sum by $H(z)=M_e$ except for leaves reference-selecting the even target $e$. On those leaves put
\[
 H(z)=M_e+\sum_{i\notin A_{e/2}} k^{-j_{e,i}}D(p^{a_{e,i}}z)(2Q_{e/2,i}(z)-1).
\]
This dominates the full reference by dropping nonpositive YES terms. Crucially $H(z)\ge x^2-2x^2/(k-1)>0$ in this exceptional case. A retained legal terminal reached while still waiting has prefix zero, hence at most $H(z)$ **whatever the continuation on the extended map**. A retained legal terminal after selection belongs to the odd branch with no negative term pending, so again its prefix is at most $H(z)$. A first discarded endpoint costs at most $2k^{-j}/(1-1/k)$ in prefix overshoot. The stopped residual and the first-obstruction argument with eight signed letters give a total additional error bounded by
\[
 \left[2/(1-1/k)+(2+2/(1-1/k))r/(1-9/k)\right]\beta.
\]
Membership in the exceptional activated sets is still determined by the original leaf and bits on the extended map. Its indegree is at most $k$ and the required commutations and invariances were imposed everywhere. Thus the same completion estimate adds at most $4\beta/(k-1)$ to $\mu(L)M_e$; the leaf replacement costs at most $2\beta$. Choose fixed integer $K$ strictly larger than the sum of all the error coefficients.

For odd $e$ take the stopped forest with common letters identity; it has exactly the required attainment behavior. For even $e$ take the ordinary nonstopping approximants with all vertices active, $T=Z=\varnothing$, and arbitrary extra permutations $f_v$. Their second indicators hold identically, the top errors vanish, and the product models give the same NO series as in §20.4. No clean finite action can attain the even target: every leaf must stop, so no such leaf can actually select the even target, and every other legal prefix is strictly below it. With $G\in\{-2,-1,0,2x,1\}$ use $(K+2+G-K[B])/(K+3)$. The weighted transfer now uses one fixed predicate list and one affine line, with odd and even subsequences realizing the respective reductions for every positive integer $d$. The odd subsequence is uniformly approximable. The independent stopped-only proof still needs no S. The $1/n$ estimate in §5.1 above was for the original **nonstopping** family, not asserted for the merged template.

## 6. Certificate review

I ran C with isolated assertion-enabled UTF-8 Python. All three advertised PASS lines were produced.

* **C1–9,169–176:** plain standard-library integer and rational operations, optimization refused; the five marker traces and six depths are actually invoked.
* **C12–41:** the changing-length and halting *events* are simulated inputs. The minimum cancellation threshold is correct. The checks cover the live/dead partition and the no-later-event condition **within the trace**; no extrapolation to stabilization is justified or claimed.
* **C44–71:** enumerates all vertices of the given equal-depth witnesses, tests the actual bijections, target iff rules and forward paths, including simultaneous leaf/terminal at depth zero. It is a check of the geometry, not the full universal counter machine. **C72–82:** the numerical rewards are a toy command stream. Depth one is the deliberately illicit stop, giving $3/32>(3/4)(4^{-2}+4^{-3}+4^{-5})$; depth five gives exact contact and removing the dummy then inflates the mean. This is not an asserted enumeration time bound for the compiled program.
* **C85–101:** enumerates all $\binom{20}4=4845$ partitions, including the intersection color, and checks the leaf discrepancy from the necessary count inequalities. **C102–108:** a naming trap. The loop variable called `nonterminal` must mean **total number of good vertices**, and `good` the number of **good active nonterminals**. With these names changed to `all_good` and `good_nonterminal`, the existing loops and guard are correct without changing arithmetic. If the first variable were the number of all nonterminals, $n-\text{nonterminal}$ would not bound the number of bad roots; failed nonterminals matter too. For example let every point be active nonterminal and nonleaf, and all $h_u$ identity: every point fails and every target indicator holds. The current numerical enumeration covers that instance with both loop variables zero, not with the first equal to $n$. This is a residual scalar test conditional on the count bound, **not** a proof of pointwise domination or the infinite telescope. **C109–113:** the integer margin is positive for all tested $r$ by the extra one inside the ceiling.
* **C116–137:** exact comparisons on the indicated finite grid, including a possible unfinished countdown and normalized sorted weights. The fixed 200 is an illustrative order/normalization check, not a claimed universal penalty for an unspecified register count. **C138–157:** the four dates are sparse examples; digit subtraction and the geometric tail tests use exact integers. **C158–166:** the formula for a uniformly activated whole population is correct. It would not suffice to control an activation-selected subpopulation. The signed-arrow argument above is essential; the additional checks below include strictly positive benefits before repair.

## 7. Additional independent finite checks

The following single standard-library block was executed in memory with assertions enabled. It checks bounded marker searches, nonuniform terminated forests with a genuine clock factor, delayed obstructions including a lost payback, the extremal residual geometry, a concrete half-test with a cherry-picking attack, and mixed choices. The toy half-test is $[bz=z]\land[a^{-1}ba z\ne z]$; its accepting set maps injectively under $a$ into its complement. The optional-activation tests use all triples of root statuses on three vertices with all pairs of permutations. They deliberately do not assume the original conditional mean is nonpositive. The finite checks are not a simulation of the imported theorem or a decision of any infinite property.

```python
from fractions import Fraction as F
from itertools import permutations, product
import sys

if not __debug__ or sys.flags.optimize:
    raise SystemExit("Keep assertions enabled.")

# Length increases computed from actual bounded predicate searches.
for good in (None, 0, 4):
    length, live, out, history = {}, {}, set(), []
    fresh = 0
    events = {5: 1, 7: 0, 13: 4, 27: 3, 51: 2}
    for s in range(60):
        cut = events.get(s, s+1)
        for i in range(s+1):
            m = length.get(i, 0)
            while m < s and (i == good or m < i+1) and m*m+i+1 <= s:
                m += 1
            if m > length.get(i, 0):
                cut = min(cut, i)
            length[i] = m
        for j in range(cut, s):
            out.add(live.pop(j))
        for j in range(cut, s+1):
            live[j] = fresh
            fresh += 1
        if s not in live:
            live[s] = fresh
            fresh += 1
        assert set(live) == set(range(s+1))
        assert len(out)+len(live) == fresh
        assert set(live.values()) | out == set(range(fresh))
        history.append(dict(live))
    for j in range(8):
        stop = next(s for s,H in enumerate(history) if j in H and H[j] not in out)
        assert all(h > j for s,h in events.items() if s > stop)
        assert all(H[j] == live[j] for H in history[stop:])
        if good is not None and j >= good:
            assert stop >= 50
        if good is None:
            assert stop <= 57
print("PASS: marker traces with bounded witness searches and late halt events")

# Unequal depths, clock and spare-coordinate factor. Time 1: +1/2,
# time 2: -1, then idle. Counts below are unnormalized (one per root).
def forest(depths, defects=False):
    k, period = 4, 1+max(depths)
    dummy = (-1,0,0)
    A = {(s,j,i) for s,h in enumerate(depths)
         for j in range(h+1) for i in range(k**(h-j))}
    U = A | {dummy}
    T = {(s,h,0) for s,h in enumerate(depths)}
    L = {w for w in A if not w[1]}
    assert k*len(L) == (k-1)*len(U) and len(T) == k-1
    H = []
    for u in range(k):
        h = {(s,j,i):(s,j+1,i//k) for s,j,i in A-T if i%k == u}
        h.update(zip(sorted(U-h.keys()), sorted(U-(A-L)), strict=True))
        assert set(h) == set(h.values()) == U
        assert all((h[w] in A-L) == (w in A-T and w[2]%k == u) for w in U)
        H.append(h)
    for v,t in enumerate(sorted(T)):
        f = {w:(dummy if w == t else t if w == dummy else w) for w in U}
        assert set(f.values()) == U and {w for w in U if f[w]==dummy} == {t}
    X = set(product(U,range(period),range(2)))
    def shift(x,d):
        w,q,b = x
        return w,(q+d)%period,b
    def step(x,u):
        w,q,b = x
        return H[u][w],q,b
    def regs(x):
        j = x[0][1]
        return (0,j,int(j>0),int(j==1))  # identity, elapsed, t, countdown
    for m in range(4):
        assert {shift(x,regs(x)[m]) for x in X} == X
    for x in X:
        w = x[0]
        j = w[1]
        if w in A:
            assert (shift(x,j)==x) == (w in L)
        if w in A-T:
            u = w[2]%k
            y = step(x,u)
            ds = (0,1,int(j==0),int(j==0)-int(j==1))
            for a,d,b in zip(regs(x),ds,regs(y),strict=True):
                assert step(shift(x,a+d),u) == shift(y,b)
        for u,d in product(range(k),(-1,1)):
            assert shift(step(x,u),d) == step(shift(x,d),u)
    B = {x for x in X if x[0] in T and x[0][1]==1}
    if defects:
        B |= {((0,1,0),0,0), ((1,2,0),0,1)}
    G = {x: (1 if defects and x in B else {1:F(1,2),2:-1}.get(x[0][1],0))
         for x in X}
    n = len(X)
    # Distance to a failed vertex after taking a register image.
    dist = {x: min((abs(d) for a in regs(x) for d in range(-period,period+1)
                    if shift(x,a+d) in B), default=period+1) for x in X}
    dmass = {x:F(0) for x in X}
    drops = firsts = overs = remote = 0
    for leaf in (x for x in X if x[0] in L):
        v, path, prefix, dropped = leaf, [], 0, False
        while True:
            j = len(path)
            path.append(v)
            wt = F(1,k**j)
            dmass[v] += wt
            obstructed = any(dist[y] <= j-i for i,y in enumerate(path))
            assert not dropped or obstructed
            if obstructed:
                drops += wt
                if not dropped:
                    firsts += wt
                    remote += int(dist[v] > 0)
                    excess = max(0,prefix-F(1,16))
                    assert excess <= wt
                    overs += excess
                dropped = True
            else:
                prefix += wt*G[v]
            if v in B or v[0] in T:
                break
            v = step(v,v[0][2]%k)
        assert dropped or prefix <= F(1,16)
    residual = sum(int(x[0] in A)-d for x,d in dmass.items())
    assert all(0 <= d <= int(x[0] in A) for x,d in dmass.items())
    assert 0 <= residual <= F(k,k-1)*len(B)
    assert overs <= firsts <= drops <= 4*F(k*(k+1),(k-1)**2)*len(B)
    assert sum(G.values()) <= n*F(3,64) + overs + drops + residual
    if defects:
        assert min(remote,overs,residual) > 0
    elif min(depths) >= 2:
        assert sum(G.values()) == n*F(3,64) and not B
    elif min(depths) == 1:
        assert sum(G.values()) > n*F(3,64) and B
    else:
        assert L & T and sum(G.values()) < n*F(3,64) and not B

for first in range(3):
    forest((first,2,3))
forest((2,3,3),True)

# Residual bound attained: three bad leaves, four self-parenting
# nonleaves. Each bad leaf has all four target indicators turned on.
nodes = set(range(7))
bad, internal = {4,5,6}, set(range(4))
for u in internal:
    h = {u:u}
    for i,j in zip(sorted(internal-{u}),sorted(bad),strict=True):
        h[i],h[j] = j,i
    assert set(h.values()) == nodes
    assert {x for x in nodes if h[x] in internal} == bad | {u}
assert len(internal) == F(4,3)*len(bad)
assert len(internal)-F(len(internal),4) == len(bad)
print("PASS: stopped unequal forests, remote obstruction, exact residual saturation")

# A concrete universal half-test: b fixes z but moves a(z).
# Accepted roots inject by a into nonaccepted ones. Check mixed
# selections, optional activations, and all internal completions below.
Z = tuple(range(3))
perms = tuple(permutations(Z))
def Q(a,b,z):
    return int(b[z]==z and b[a[z]]!=a[z])
def close(g,W):
    out = {x:g[x] for x in W if g[x] in W}
    out.update(zip(sorted(W-out.keys()),sorted(W-set(out.values())),strict=True))
    assert set(out) == set(out.values()) == W
    forward = sum(out[x]!=g[x] for x in W)
    assert forward == sum(g.index(y) not in W for y in W)
    return out,forward

k = 32
# Scale by (k-1)*k^20: e=2, reward dates 10 and 20.
dates, begin = (10,20),(5,11)
assert all(j-a >= i+1+4 for i,(j,a) in enumerate(zip(dates,begin)))
weight = [(k-1)*k**(20-j) for j in dates]
M = (k-1)*k**16-sum(weight)
wrong = [2*(k-1)*k**(18-t)-(k-2)*k**(20-2*t) for t in (1,3)] + [0]
assert max(wrong) < M
cases = leaks = 0
for a,b in product(perms,repeat=2):
    benefit,charge = {},{}
    for flags in product((0,1),repeat=len(Z)):
        W = frozenset(z for z in Z if flags[z])
        A,da = close(a,W)
        B,db = close(b,W)
        assert 2*sum(Q(A,B,z) for z in W) <= len(W)
        changed = sum(Q(a,b,z)!=Q(A,B,z) for z in W)
        assert changed <= 2*da+2*db
        benefit[W] = sum(2*Q(a,b,z)-1 for z in W)
        charge[W] = 2*(2*da+2*db)
        assert benefit[W] <= charge[W]
        leaks += int(benefit[W] > 0)
    for states in product(range(7),repeat=len(Z)):
        # 0..3: e chosen with each possible two-bit activation pattern.
        # 4,5: wrong index with maximal possible positive tail; 6: idle.
        val = sum(M if t<4 else wrong[t-4] for t in states)
        err = 0
        for i,w in enumerate(weight):
            W = frozenset(z for z,t in enumerate(states) if t<4 and (t>>i)&1)
            val += w*benefit[W]
            err += w*charge[W]
        assert val <= len(Z)*M+err
        cases += 1
assert cases == 36*7**3 and leaks > 0
assert sum(4*4*F(1,k**(j-a)) for j,a in zip(dates,begin)) <= F(4,k-1)
for k in (4,32):
    assert (k-1)**3 > k*k+1
    for e,t in product(range(1,7),repeat=2):
        x,y = F(1,k**e), F(1,k**t)
        if e!=t:
            assert 2*x*y-y*y+y*y/(k-1) < x*x-x*x/(k-1)
print("PASS:",cases,"mixed patterns;",leaks,"positive uncompensated selections")
```
