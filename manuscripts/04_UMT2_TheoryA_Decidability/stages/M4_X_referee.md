# Specialist referee X — index selection, fixed dimensions, and the outer mask

**Scope and verdict.** I find no mathematical blocker in either new chapter. S₁ and the strict lower bound (also its complement) do **not** use the game theorem. S₂ uses the effective finite perfect / at-most-one-half version of S in §2.1. The second-level claims are relative to that named source theorem, not to an assumption of exact finite attainment for arbitrary tests. No fixed positive approximation gap follows. I did not audit another project, an infinite-model version, or the external compression proof itself.

**Reviewed copies.** Line numbers below refer to `stages/M3_92_selector.md` (93 lines including §17.4, SHA-256 `6DC60912E77FC5F82408FB6976BD5587F9542D2080040D011C9FAFADFC956511`) and `stages/M3_94_dimensions.md` (179 lines, SHA-256 `F8B29C26FEC4C2A1EA70BDF81A1DD58063FF04542DFDAAF1F2FC45B2B66B20EA`). I checked the hypotheses in §§13–16 against §§1–8. In §§17.1–17.3, $k=32$ is a branching factor (changed to 4 in §17.4), **not** the $k=\log_2 q$ used from §14 in §18. The waiting bit is not the budget $D$. The penalty integer of §17 is not the polynomial bound $K$ of §18. Below $n$ is a positive block length; $v_j$ refers to actions on exactly $j$ points, not necessarily an increasing sequence.

## 1. Selector: action, payment, and uniformity

**17:1–19.** There are two reductions, not a reduction from halting to the cut of a single fixed number. In fact a computable many-one reduction of *every* c.e. language to an upper cut in the rational order is impossible. Enumerate partial computable maps $f_i$ to rationals. For each $i$, when both $f_i(2i),f_i(2i+1)$ have converged, enumerate only the argument of the smaller value, breaking ties arbitrarily. This gives one c.e. set not reduced by any total $f_i$ to such a cut. For a lower cut reverse the choice. This supplies a short proof for the opening remark if desired. In the chapters the varying object is instead the rational price vector. Use a standard program syntax with effective specialization (compile the constants into the program and output its code). Blank halting is c.e.-complete; for the second template send an arbitrary recursive $\forall i\exists j$ question to the search program on input $i$. The resulting totality test is itself $\forall i\exists s$ by bounded simulation. The numbering and all programs are fixed **before** varying $e$.

**17:21–30, timing.** At the leaf both counters are zero under §13.2; the first transition sets both to one. The waiting bit at the leaf itself is not used. After selecting at $t$, the first counter is frozen at $t$, the second has value $2t-u$ at time $u$ from $t$ through $2t$. Selection emits immediately, and the first zero is read *before* the transition out of time $2t$. This also works for $t=1$. A separate state suppresses all future selections. From the saved unary index one can transfer to the tape simulation by unit decrements and fixed-base stack operations. Two stacks and scratch suffice as in §13.2: positive digits for tape symbols including blank, zero for empty, transfer in units, keeping the fixed-base remainder in the finite control. No counter can exceed elapsed time. The sole extra branch reads a local bit in the waiting state. In particular the simulation never needs to recognize a distinguished index $e$ by a test of its size.

* In S₁, for *each* stored index the universal simulation is deterministic. Only a simulated halt can give a bonus and it is strictly later than the negative payment. No ability to decide nonhalting is used.
* In S₂, fix a computable pairing order with effectively finite initial segments. To generate the test at a given pair one may regenerate the entire preceding segment. The machine-to-test routine must terminate even on inputs encoding nonhalting machines; this is exactly the effective source premise, not a simulation waiting for a halt. The clause generator and padding use finite work per test. Left multipliers are emitted in walk order (rightmost first in a written product), with RESET before each literal, and OR-MOVE or OR-FIX after it. Empty clauses and empty conjunctions use the Boolean initial values. Work-bit truth can alter the reward but not future instructions. This makes $u_{t,j}$ independent of which vertex was selected. The count $\ell_{t,j}$ includes multiplicities **after** substitution.
* I checked the precise input needed from §13.1. Substituted signed letters are permutations on the original domain, so a NO estimate on **every** finite model survives. For simultaneous YES realizations, the cross differences divided by $d_i$ are $(m_i+1)(t+1)-j$; reduction modulo $m_i+1$ identifies $j$, then $t$. They are positive, at least $d_i$, and below the period. Earlier offsets are smaller than $d_i$, later ones vanish modulo this period. At the unique active slot the commutator acts by $(g,g)$, since conjugating the inverse layer-zero operation by the reversing swap gives the forward layer-one operation. Cyclic conjugates cover all slots once. The product construction therefore realizes the finitely many YES tests on **all** points; there is no conditioning on special sampled vertices. The finite source premise here is precisely what §2.1 gets by restricting passing edge orbits to the antisymmetric space and repairing once per question, not merely a noncomputable game value.
* Equality of endpoints $u z=v z$ is fixation by $v^{-1}u$; a bit at a neighbor is read by conjugation. Total child colors and default control interpretations keep $p$ and $G$ defined even on bad roots. Use mutually exclusive reward cases on illegal controls too (default idle suffices). A spare bit implements color readers in witnesses; the verifier imposes no extraneous commutation on those readers. The resulting rule list is finite and independent of the input index.

**17:32–40, arbitrary actions.** I checked (17.1) rather than substituting the old reward formula (13.2) literally. If $q_z=\sum_i[h_i z\notin L]$, then $k\mu(L^c)=1-\beta+\int_B q_z\,d\mu$, so the leaf-mass error is at most $\beta$. For $T\nu=k^{-1}p_*(\nu|_{B^c})$, $d_j=T^j(\mu|_L)$, the deficit $\mu-\mu|_L-T\mu$ is nonnegative because at most $k$ good sources land at a given nonleaf, and has mass $k^{-1}\int_B q_z\,d\mu\le\beta$. Iterating gives $\sum d_j\le\mu$ and residual mass $\le\beta/(1-1/k)$. Over all leaf paths of all lengths $j$, charge the first cone defect at time $i$ to $k^{-(j-i)}d_i(B_{j-i})$. This includes paths already omitted by $T$. For cone radius $m$, the family of preimages consists of a register image (or identity), then a word of length at most $m$ in eight signed letters, hence costs at most $r_{\rm reg}9^m\beta$. Summing first over $i$ at fixed $m$ gives $E_0\beta=r_{\rm reg}\beta/(1-9/k)$ in total. No additional factor for possible histories is justified or needed.

On retained paths freeze the actual $h_{c(z_i)}$. Expanding a register update backward across one such step commutes a future suffix of length at most $u-i-1$ past that step after a multiplier of length at most one, starting from the register image; at RESET start from the path vertex. The tested cone therefore suffices through time $u\le j$. The frozen product is bijective and carries the leaf to $z_u$, even though $p$ need not be injective. The increasing clock register first excludes every $S^u z=z$ for $1\le u\le j$ because these are good nonleaves. The unit-update bound then makes all counter zero tests exact by induction, and the accumulator's fixation tests are exactly at the leaf. The new choice uses $D(p^i z)$ **itself**, so this induction does not need $D$ to be transported between times. The absolute reward discrepancy of a discarded path is at most two; the residual costs at most its mass. This gives the claimed $C_0$ even if bad paths merge, cycle, or carry inconsistent control states.

**17:42–46.** With $x=k^{-e},y=k^{-t}$ the two payments have present value $x^2-(x-y)^2$. For $e\ne t$, $|x-y|\ge(1-1/k)\max(x,y)$ and $(1-1/k)^2>1/k$. Thus even the *earliest* possible off-index bonus is insufficient. No selection gives zero; when $e$ does not halt, no reference trajectory pays more than $x^2$. A halt of $e$ instead gives the strictly positive increment $k^{-u_e}$ under uniform selection of $e$. It is not bounded below by a prescribed inverse polynomial or any promised fixed tolerance.

**17:48–58, attack by early filtering.** It would be wrong to define $W$ using just $D(p^e z)$. Use $L$, all $e-1$ earlier zero bits, and the final one bit. If $p^i z$ is good for $0\le i\le e$, invariance of the index and commutation at those very roots give $p^i(gz)=g p^i z$; invariance of $L,D$ then gives closure of membership. No goodness at $g z$ was assumed. Since $p$ has indegree at most $k$ everywhere, each signed boundary has ambient mass at most $\beta\sum_{i=0}^e k^i\le2k^e\beta$. Complete each positive letter's internal arrows arbitrarily on $W$; changed inverse arrows have the same count. A changed test must first use a replaced arrow at a repaired prefix, a permutation of $W$. Union over all occurrences gives $2\ell k^e\beta$ in **ambient** mass without dividing by $\mu(W)$. This also proves the bound when $W$ is empty. Failure costs one unit here, not the two-unit swing of §13. The integrated deficit relative to $\mu(L)x^2$ is therefore at least
\[
 (1-1/k)^2 x^2\mu(L\setminus W)+k^{-u}\mu(W)/2
       -2\ell k^{e-u}\beta\ \ge\ \delta_e\mu(L)-2\beta.
\]
Padding gives the last inequality also for $\ell=0$. Only one fixed nonhalting input is needed; no test for finding which input fails and no error summed over all selected indices is implicit. In fact the unmodified text correctly uses the half-gap version, but S₂ *could* use even the weaker variable-gap S: replace the coefficient $1/2$ of $\mu(W)$ and the corresponding factor in $\delta_e$ by the particular positive $\lambda_{e,j}$. The leakage bound does not change. This observation is not used for the separate signed reward in §13.

**17:60–69.** In the three required upper cases take $d=0$ or $d=\delta_e$. The charged mean is bounded by
\[
 (1-1/k)(x^2-d)+(C_0+2+1-K)\beta.
\]
Here $0\le x^2-d\le1$ pays the leaf-count discrepancy. The penalty is more than sufficient. On full finite trees, each non-top child class maps bijectively to all nonleaves under its designated letter and the complementary sources map to leaves. The product with clock, common action and spare bit makes register updates consistent even at merged parents: the commands are level-dependent, and the work bits for the same common coordinate agree among siblings. Choose $D=1$ at level $e$, zero earlier, freely afterwards. With clock period above depth, all lower levels are legal; the top's total effect tends to zero since rewards and $K$ are bounded. The finite initial YES tests in the total case have the simultaneous realization above. Geometric weights converge in sum, proving the limiting lower bounds, including the nonhalting S₁ equality. In a halting S₁ instance a finite depth eventually beats the target.

One may always take seven increments: enumerate $[B]=1,0$ in that order, within each taking $G=-1,0,2x,1$. The normalized levels run from zero to one, strictly ordered for $0<x\le1/32$ and $K>2$ even when a level is impossible. Their consecutive differences are affine, nonnegative and sum to one. Each threshold predicate is a union of fixed local cases, not a numerical comparison performed by the program. This is essential: clearing the denominator of $x$ by copying Boolean predicates would forfeit fixed dimensions.

### Additional direct chart, not a step of the fixed-dimension proof

**17:71–79.** The direct source needs only the finite-stack simulation above. Each simultaneous unit update can also be split into single-register increment or zero/decrement instructions with finitely many intervening states. Absorbing halt is crucial: it produces a tail of ones rather than one bonus. Now the only commuting letters needed in the transport proof are $S,S^{-1}$; a radius-$u$ ball is bounded by $3^u$ with idle padding. The permitted register starts number $m+2$ including identity and clock. The formulas for state at the parent, $V(pz)=h_c SV(z)$ and $R_i(pz)=h_c S^{\Delta_i}R_i(z)$ are all endpoint equalities. The case of no registers and a single instruction is legal.

**17:81–89.** For $k=4$, $E_0=4(m+2)$. The charged coefficient including the leaf discrepancy is at most $8(m+2)+(4/3)(1+z)<K$. If the first halt is at zero, $z=1$ and the bound remains valid. If there is no halt, the entire reference reward vanishes. At tree depth $N$, the mean of $G-K[B]$ is
\[
 \frac{\sum_{i=j}^{N}4^{N-i}-K}{\sum_{i=0}^{N}4^{N-i}},
\]
where the numerator's sum is empty for a nonhalt or $j>N$. The top fails the index rule and all lower nodes pass. The expression tends to $z$; its deficit is at most $(K+1)4^{-N}$. Therefore $P_0-\alpha K/(K+1)-R_J=\alpha z/(K+1)$ by V. This is positive exactly at halting with no uniform gap. Bounded simulation recovers $z$ to prescribed absolute error, and no hard noncomputable real is being smuggled into a threshold.

**17:91–93.** For the ranked chart the guard makes each candidate path finite and each branch index single-use. Unvisited branches may take arbitrary values; along the path an incorrect test, even if the fictitious execution later halts, sets a permanent failure bit. The valid rotations have raw exponential mean $1/4$ at slope one and tilted mean cost one, so §7.4 applies exactly. Invalid rotations have mean $7/32$; the lower rate bound in the NO case is $1+\log_2(8/7)>1+1/8$ by $8^8>2\cdot7^8$. Thus $17/16$ is strictly between the two sides. I checked the stored `counter_yes.json` and `counter_no.json`: both have the stated instructions and cut; all 360 prices, undoing their indicated rotations, match the formula with the unique valid assignment $(1,0)$ on YES and none on NO.

**Interface check and scope caveat.** I also read `counter_to_risk.py` (SHA-256 `E3F73ED1BC1D8AE4C34C4904B89C6B3587B02103036CE5910976B289E0E12A0C`), `check_counter.py`, and the linked expansion in `value_embedding.py` (SHA-256 `58D4451BEFEBB6E55DF93EE42494CB51ACC6C0A8C646E1F2473CE60A41F5CE5C`). The indexed words use $v^{-1}u$ in rightmost-first composition and $t^{-1}gt$ for a successor color. The apparently reversed Boolean equality at line 117 detects failure of $[c=u]=[h_u z\notin L]$. A zero-bit program counter is uniquely zero; an illegal code is failed, defaults to no reward and leaves the child index total. Halt and sink self-loop. The three register update indices correspond to $-1,0,1$ in order. The score expansion enumerates bits in the same lexicographic order as `Score.evaluate`. The ranked path generator correctly keeps the invalidity bit and never decrements below zero.

The mathematical expansion is finite in the unbounded arithmetic model. Distinguish that from a literally runnable **dense** unrestricted Python output. Even the one-instruction zero-register case has at least 20 distinct fix words (leaf, two index bits, $V$, four leaf neighbors, eight commutations and four clock updates), hence $q\ge2^{65}$. The integer $(10^5q^4)^{64q}$ alone then needs more than $2^{79}$ bits, and a $q$-tuple exceeds a standard 64-bit CPython length. This limitation is stronger than slow execution. Treat `expand_risk` / `expand_V` at these sizes as formal enumerations, the indexed program and literal word tests as the runnable unrestricted interface, and the ranked examples as the actually materialized tables. This does not affect computability in the mathematical reduction or the self-contained strict result.

## 2. Outer table and posterior inequalities

**18:1–9, quantifiers.** Fix $D,r$ in the displayed ranges. For each of S₁ and S₂ the printed tables may grow in **bit length**, not in their dimension triple. The statement does not put a single decision problem on one constant table and one constant cut. It also does not assert that arbitrarily prescribed small dimensions suffice. In the weighted version of §14, choose the *same* integer polynomial bound $K$ with a unit mismatch cost per bit, not $\lambda_b$ there. For a scalar inner type, write $b_i$ for its active guess minimum and $l_i$ for the Gibbs entropy expression. Separating a largest atom gives $l_i\le b_i/2+1$, and $l_i\le\min(b_i,H)$. If $b_i\le H$, an incorrect passive choice loses at least $H/2-2$ relative to $l_i$; if $b_i>H$, an incorrect active choice loses at least $H/2-1$ relative to $l_i-\alpha\lambda_b$. Both exceed $2B$. Thus even an arbitrarily small or zero weight can be handled, and the main mode can be compared at the cost of a single disagreement. The actual count being estimated is $n^{-1}E\sum_{i,b}\lambda_b\chi_{ib}$ in the core. The fixed-mode upper certificate of §14.1 still applies: the mode mismatch at fixed datum does not vary with posterior, and the marker check is unchanged. Its true affine relation failing on at least three roles costs at least $3/q$ combined raw/signal discrepancies, leaving at least $1/q$ after the two possible $-1/q$ center terms. The true center hypotheses are satisfied by §16.4, not imposed on the converse.

**18:11–29, feasibility.** With $k=\log q$ now, $1<Z_s<2$, $0<lk-\log Z_s<B$ by the signal weights. The aggregate inner Gibbs constant is
\[
 C_Y=(d+1)H+\log Z_s,
 \quad C+C_Y=P_0=B+lk+(d+1)H.
\]
It is $P_0$, not either term separately, which must be rational. For fixed data the least $h$ meeting the lower inequalities in (18.1) is at most affine in $s_0$ plus one; increasing $s_0$ terminates. In particular neither $\alpha$ nor the weights enter this search. The outer zero fraction is $(2^{s_0}-1)/(2^{h+s_0}-1)\in(0,2^{-h})$, the uniform exponential mean is exactly $2^{-h}$ and the tilted cost is $(h+s_0)(1-p_0)2^{-s_0}<1$. Its reduced denominator does not depend on $e$. Since $P_0-1\le P_c\le P_0$, (18.1) gives
\[
 D\max(h+s_0+J_0,h+P_0)\le h+P_c-r,\qquad h+P_c-(J_0+1)>r .
\]
The maximum entry fits and the divisor is positive. To get a zero in each row, use active outer, all inner active, exact guesses in the cyclic zero sets and a main support action not charging that main letter (support size at least two). All translations relabel questions/answers: independently translating a base and marker merely changes the permitted intercept, and guess buffers use differences. Positive-height prices stay positive. No new zero is created by varying $x$.

**18:31–44.** Start with any law on full words and any raw upper vector, not necessarily a fiber uniform law, a Gibbs law, or a channel optimum. Only the conditional kernels on its support matter. Extend all masks arbitrarily and deterministically elsewhere. The outer bit is **active** when $b_o\le h$; the inner bits are **passive** when their active minima exceed $H$. These are computed from the kernel given all of $X$, without conditioning on the chosen question or any individual raw mask. Hence $0\le b\le a\le1$; the sign of $s$ is not yet known. The target of extraction here is $v_{\le n}$, not $v_n$.

**18:46–54, branch order.** Let $\nu$ be a main posterior, $Q$ a fixed question at the site, $\gamma$ a fixed decoder mode. Holding $\gamma$ fixed, the main minimum is $g^\gamma_Q(\nu_i)$ because the guess actions are separate decisions. Permit the guesses to learn the whole $x$ for a *lower* bound. Insert this same scalar main minimum in the integral over $x\sim\nu$. At a type $x$, inner prices are at least
\[
 d_Y+C_Y-\alpha z_i+2B[\gamma\ne\chi_i(x)].
\]
Thus the sum with the main minimum dominates $d_Y+C_Y-\alpha z_i+g^{\chi_i(x)}_Q(\nu_i)$, since every fixed-mode main Bayes price is in $[0,2B]$. This comparison concerns the main **Bayes value**, not the larger entrywise bound $2qB$. It does not presume that the decoder sees $x$. It is legitimate to minimize over $\gamma$ *after* the integrals since the bound is independent of $\gamma$.

Separating the optimal cyclic zero set gives $h-l_o\ge (1-b_o/(h+s_0))h-1$; also $b_o\ge l_o$ and $l_o\le h$. On an active type the Gibbs bound gives the active inequality using $P_c-C+\alpha(t-z_i)=C_Y-\alpha z_i$. A passive choice wastes at least $H_0$ since $h-l_o\ge s_0/2-1\ge 2B+1+H_0$ and $d_Y\le0$. On an inactive type $\mathcal L=l_o+P_c+J$, and $l_o+J\le h$. For the active choice the outer guess **alone** gives
\[
 b_o-l_o\ \ge\ \tfrac12(s_0/2-1)+\tfrac12(h-l_o)
      =2H_0-1/2+2J\ \ge\ P_c+H_0+J .
\]
These statements include the tie $b_o=h$. For this last inequality one need not use the inner-mode estimate; all other costs are nonnegative.

**18:56–68, (18.4).** The two integrated branch lower bounds have the *same* integral of $\mathcal L$ and respectively the addenda $H_0(1-\bar\theta_i), H_0\bar\theta_i$. Taking the minimum here yields the minority penalty. Taking the minimum first at each $x$ would erase it (the finite control below detects this error). A mixed decoder cannot beat the minimum for this posterior and fixed question. For an ensemble of barycenter the original law of $X$, lift by the same conditional law of $(Y,U)$; the ensemble mean is the entire original law. Every choice of question at each coordinate of each posterior is admissible by (1.3). With $\Gamma_1$ the first item of $\Gamma$,
\[
 E\sum_i(l_{o,i}+d_{Y,i})
 =H(Y,U\mid X)+\Gamma_1+nh-n\log(M^+/M_0).
\]
The remaining non-price terms from $\mathcal L$ add $nP_c+\Gamma-\Gamma_1+n\alpha(ta-b)$. Substitution in (18.2) gives (18.4), including its **positive** $\Gamma$ on the left. This would fail if a different lift were chosen for each posterior or if the unsplit main marginal were replaced by point masses. The question choices can vary across the full query string; no common operational branch has been fixed.

**18:70–77, (18.5).** Given $R$, $S_i(R)$ is fixed before the two signal/tag histories. Ordinary signals coupled with disjoint errors have correlation bound $1/3$ by the two error probabilities at most $1/4$; exceptional and inactive steps are independent. For ordinary active tags reserve $p_jp'_k/2$ off-diagonal. The remaining row-plus-column at one symbol is at most $5/16$ versus total at least $1/2$, so the residual can avoid the diagonal. For standardized scalar functions the independent diagonal contribution to squared difference is at most $2\sum p_jp'_j(f_j^2+g_j^2)\le1$; the reserved portion leaves at least $1/2$ expected squared difference. Reversing the sign of one function gives the two-sided $3/4$ correlation bound. Joint-past increments have the right own-history conditional laws, so cross times vanish, and equal times sum by Cauchy–Schwarz. This proves the bound for **whole** histories conditional on $R$.

For the minority $m_i$ of the outer bit given $R$, $p_i^{\rm diff}\ge2(1-3/4)m_i(1-m_i)\ge m_i/4$. With the equal two-role mixture, the minority penalty is $H_0p_i^{\rm diff}/2$ in expectation. The pair lower charge is independent of $\chi$, at least $B$ times tag disagreement plus the sum of signal half-disagreement prices; use zero at identical letters. Its distance from $C$ is at most $2B$. Replacing the bit by its raw majority therefore loses at most $2B m_i$. Since $H_0/2-8B\ge1$, one full $p_i^{\rm diff}$ survives. At active positions the chain-rule constants are exactly $\log T-B+\log Z_s+C=\log T+lk$; at inactive positions subtract the actual scalar entropies from their capacities. The remaining raw deficit is $3nk-H(R)$. These are precisely the terms in (18.5). Ordinary active slacks are averages of divergences, exceptional active slacks are at least one (signal $a_\ell/8-\log q$, tag $(\log T)/8-1/2-B$), and every remaining term is nonnegative. This proves $s\ge0$, $\Gamma\le ns$, and $E\sum_i|\theta_i-S_i|\le4ns$.

## 3. Rounding, exceptions, and simultaneous extraction

**18:79–91.** Fix the deterministic set $S$ once per original law, for all probe directions. If $x_i=\Pr(S_i(R)=1)$ then
\[
 \left|p-\sum_i\min(x_i,1-x_i)\right|\le4ns .
\]
Do not yet assert $p=O(ns)$. On active histories at a signal step the two conditional modes coincide unless exceptional. Their disagreement probability is at least $(1-3/4)(1-\max p_j)$ for the conditional distribution of these modes given raw, by summing the indicator covariance bounds. Freezing to its most frequent symbol therefore costs at most $4ns$ changes summed in one role. On $S$ where the history is inactive, deterministically extend the centers and charge all $l+1$ scalar tests; the expected such position count is at most $p+4ns$.

The first-side ordinary divergences are at most $2ns$ in total. A signal violation with unchanged mode costs TV at least $\omega/2$ from its prescribed noise, a tag violation TV at least $1/(2q)$ from uniform. Pinsker in bits contributes $4ns/\omega^2$ and $4q^2ns$ respectively. Exceptional active steps cost at most $ns$ in each group and mode changes at most $4ns$. The raw entropy deficit works on **all $3n$ slots** and gives at most $32q^2ns/\tau^2$ own-history violations. Thus a bound for either discarded positions on $S$ or exceptional slots anywhere is
\[
 q\left[(32q^2/\tau^2+6+4/\omega^2+4q^2)ns+(l+1)(p+4ns)\right]
 \ \le\ 2\Omega(ns+p)=:W_0.
\]
The initial $q$ is the union over roles. This covers any raw slots later read from outside $S$; not testing them would invalidate the subsequent full-dimensional use of Lemma D.

**Hypotheses of §15 at 18:91,102,110.** The raw law is arbitrary, but the raw experiment of §14.4 runs unaltered, with fresh primary lists and prescribed one-role conditional laws. The residual matrix after spending the primary weight has entries between $7/(8q)$ and $9/(8q)$. Subtracting the stated common-symbol weights (at most $5/(8q)$ each) leaves a nonnegative matrix with every line sum $1/2$, which permits the Latin decomposition. On an ordinary slot the posterior chance of the residual branch given the joint past and a single role's next symbol is at most $\tau(9/8)/(1-\tau/8)\le2\tau$. The future of that role adds no information by iterating the own-history marginal rule, even for the changed signal/tag coupling outside $S$. Exceptional slots set $\tilde z=z$, **not** an empirical Latin flag.

Here are my checks of the dimension-independent part of D; the lemma must control both predictor error and exception probability at the chosen read slot.

* On an ordinary all-Latin request, (15.1) follows from the uniform distinct-pair identity, relative marginal deviations at most $\tau/8$, and residual marginals at most $9/8$ uniform. Thus the absolute conditional correlation is at most $(1+\tau)/(q-1)+5\tau<1/2$; at exceptions it is zero. The history argument above works even with all roles in the filtration. For the rarer-event estimate, if $Ef^2=1$ on an ordinary slot, $f\in[0,\sqrt{2q}]$. Taylor bounding $f^2\ln f-(f^2-1)/2$ at 1 by its upper second derivative $2+\ln(2q)$ gives $1-E f^{2-\xi}\le4q\xi\operatorname{Var}f$. Thus the squared $L^{2-\xi}$ norm dominates $(E f)^2+\operatorname{Var}f/2$. Cauchy–Schwarz and the correlation bound give the two-role norm inequality. Independence suffices at exceptions. Backward iteration is legitimate because each marginal norm depends only on that role's history.
* For collision probability at most the non-Latin probability $b_D$, the pointwise estimate in §15.2 at a third-role exception reduces to $0\le\|A+A'\|^2/4$. At ordinary steps the same upper bound on the inner product follows by a squared difference. Subtracting it with coefficient $1/(q-1)$ gives the positive bad-history energy and array-variance terms of (15.3). Per-step errors sum against martingale energy, not the number of slots. In the independent-uniform coupling the squared losses from bad histories, changed argument and array averaging sum to at most $Z+(\tau/2)(1+\tau)+Z$ before the factor three, below $8Z$ afterwards. Centering the approximating arrays cannot increase unconditional squared error. The rectangle argument in §5.1 needs only the independent uniforms and the independent kernel seed at that stage: crossing block-edge differences of the additive approximation are independent; a nonzero alternating categorical sum costs at least one in squared norm. Its $272e_0$ product bound gives the $1501e_0$ predictor bound. The output masses ensure surjectivity, hence a permutation. The selected mean array has squared norm at least $1/4$, so its vanishing on own bad histories charges their probability at most $4Z$ by variance.
* For $u=$ predictor error plus own bad-history probability, the two-role exceptional intersections are at most $u^{1+1/(64q-1)}$. An ordinary pure switch can give negative contribution only together with a predictor error and costs at most $2q\tau u$ by the full-role bound. One predictor error on a Latin list destroys Latinity; when role one alone has a bad history, the independent draws in roles two and three coincide with probability at least $1/(2q)$ before charging their prediction failures. The latter case is needed when **all** prediction errors occur on bad histories. The stated combination gives $u/(8q)-(2q+1)\tau u-3u^{1+1/(64q-1)}\ge u/(16q)$ in the small case. In the large case $E\phi\ge b_0/2$ and switch cost at most $\tau$ suffice with $u=1$. Thus the same slots, symbol permutations and one-role $u$ work for every request; neither conditioning on $S_i(R)=1$ in this lemma nor shrinking the raw dimension would be warranted.

**18:93–100.** At fixed posterior, $|g_i^{\chi_i(x)}-C|\le2B$. Averaging makes the replacement cost at most $2Bp$. The bits $\chi_i$ are not replaced. For signals on $S$ use the Gibbs bound with centers deterministic given raw; elsewhere use maximum entropy. Writing $m_i^\nu=\min(\bar\theta_i,1-\bar\theta_i)$, the resulting inequality before the probe expansion is
\[
 E_\nu\sum_{i\in S} E_{x\sim\nu}(g_i^{\chi_i(x)}-B)
 -\sum_{i\in S,\ell}a_\ell\Pr(A_{\ell i}\ne C_{\ell i}(R))
 +H_0 E_\nu\sum_{i=1}^n m_i^\nu\ \le\ ns+2Bp .
\]
The $C_s$ cancellation here uses $|S|$, not an approximate count of active histories. Discarding the nonnegative $\Gamma$ does not remove the penalty at **any** site.

On nondiscarded sites the distinct tags make the role posterior charge the exact main height for each mode. Scaling by $q/A$ converts a row with $N_e$ wrong roles to $w_\ell(qV-N_e+1-(1-\tilde z_{r(\ell),i}))$. For Latin and pure centers, $qV-N_e+1$ equals zero and one respectively on ordinary steps. For a nonprototype grid tuple $V\ge0$ before noise and $V\ge-1/q$ after it, so the conditional expectation is at least $1-2q\omega\ge1/2$. Extend this calculation to the whole sample, not conditioned on surviving any later step. For a discarded site the missing height and bounded extension cost at most $10q(B+1)$; for violating signal steps the total extra loss is at most $3q S_aW_0$, even charging all signals at a discarded site. The bounds $q(ns+2Bp)/A$ and these two charges fit $M^{1/2}W_0$, since already $10q(B+1)+3q S_a+q+2qB<M^{1/2}$. This recovers exactly the restricted (14.6) and the full penalty.

**18:102–106, mask charge.** For the first two all-Latin roles the conditional-history correlation bound for the *whole raw words* gives disagreement of the $S_i$ bits at least $2(1-1/2)x_i(1-x_i)\ge\min(x_i,1-x_i)/2$. The two changes back to actual outer bits cost at most $8ns$. The previous comparison to $p$ costs $2ns$ after halving. A differing pair forces $m_i^\nu\ge1/q$, because the posterior averages all $q$ roles. Thus the scaled penalty is at least $(H_0/A)(p/2-10ns)$ including discarded positions and those outside $S$. No positive lower bound on $a$ or $|S|/n$ was used. Dropping this penalty before the all-Latin estimate would leave an uncontrolled term proportional to $p$.

**18:108–110, off-mask loads.** For each row on $S$ apply D to its frozen center as a function of the full raw word. Subtracting the complement of its chosen read bit leaves exactly
\[
 \sum_{r,i}(1_{i\in S}T_r-L_{ri})\tilde z_{ri}.
\]
The two load vectors have equal total weight, so the sum of absolute coefficient differences is $2P$. In particular at all-Latin the **requested** expression is zero, the switch loss at most $2\tau P$. At descending layer $w$, the remaining target at a wrong slot is $\le w-1$ (zero off $S$), and at a correct slot $\le2w-1$. Thus a wrong multiplicity $j$ costs excess at least $j$, a correct multiplicity $j\ge2$ at least $j-1$. Each field has precisely $|S|$ rows. Reassigning extras to omissions costs at most the current positive excess and increases the next positive excess by a factor at most $1+w$. This proves the $lGP$ move bound, including off-mask reads. Three deficit-only requests work on all slots. After repair every desired mask on $S$ can be extended, and every field is a permutation of $S$. No need to rerun D or change the original loads in (16.1).

**18:110–117, hostile marker and mode choices.** In (16.3) the exceptional count can use $U_*=qE_*+lGP+W_0$. Ordinary readings, outside those failures, supply the true effective flags: one possible error preserves a pure or Latin flag. A nondefective marker relation fits at least $q-2$ symbols; two one-role errors leave at least $q-4$ correct observed pairs. A different accepted slope would have to agree on at least $q-6>q/2+1$ roles, impossible even allowing the duplicate in a near-Latin list. At all-pure flags no mismatch may be charged. At all-Latin, it is enough that the first raw base stay Latin to expose the mismatch; its switch has conditional probability at most $2\tau$ even given the role's entire word and thus its $\chi_i$. Outside $U_*$, defective sites have no adverse cross term for a one-column or all-Latin request unless a relevant read switches. Their secondary loss is bounded by $2Ka_{\rm read}\tau m_*$, where $a_{\rm read}=2(l+3)$ (not the density $a$).

For positive detection of a defective site, presample independent primary Latin lists **without conditioning on their use**. With matching slots but incompatible maps the no-error primary test charges $K$. With two different slots the relative permutation is uniform before subtractions; at most $Jq(1+q(q-1)/2)$ permutations are within two errors of some allowed map, less than $q!/8$. Subtract $U_*$ failures, residual primary departures at most $a_{\rm read}\tau$ per site, ordinary signal errors at most $lq\omega$ per site, and exceptional slots at relevant reads at most $a_{\rm read}W_0$ in total since each repaired field is bijective. This leaves the positive $K(m_*/2-U_*-a_{\rm read}W_0)$ contribution. On the remainder the preceding one-column reasoning bounds losses; $8K$ in the third line of (16.3) covers the additional subtractions. In (16.2), combine the matrices **first**. A nonzero row has absolute sum at most $2K$ and each product changes with probability at most $2\tau$. Zero rows cost nothing. This is why there is no additive $\tau|S|$ term.

## 4. Constants, information rates, and the exact language

**18:112–127, coefficient check.** Use $W'=W_0+10H_0ns/A$. At all-Latin the additional left term is $h_p=H_0p/(2A)$, **not multiplied by $\eta$**. The negative allowance added to $W'$ covers the entire remaining penalty correction. The other masks can discard the penalty. Before taking the row-count factor, $M^{1/2}+4+q S_a+20K(1+q+lG+a_{\rm read})<M/8$ by the product defining $M$; this leaves room for either the three deficit requests or the factor eight for two integer matrices. To see the latter, complement both other columns on the request (the cross sum changes sign by permutation of column sums); drop the nonnegative effective squares. For either matrix separately the positive and negative row tests bound the $\ell^1$ norm on each Boolean vector by twice the cross bound. A nonzero integer row contributes at least one with probability at least $1/2$ on a fair bit vector. This recovers the third (16.4) bound on $S$. Taking complements only on **requested** bits avoids assuming a symmetry of the effective masks.

Set $A'=E_*+\eta(m_*+D_*)+h_p/c$, $H^+=A'+P+\eta Z_*$ and $U=W'+3\eta H^+$. The three inequalities give
\[
 A'\le (M/c)U,\qquad P\le M(U+A'),\qquad
 \eta Z_*\le M(U+A'+P)
\]
because $c<1/2$ and $\eta=\tau$. The total coefficient of $U$ is at most $(1+M)^2M/c+M(2+M)\le10M^3/c$. Here $30M^3\eta/c=30/(10^4 M)<1/2$. In the resulting $20M^3W'/c$ the coefficient of $p$ is $40M^3\Omega/c$, at most half of $H_0/(2Ac)$, itself at least one. This proves
\[
 p\le H^+\le (40M^3/c)(2\Omega+10H_0/A)ns,\quad
 W'\le(2\Omega(1+K')+10H_0/A)ns.
\]
For $S=\varnothing$ there are no fields, no need to invoke a zero-dimensional lemma or a model of size zero, and the unrestricted minority penalty proves the all-Latin inequality directly. The bounds still hold at $s=0$.

**18:129–139, why the coefficient $C_X$ suffices.** Write $Y_*=M(W'+H^+)/\eta$. Then $m_*,D_*,Z_*\le Y_*$. The bound (16.5) and its sign-reversed request bound $E F(\tilde z_1)\le Y_*$ for each mask, even though the effective squares in the two experiments can differ. A false positive on a nondefective site is exposed by a fair first-column request with probability at least $1/2-2\tau\ge1/3$, giving at most $3Y_*$ in total. In a zero combined row, the largest nonzero power cannot be canceled by smaller distinct powers with entries in $\{0,\pm1\}$. The three individual color row sums applied to the all-ones vector bound each word's false negatives on fixed points by $3Z_*$. For $u=vw$ the first two columns' product matrix compares $P_{u,1}$ with $P_{v,2}P_{w,1}$ on all but $Z_*$ entries of the permutation; $v=v1$ identifies the two copies up to $Z_*$ more. Bi-invariance of Hamming distance then gives at most $2Z_*$ errors per product relation and $4|w|Z_*$ errors per actual word by inversion and induction on literal prefixes. The empty word is exact. These are **counts** on $S$, not fractions divided by a possibly tiny $|S|/n$.

On a good datum the weighted score discrepancy is bounded by the unweighted bit mismatches since $\lambda_b\in[0,1]$; any defective position or fixed-vector error costs at most one. The total over $S$ is thus at most $(10+4L)Y_*$ beyond $|S|v_{|S|}$ for nonempty $S$. For empty $S$ use zero instead. Replacing by actual $\theta$ costs $p$ and $||S|-na|\le p$, so
\[
 nb\le na v_{\le n}+(10+4L)M(W'+H^+)/\eta+2p.
\]
This is exactly the announced $C_X$. All dependencies go forward: finite predicates and geometry, $M,c,\eta,\Omega$, $J_0,P_0$, $s_0,h$, $K',K'',C_X$, then $\alpha$. Neither $\alpha$, weights, target nor $n$ enter their own prerequisites. Substitution gives (18.6) with $(1-\alpha C_X)s\ge s/2$. No tiny constant has been silently treated as zero.

**18:141–159, density and strictness.** The main deficit is $\le ns+\log M_0(na+4ns)$ from the raw and inactive terms of (18.5), since $E\sum S_i(R)\le na+4ns$. The conditional buffer deficit is $\Gamma_1+E\sum(h-l_o-d_Y)$; on $\theta=0$ its scalar part is at most four times the corresponding second part of $\Gamma$, and on $\theta=1$ at most the log buffer alphabet size. Hence the total is bounded by $n(d_1a+d_2s)$ as stated. No constraint on correlation between different letters or buffers is missing.

Each output vertex of a channel in §8.2 is an upper vector by (1.3). Apply the estimates separately to the conditional input laws at positive-probability outputs, then average; with uniform total input the mean deficit is exactly $I/n$. The mean upper loss is at most $h+P_c-r$. This proves $I/n\ge r$ when $v_{\le n}\le t$, since $a',s'\ge0$. For $v<t$ put $\rho=\min\{\alpha(t-v)/d_1,1/(2d_2)\}>0$. The additional lower term is at least $\rho(d_1a'+d_2s')\ge\rho I/n\ge\rho r$. This is a uniform-in-length strict bound **for the given instance**, even for outputs with $a=0$. One input law suffices on this side of the max–min. The positivity of $r$ is essential.

**18:161–171, reverse direction.** There are finitely many generator actions at a fixed positive size, so $v_n$ is attained. Cycle coloring gives the true fix data and the positional transports of all base columns. Affine marker centers use that datum; the true transports cancel all cross terms and $V$ differences on every posterior and the chosen fixed modes make the mismatch zero. Thus (1.3) implements the vector of §16.4 with the extra fixed outer guess. Under the prescribed noise law the independent outer tilt adds $h$ to entropy deficit plus cost. Each passive inner bit adds $H-\alpha\lambda_b$, each active bit $H$, and the tuning contribution cancels the $\log Z_s$ term. Consequently the full entropy deficit per letter is $h+P_0-\alpha v_n-d_A$, with $d_A\le J_0+1$. The additive shift output has conditional entropy the noise entropy under **any** prior; translated implementation uses only the shift and the questions. Expected cost is bounded by the mean of the prescribed vector. Mixing with passive by an input-independent disclosed coin of weight $r/(h+P_c-d_A)\in(0,1)$ gives the exact budget for the **upper bound** and information at most
\[
 r+\frac{r\alpha(t-v_n)}{h+P_c-d_A}.
\]
If necessary use the actual strategy vector below the bound and then a vertex decomposition depending only on the disclosed output; data processing cannot increase information. Nothing random is being granted to the operational encoder. The bridge (8.2) uses exact-budget type rounding at fixed block length (the smallest-cost fractional remainder cells suffice by exchange), then a deterministic type cover. Its infimum formula needs neither monotonicity of $v_n$ nor a computable good block. A single score above $t$ gives strict improvement; at $v=t$ the denominator is uniformly positive along an approximating sequence. This proves the three signs, not equality of the rates and test scores by a fixed universal affine law in this outer construction.

**18:173.** S₁ sends halt to $R_J<r$ and nonhalt to equality. S₂ sends totality to equality and failure of totality to $R_J>r$. Thus strict and its complement are respectively $\Sigma^0_1$- and $\Pi^0_1$-complete, weak lower-side and equality $\Pi^0_2$-complete, their complements $\Sigma^0_2$-complete. For membership the finite rational LP and integral comparison $K_n^b<2^{np}$ for $r=p/b$ suffice, with $\forall j\,\exists n$ for touching the infimum and the complement of strict conjoined for equality. The strict proof uses no invocation of Theorem W, H, or the premise S: it needs only the local clock rules, elementary code and entropy arguments, and the universal simulator. In particular the tables need not contain a finite cut separating both halting cases strictly.

The normalizer $(h+P_0-r-\alpha t(x))/D$ is a common positive quadratic denominator on the stated domain. Active raw entries are constant apart from sums of affine bit prices; passive is at most quadratic. Every question and answer list is fixed. For the common dimensions take multiples separately in the three coordinates and uniformly duplicate inputs, questions and action columns. A section restricts a lifted code, projecting its actions; conversely apply the old encoder after input projection and the old decoder after question projection with action representatives. This proves equality even at finite label counts, and permutations of identical input copies together with lifted old symmetries give transitivity. The zero pattern is fixed **within each template**. For the strict result alone no second template is needed.

**18:175–179.** For tables at sup distance at most $\delta$ in excess prices, reuse an $n$-code and append $\lceil n\delta/D\rceil$ exact letters. In one direction the new rate is at most $(DR_{\rm old}+\delta\log m)/(D+\delta)$; reversing proves the stated modulus. This argument survives all three query timings. Rounding **after** row-minimum subtraction preserves zero minima. Removing duplicate vectors separately per question, identifying repeated sets and ordering the survivors are legitimate by projection and sections on each question. There are finitely many such grids for fixed dimension bound and mesh, even without question/action bounds. A finite collection of approximating rational constants exists but has not been effectively computed from the precision. With a fixed positive margin one can hard-code smaller error than that margin. A uniform precision algorithm would contradict the individual instance of §16 for sufficiently large $m$ and interior $D$; at $D=1$ of course there is no such obstruction. No conclusion for fixed positive gap *and* fixed threshold on unrestricted growing alphabets follows. This qualification is appropriate.

## 5. Independent finite controls

The single Python block below uses integers and exact rationals only. It is not evidence by simulation for an undecidable premise or for all block lengths. It checks the two-payment clock against all 512 length-nine windows; the first-selection leak on a two-level 32-ary tree with four fibers (64 leaking leaves despite a constant final bit); seven fixed increments; the separate absorbing-halt clock and ranked moments; mixed-branch inequalities on admissible scalar **envelope values**, including a deliberately invalid order of the minimum; binary-history and minority arithmetic; 8,100 active-set load configurations, of which 6,777 read off the active set; exact large-constant inequalities on one small parameter skeleton; and outer Gibbs normalization and mixture signs. The scalar envelopes are stress inputs to the comparison inequalities, not claims that all chosen entropy values or all independent extreme main prices are jointly realized by a posterior. The wrong-order control violates the required minority bound in 384 of 1,728 comparisons. The selector-leak control isolates the selection rule and the induced walk, not an assertion of a complete accepting verifier action.

```python
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import ceil, isqrt
import sys
if not __debug__ or sys.flags.optimize or not sys.flags.utf8_mode:
    raise SystemExit("Use python -IB -X utf8 with assertions on.")

# Delayed selection; append zeros to the 9-bit waiting window.
k = 32
def discount(t):
    return F(1, k**t)
observed = set()
for bits in product((0, 1), repeat=9):
    picked = 0
    events = []
    a = b = 1
    for u in range(1, 20):
        assert 0 <= min(a,b) <= max(a,b) <= u
        if not picked:
            assert a == b == u
            if u <= len(bits) and bits[u-1]:
                picked = u
                events.append(u)
                b -= 1
            else:
                a += 1
                b += 1
        elif b:
            b -= 1
        elif len(events) == 1:
            events.append(u)
    if not picked:
        assert not any(bits) and not events
        continue
    assert events == [bits.index(1)+1, 2*picked] and a == picked
    observed.add((picked,*events))
assert len(observed) == 9
for picked,*events in sorted(observed):
    y = discount(picked)
    for e in range(1,12):
        x = discount(e)
        pay = 2*x*discount(events[0])-discount(events[1])
        assert pay == x*x-(x-y)**2
        if e != picked:
            assert pay+discount(2*picked+1) < x*x
            assert x*x-pay >= (1-F(1,k))**2*x*x
        else:
            assert pay == x*x < pay+discount(2*picked+1)

# A common-letter leak strictly BEFORE the last waiting bit.
# At depth 2, D(p^2 z) is identical on all leaves but first selection is not.
nodes = {(j,i) for j in range(3) for i in range(k**(2-j))}
leaves = {v for v in nodes if v[0] == 0}
hmap = []
for c in range(k):
    h = {(j,i):(j+1,i//k) for j,i in nodes if j < 2 and i%k == c}
    assert set(h.values()) == nodes-leaves
    h.update(zip(sorted(nodes-set(h)), sorted(leaves)))
    assert set(h.values()) == nodes
    hmap.append(h)
points = set(product(nodes, range(4)))
L0 = set(product(leaves, range(4)))
a = {(v,j):(v, (0,1,3,2)[j]) for v,j in points}
b = {(v,j):(v, (2,3,0,1)[j]) for v,j in points}
def p(x):
    (j,i), f = x
    return hmap[i%k][j,i], f
def bit(x):
    v,f = x
    return v[0] == 2 or (v == (1,0) and f >= 2)
bad = {x for x in points if x[0][0] == 2 or
       any(bit(x) != bit(g[x]) for g in (a,b))}
assert len(bad) == 8 and all(bit(p(p(x))) for x in L0)
W = {x for x in L0 if not bit(p(x)) and bit(p(p(x)))}
lost = {x for x in W if b[x] not in W}
assert len(lost) == 2*k and all(p(x) in bad for x in lost)
def repair(g):
    d = {x:g[x] for x in W if g[x] in W}
    d.update(zip(sorted(W-set(d)), sorted(W-set(d.values()))))
    assert set(d.values()) == W
    return d
def passed(g,j):
    return {x for x in W if g[x] == x and g[j[x]] != j[x]}
old, new = passed(a,b), passed(repair(a),repair(b))
assert 2*len(old) > len(W) >= 2*len(new)
assert len(old^new) == len(lost)
ell, e, u = 4, 2, 7
x = discount(e)
gap = min((1-F(1,k))**2*x*x, discount(u)/2)
score = len(W)*x*x - (len(W)-len(old))*discount(u)
score += (len(L0)-len(W))*(2*x*discount(1)-discount(2))
assert 2*ell*k**e*discount(u) <= 2
assert score <= len(L0)*(x*x-gap)+2*len(bad)

# Seven fixed increments, including the possibly unattained top score.
Ks = ceil(F(2*11*k,k-9)+F(k,k-1)+10)
def levels(x):
    vals = [F(g-Ks*fail+Ks+1, Ks+2)
            for fail in (1,0) for g in (-1,0,2*x,1)]
    assert vals[0] == 0 and vals[-1] == 1
    weights = [v-u for u,v in zip(vals,vals[1:])]
    assert min(weights)>0 and sum(weights)==1
    for j,v in enumerate(vals):
        assert sum(w for i,w in enumerate(weights,1) if i <= j)==v
    return weights
w1,w2 = map(levels, (discount(1),discount(2)))
for e in (1,2,3,15,93):
    x = discount(e)
    assert all((w-b)*(discount(1)-discount(2)) == (a-b)*(x-discount(2))
               for w,a,b in zip(levels(x),w1,w2))
print("selector: 512 histories, earlier leak",len(lost),"fixed increments",len(w1))

# The separate absorbing-halt clock and ranked columns of section 17.4.
for m in (0,1,4):
    regs = m+2
    C = 8*regs+6
    assert 8*regs+F(8,3) < C
    for j in (*range(7),None):
        z = 0 if j is None else F(1,4**j)
        for depth in range(15):
            Z = sum(4**i for i in range(depth+1))
            ones = sum(4**(depth-i) for i in range(depth+1)
                       if j is not None and i >= j)
            gain = F(ones-C,Z)
            assert 0 <= z-gain <= F(C+1,4**depth)
            if depth == 14:
                assert (gain>0) == (j is not None)
assert 8**8 > 2*7**8
for d in (0,1):
    raw = (0,2+2*d,4,4,4,4)
    mass = sum(F(1,2**cost) for cost in raw)
    assert mass/6 == (F(7,32) if d else F(1,4))
    if not d:
        assert sum(F(cost,2**cost) for cost in raw) == mass
qmin = 1 << (2*9**20-1).bit_length()
assert qmin == 2**65 and (64*qmin)*260 > 2**79
print("absorbing clock, ranked moments and minimum formal q",qmin)

# Scalar *envelope* values: the inequalities do not require knowing any
# irrational entropy. H tuning, two bit buffers and an unsplit main price.
B, H, C = 5, 80, 8
P0 = C+3*H
H0, s0, h = 2000,16000,24000
modes = tuple(product((0,1), repeat=2))
cases = ((0,0,0), (h, H, H+1), (h-1,2*H,0), (h+1,H+1,H),
         (h+s0, 0,2*H), (h+s0,2*H,2*H))
def branches(row):
    bo,b1,b2 = row
    lo = min(bo,h,F(bo*h,h+s0)+1)
    active = bo <= h
    bs = (b1,b2)
    inner = tuple(b > H for b in bs)
    li = tuple(min(H,b,F(b,2)+1) for b in bs)
    z = sum(w*j for w,j in zip(weights,inner))
    tuning = H-3
    dy = sum(li)+tuning-3*H
    J = 0 if active else F(h-lo,4)
    base = lo+dy+Pc+J
    base += g[inner]-C+alpha*(target-z) if active else -dy
    options = []
    for mode in modes:
        guess = sum(H-alpha*w if j else b
                    for j,b,w in zip(mode,bs,weights))
        val = bo+tuning+guess+g[mode]
        assert val >= base+H0*(not active)
        options.append(val)
    assert h+Pc >= base+H0*active
    return active,base,options+[h+Pc]
mixed = bad_order = 0
for weight,alpha,target,main in product((F(0), F(1,3), F(1)), (F(1),F(1,64)),
                                         (F(0),F(1)), product((0,2*B),repeat=4)):
    weights = weight, 1-weight
    g = dict(zip(modes,main))
    Pc = P0-alpha*target
    tab = list(map(branches,cases))
    for ta,la,ca in tab[:3]:
        for tb,lb,cb in tab[3:]:
            assert ta and not tb
            # Posterior weights 1/3 and 2/3. Compare before dividing.
            bound = la+2*lb+H0
            assert min(i+2*j for i,j in zip(ca,cb)) >= bound
            bad_order += min(ca)+2*min(cb) < bound
            mixed += 1
assert mixed == 1728 and bad_order > 0
print("mixed bounds",mixed,"fail if branch chosen per hidden word",bad_order)

# Equal binary marginals with possible correlations up to 3/4 and 1/2.
q = 32
for x in range(q+1):
    minority = min(x,q-x)
    for both in range(max(0,2*x-q),x+1):
        cov = both*q-x*x
        var = x*(q-x)
        if 4*abs(cov) <= 3*var:
            assert 8*(x-both) >= minority
        if 2*abs(cov) <= var:
            assert 4*(x-both) >= minority
    # In a uniform Latin experiment let two arbitrary bit functions
    # represent S_i(R) and theta_i(X), with every possible overlap.
    for y in range(q+1):
        for both in range(max(0,x+y-q), min(x,y)+1):
            wrong = x+y-2*both
            pcount = q-y if 2*x>=q else y
            assert minority >= pcount-wrong
            diff = F(2*y*(q-y), q*(q-1))
            assert min(y,q-y) >= diff >= F(pcount-5*wrong,2*q)

# Read slots in three columns, n=3, active positions 0 and 2 only.
# Each layer is a multiset of two reads in all nine slots (order irrelevant).
slots = tuple(range(9))
pairs = tuple(combinations_with_replacement(slots,2))
nr = outside = 0
for reads in product(pairs,pairs,((6,8),(0,2),(6,6),(4,4))):
    loads = [0]*9
    target = [0]*9
    for j,row in enumerate(reads):
        for i in row:
            loads[i] += 1<<j
        for i in (3*j,3*j+2):
            target[i] += 1<<j
    def excess():
        return sum(max(0,L-T) for L,T in zip(loads,target))
    P = excess()
    assert P == sum(sum(max(0,target[i]-loads[i]) for i in range(j,j+3))
                    for j in (0,3,6))
    if any(loads[i] for i in (1,4,7)):
        outside += 1
        assert P > 0
    moves = 0
    for j in (2,1,0):
        w = 1<<j
        old = excess()
        missing = {3*j,3*j+2}
        for i in reads[j]:
            missing.discard(i)
            loads[i] -= w
        assert len(missing) <= old
        moves += len(missing)
        for i in (3*j,3*j+2):
            target[i] -= w
        assert excess() <= (1+w)*old
    assert not any(loads+target)
    assert moves <= 3*2*3*5*P
    nr += 1
assert nr == 4*45**2 and outside == nr-3*21**2
print("masked loads",nr,"including outside reads",outside)

# Entry-scaling and absorption constants on a small parameter skeleton,
# not a materialization of the compiled template or any real entropy.
q,l,d,L = 32,3,7,1
K,G = 1+d+2*(1+2), 2*3*5
A = 256*q*(l+1)
Sa = A*((1<<l)-1)
B = 100*(Sa+K+1)
H = 64*q*(B+1)
P0 = B+l*5+(d+1)*H
J0 = 2*q*B+2*H*(d+1)
M = 10**6*(q+1)**4*(l+1)**4*(K+1)**4*(G+1)**2*(B+1)**2*(L+1)**2
ci = 4*10**8*q**3*(10**5*q**4)**(64*q)
ei = 10**4*M**4*ci  # reciprocal of eta=tau
wi = 100*q*(l+1)
Omega = 10**4*q**3*ei**2*wi**2
assert q*(32*q*q*ei**2+6+4*wi**2+4*q*q+5*(l+1)) <= Omega
mhalf = isqrt(M)
assert mhalf*mhalf == M
assert 10*q*(B+1)+3*q*Sa+q+2*q*B < mhalf
assert 8*(mhalf+4+q*Sa+20*K*(1+q+l*G+2*(l+3))) <= M
assert (M+1)**2*M*ci+M*(2+M) <= 10*M**3*ci
assert 60*M**3*ci < ei
H0 = 160*A*M**3*Omega
s0 = 8*H0
assert H0 >= 4*(P0+B+J0+11) and H0//2-8*B >= 1
assert H0*ci//(2*A) >= 2*40*M**3*Omega*ci
kp = 40*M**3*ci*(2*Omega+10*H0//A)
kpp = 2*Omega*(1+kp)+10*H0//A
CX = (10+4*L)*M*(kp+kpp)*ei+2*kp
CV = 10**4*M**6*Omega*ei*ci
ai = 2*max(CX,CV)
assert ai >= 2*CX > 0 and ai >= 2*CV > 0
for D,r in ((F(1,1000),F(1,7)), (F(999,1000),F(1,10**10))):
    h = max(s0,ceil((J0+s0+P0+r+5)/(1-D)))
    assert (h+s0).bit_length() <= s0
    assert (1-D)*h >= J0+s0+P0+r+5
    assert D*max(h+s0+J0,h+P0) <= h+P0-1-r
    assert h+P0-1-(J0+1) > r
print("absorption checked, alpha denominator bits",ai.bit_length())

# Outer Gibbs counts and the sign of the translated mixture bound.
for s0,h in ((8,8),(8,11),(8,16),(10,29)):
    zero = F(2**s0-1,2**(h+s0)-1)
    N = zero.denominator
    a,b = zero.numerator,N-zero.numerator
    assert a > 0 and b > 0
    assert a*2**(h+s0)+b == N*2**s0
    do = F((h+s0)*b,N*2**s0)
    assert 0 < do < 1
    for target,v in product((F(0),F(1,3),F(1)), repeat=2):
        P0,alpha,r,dA = 9,F(1,257),F(1,31),4+do
        Pc = P0-alpha*target
        coin = r/(h+Pc-dA)
        assert 0 < coin < 1
        assert coin*dA+(1-coin)*(h+Pc)==h+Pc-r
        info = coin*(h+P0-alpha*v-dA)
        assert info-r == coin*alpha*(target-v)
print("PASS: selector, mixed branches, localization, normalization and sign")
```
