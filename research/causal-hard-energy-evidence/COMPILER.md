# When a hard budget lets one precommit the clocks

## Experiment and accounting

There is one immutable hidden state with a known prior. Each completed read of duration $S=2$ or $L=3$ returns one symbol. Given the state and duration, its law is stationary, does not depend on the slot, and the noise is fresh. No partial report, preview, waiting signal, or outside evidence is available. A grade, if any, is part of the report. The clock cannot depend on its own report. Nothing done here changes the hidden state.

The loss is a fixed finite terminal decision sheet depending only on the state and the reported decision. At every stage including the root, either side may stop and take a terminal decision. **Feedback** can otherwise choose either affordable duration after seeing the available history. **Preallocation** books a word before the first report. It can still decide from all reports whether to stop and what to answer, discarding the unused suffix. It cannot delete an interior letter and jump to a different booked read, nor choose a word after seeing the first result.

At most $H$ reads may be made. All prefixes must meet the same two ceilings: elapsed time at most $D$ and **total executed energy on that path** at most $E$. This is not a cap on mean energy, instantaneous power, or a per-read price. The normalized execution charge is $c(u)=1/u+u$, i.e. switching scale 1 and total active holding power $\gamma m=1$ while reading. A read is charged in full, with no continuation, idle or terminal fee. Program, stage and deterministic finite decision tables are not charged. There is no charge or reward for a leftover budget. Randomization is internal, independent of state and noise; the same ceilings apply for each seed and realized path. We minimize expected terminal loss. Fixing an entire independent random tape makes a deterministic policy, so a mixture cannot beat the deterministic minimum. No seed access provides information about the state. The policies attaining the results are deterministic.

Both sides can retain the reports needed to implement a full-history decision. For each finite horizon one can reserve equal registers to hold the whole timed history at the specified total holding power. This statement is **not** uniform in a fixed small number of storage bits as $H$ grows. The [three-read construction](PHASE.md) specifies one common finite capacity. There is no storage-free use of a clock reading as an extra register.

Write $t=\lfloor D\rfloor$, $e=\lfloor 6E/5\rfloor$. The charges of $S,L$ are $5/2,10/3$, or 3,4 fiscal ticks of size $5/6$. Thus a word with $n$ letters including $b$ longs is legal iff

$$
0\le b\le n\le H,\qquad 2n+b\le t,\qquad 3n+b\le e.
$$

There is no approximation in the flooring. Extra physical reads do not worsen minimum terminal risk if they fit: one can always ignore the reports. A fixed word with optional stopping is therefore no better in risk than completing its entire legal prefix, remembering any earlier decision. Even if an oversize word is allowed to be booked, its maximal legal prefix is common to all histories. Truncating an illegal read and its suffix loses nothing. Positivity of charges makes the full-word budget sufficient to check every prefix.

## The exact compiler test

For a fixed decision sheet write $A\succeq B$ if the terminal Bayes risk after a nonadaptive word $A$ is at most that after $B$ **at every prior**, permitting the optimal decoder in each case. An assertion for all finite sheets is the corresponding universal decision order. We do not require equality of raw report distributions or of incurred energy. Assume $L\succeq S$. An independent degradation of a long report to a short report suffices.

The **canonical word** uses the largest number of reads, then the most long reads among words that long:

$$
N=\min(H,\lfloor t/2\rfloor,\lfloor e/3\rfloor),\qquad
B=\min(N,t-2N,e-3N).
$$

Any order of its $N-B$ shorts and $B$ longs works.

**Theorem.** For a fixed terminal sheet, this canonical word attains feedback's optimum for all priors, horizons, deadlines and energy ceilings **iff**

$$
S^2\succeq L,\qquad S^3\succeq L^2,\qquad S^4\succeq L^3.
$$

The same iff holds with “all finite terminal sheets” on both sides. This tests the specified compiler, **not** the broader assertion that some optimal fixed word always exists. A failed block test alone does not show a strict feedback advantage.

**Proof.** Use unnormalized prior masses $v_y$. At a terminal node the risk is $R_{0,0}(v)=\min_a\sum_y v_y\ell(y,a)$. A read $u$ acts on continuation-risk functions as

$$
(T_u f)(v)=\sum_o f\big((v_y K_u(o\mid y))_y\big).
$$

These maps preserve pointwise inequalities. They commute by independence and finite summation; $R_{n,b}$ after a fixed word is accordingly well-defined, independent of its order. The order of two words extends under a common prefix by positivity. The prefix extension may use a new optimal response at each posterior; it does not change the chosen prefix.

1. At a fixed length, replacing a short by an affordable long cannot worsen risk. If $(n,b)$ is legal and $n<N$, then $(n+1,(b-3)_+)$ is legal. Indeed if $b\ge3$ this transformation saves one time tick and no fiscal ticks; otherwise the new word is all-short and fits by $n+1\le N$. It replaces $j=\min(b,3)$ longs by $j+1$ shorts. For $j=0$ one simply adds an ignorable report. For $j=1,2,3$ the block tests give weak improvement. Iterate, then upgrade to $B$ longs. So the canonical word dominates **every fixed word at every prior**.
2. This comparison holds again for **every residual budget**, not just at the root. Induct on remaining horizon. After either affordable first action, the same residual canonical word is optimal at all possible updated masses by induction; no report-dependent choice of the suffix is needed. The first action plus that suffix is a fixed legal word. Stopping is the empty word. Step 1 dominates all these choices, so it dominates the feedback minimum. Conversely the canonical word itself is permitted. This induction is what rules out a hidden advantage from interleaving reads. A comparison of a few full words at one prior would not suffice.
3. For necessity use the following resource triples. Each stated competitor fits; universal optimality requires the comparison at every prior.

| $H$ | $t$ | $e$ | Canonical | Competitor |
|---:|---:|---:|:---|:---|
| 2 | 4 | 6 | $SS$ | $L$ |
| 3 | 6 | 9 | $SSS$ | $LL$ |
| 4 | 9 | 12 | $SSSS$ | $LLL$ |

This proves the theorem. If there is no separate read cap, the two budgets still bound the horizon. The necessity examples already enforce the displayed horizons by the budgets alone.

**Two reads.** Even without any of the three comparisons, there is no feedback gain with at most two opportunities under $L\succeq S$. After a fixed first action, whether the last read fits is independent of its report. Use a long if affordable, otherwise a short if affordable, otherwise stop. That same continuation is optimal at every posterior. The initial choice can depend on the starting prior. The argument allows all terminal answers and stopping. It need not hold if the two clocks have incomparable channels or report-dependent costs.

## Finite test for symmetric binary experiments

For any fixed word and fair binary reference prior, let $Z$ be the posterior probability of state 1 and $C=\max(Z,1-Z)$ its confidence. Suppose each channel has sign symmetry, so $Z$ and $1-Z$ have the same distribution. This holds for every product of the graded channels used here.

For words $A,B$, form the sorted union of their confidence supports with $1/2$. For each such knot $s$ compare

$$
G_A(s)=\mathbb E_A(C-s)_+\quad\text{and}\quad G_B(s)=\mathbb E_B(C-s)_+ .
$$

**Claim.** $G_A(s)\ge G_B(s)$ at these finitely many knots iff $A\succeq B$ for every finite terminal decision sheet and prior.

For arbitrary nonnegative prior masses $a,b$, put

$$
g(z)=\min_d\{a(1-z)\ell(0,d)+b z\ell(1,d)\}.
$$

At a reference posterior $z$ the reference probability of that report times $2g(z)$ is its optimized contribution at the desired masses. Thus total risk is $2\mathbb E g(Z)=\mathbb E[g(C)+g(1-C)]$. The bracket $\psi(C)$ is symmetric and concave; on $[1/2,1]$ it is nonincreasing. At a knot a minimizing affine decision supports $g$ from above, and its reflected counterpart does the same for $g(1-z)$. In particular at $1/2$ the two slopes may cancel. Taking successive secant slopes of $\psi$ beginning with previous slope zero, each new slope is no larger. Its piecewise-linear interpolant on the finite support therefore equals a constant minus a nonnegative linear combination of $(C-s)_+$; successive slope drops are the coefficients. This proves the desired order without an approximation or an infinite-support argument. Conversely a fair bit, error cost 1 and abstention cost $1-s$ give risk $\mathbb E\min(1-C,1-s)=(1-s)-G(s)$, testing each inequality.

## Applying the compiler to the previous graded calibration

Take three equally likely fresh grades. Their short crossovers are $(1/16,1/6,3/8)$ and long crossovers $(1/16,1/6,3/10)$. A further independent flip of probability $3/16$ on weak long symbols only simulates a short. For an $m$-read report with likelihoods $x/720^m,y/720^m$ and a knot $s=u/v$, the summand of $G(s)$ is exactly

$$
\frac{(v\max(x,y)-u(x+y))_+}{2v\,720^m}.
$$

This gives a short integer check directly from the six symbols per clock. The longer block's denominator has one extra factor 720. The independent rational check also compares **unfolded** posterior laws, retaining both signs.

| Short vs long block | Confidence knots incl. $1/2$ | Signed posterior knots | Negative spreads |
|:---|---:|---:|---:|
| $SS$ vs $L$ | 11 | 21 | 0 |
| $SSS$ vs $LL$ | 24 | 47 | 0 |
| $SSSS$ vs $LLL$ | 45 | 89 | 0 |

Consequently the [earlier graded channel](https://github.com/20171806011/EM-FloatFormer/blob/5b78fb3e37ec5ab71ef520df7840e3e5d57576eb/research/causal-graded-evidence-clock/PROOF.md) never needs clock feedback for the present hard-budget loss objective, at **any finite horizon** and with full retention. This does not apply to that work's asymmetric binary calibration, to the earlier mean-energy objective, or to arbitrary graded channels. The [counterexample](PHASE.md) keeps both physical clocks, their prices, fresh independent grades and the nesting $L\succeq S$.
