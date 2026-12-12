# The value of choosing a duration after an unresolved receipt

## Contract

The immutable target $Y$ is a fair bit. For duration $t$, the row for report $i$ is $k_t(i)=(\Pr(i\mid Y=0,t),\Pr(i\mid Y=1,t))$. Both entries are positive and unequal. Read noise is freshly independent conditional on $Y$ and the chosen duration. The report is delivered only at the end; a duration cannot depend on an outcome not yet received. No result reveals the truth with certainty, and no output is an uninformative erasure. Grades, when present, are part of the delivered report, not visible before selecting that read.

Use two hardware durations $S=2,L=3$. Total elapsed time on **each** path must be at most 5. Thus there are at most two reads; $LL$ is illegal, $SS,SL,LS$ are legal. At each decision, including the start, either side can stop and report 0 or 1 or abstain. Loss is 0 for correct, 1 for incorrect and $1/3$ for abstaining. Both minimize expected energy subject to a common **expected loss** cap. The execution charge is $c_t=1/t+t$ with normalized switching coefficient and constant occupied holding power $\gamma m=1$. Thus $c_S=5/2$, $c_L=10/3$. Charge only executed reads, including their full holding time. The register is released at stopping, not held to the deadline. There is no free evidence in waiting, no preemption and no separate stopping charge.

* Preallocation chooses a word before the first report, possibly by a private lottery. It is allowed to discard its unused suffix after seeing the report. It can condition its answer, abstention and stop/continue decision on everything still available, but cannot replace the booked second duration. A skipped read yields no observation. There is no obligation to read at all.
* Feedback has exactly the same opportunity and clock set. When continuing, it may also choose the second duration using the first report.
* Randomness is independent of truth and read noise. Fixing a complete independent random tape, including future coins, reduces a policy to a deterministic tree. In this finite experiment arbitrary such mixtures give the convex hull of deterministic performances. A loss cap on the mixture need not hold for each seed. Neither side sees future noise.
* The price analysis first grants unrestricted retention to both sides. The witnesses at the named caps need only the same one-bit (binary) or two-bit (graded) continuation message. This makes the unrestricted lower bounds sharp at these fixed capacities too. [MEMORY.md](MEMORY.md) specifies the cut, accounting and smaller-capacity problem.

## Exact common-duration test

For a pair of unnormalized truth masses $v=(v_0,v_1)$, terminal Bayes loss weighted by its probability is
$$
B(v)=\min\{v_1,v_0,(v_0+v_1)/3\}.
$$
Choose the more probable bit when its posterior is at least $2/3$ (ties may abstain), otherwise abstain. After starting at $t$ and observing $i$, set $v_i=k_t(i)/2$, $w_i=v_{i0}+v_{i1}$. For an energy price $\lambda\ge0$ score a policy by $\text{loss}+\lambda\,\text{energy}$. The score of stopping is $B(v_i)$, and of continuing at $u$ is
$$
Q_{iu}=\lambda w_i c_u+\sum_j B(v_i\odot k_u(j)).
$$
Here $\odot$ is componentwise multiplication. For a booked duration $u$ define the **clipped** branch row $b_{iu}=\min(B(v_i),Q_{iu})$ if legal, and $B(v_i)$ otherwise. Clipping gives the comparator all of its stopping rights. Using unconditional masses here avoids accidentally assigning the wrong probabilities to the two histories.

Conditional on the same initial duration, the optimal preallocated and feedback scores, including the first charge, are
$$
A_t=\lambda c_t+\min\left\{\sum_i b_{iS},\sum_i b_{iL}\right\},
\qquad F_t=\lambda c_t+\sum_i\min\{b_{iS},b_{iL}\}.
$$
The difference equals the smaller of the two opposing pressures:
$$
A_t-F_t=\min\left\{\sum_i(b_{iS}-b_{iL})_+,\sum_i(b_{iL}-b_{iS})_+\right\}.
$$
Subtract the pointwise minimum from each candidate sum. This is an exact identity, not a sufficient test. In particular $A_L=F_L$, since after a long first read only a short read can fit. With $B_0=\min(1/3,F_L)$ the **root** score gap is
$$
V_{\rm pre}-V_{\rm fb}=\min\{A_S-F_S,(B_0-F_S)_+\}.
$$
Thus feedback strictly helps at that price iff short-first feedback strictly beats both immediate stopping and long-first, and there are reports in **both** directions of strict clipped preference. Each such report strictly prefers its chosen continuation to stopping. Distinct posteriors alone are not enough. A plan with only one unresolved, continuing history cannot have the conflict. This is what breaks the all-miss-word replay argument for a single erasure with decisive hits.

A score lower bound $V$ at any $\lambda>0$ implies $\mathbb E E\ge (V-p)/\lambda$ under loss cap $p$. We exhibit equality in each example. Costs and risks of different branches are not minimized by an imaginary separate first action for each branch. Likewise the root gap alone is not the cost difference at an arbitrary cap. For full randomized frontiers one takes the lower convex chain in (loss, expected charge), not a convex hull of elapsed times or an average-time deadline.

**Minimality within this contract.** One read, one possible second duration, or a single continuing observation class cannot display the conflict. With one sign bit per report from a *symmetric* binary crossover channel at each duration and a fair prior, the two first outcomes merely swap truth labels. Every clipped branch cost agrees under the swap. The score gap is therefore zero for every price. The finite randomized frontiers are identical: their lower supporting lines of nonnegative price determine the lower convex decreasing boundaries, with horizontal/vertical limits included. The binary example below uses the smallest nontrivial report and timing alphabets, and two opportunities. It breaks sign symmetry; the graded example preserves it. In a sign-symmetric paired alphabet without uninformative symbols, strictly requiring all three first-report responses (stop, short, long) needs at least three sign-pairs, as in the graded experiment. No broader minimality is asserted.

## Binary example: one bit is enough

Each table entry is conditional on truth; columns sum to 1 within each clock.

| Clock, report | $Y=0$ | $Y=1$ |
|---|---:|---:|
| $S,0$ | $5/6$ | $1/4$ |
| $S,1$ | $1/6$ | $3/4$ |
| $L,0$ | $38/45$ | $2/9$ |
| $L,1$ | $7/45$ | $7/9$ |

Flipping a long report 0 to 1 with probability $1/48$ and 1 to 0 with probability $1/24$ simulates a short report. In particular the counterexample does not require two incomparable instruments. After one read, the optimal terminal action is the reported bit. After two, report their common bit on agreement and abstain on disagreement. For example a short 0 gives posterior $\Pr(Y=1)=3/13$; after a further short 1 it becomes $27/47$, inside the abstention interval.

Below, losses are **conditional on the row** and do not yet include the next clock charge. Dashes are forbidden.

| First | Probability | $\Pr(Y=1\mid i)$ | Stop loss | Read $S$ | Read $L$ |
|---|---:|---:|---:|---:|---:|
| $S,0$ | $13/24$ | $3/13$ | $3/13$ | $37/234$ | $53/351$ |
| $S,1$ | $11/24$ | $9/11$ | $2/11$ | $59/396$ | $208/1485$ |
| $L,0$ | $8/15$ | $5/24$ | $5/24$ | $4/27$ | – |
| $L,1$ | $7/15$ | $5/6$ | $1/6$ | $31/216$ | – |

At $\lambda=1/108$, short-first feedback strictly chooses short after 0 and long after 1. The more confident first sign gets the *longer* follow-up here; a universal rule based on “spend more when less certain” would be wrong. At long-first, continuation after 0 is strict; after 1 it ties with stopping. The root certificate is
$$
A_S=A_L=F_L=1/5,\quad F_S=15527/77760,\quad V_{\rm pre}-V_{\rm fb}=5/15552.
$$

Set $p=971/6480$. Feedback uses exactly the indicated two reads. Preallocation uses the **same fixed word $LS$ throughout**. After long 0 it always continues; after long 1 it continues with probability $9/14$ and otherwise reports 1. Equivalently, mix always completing $LS$ (loss $473/3240$, energy $35/6$) and stopping after long 1 (loss $127/810$, energy $14/3$) in proportions $9:5$. The coin can be drawn only at that stopping decision. This does not ask the scheduler to retain a hidden lottery bit.

| At the common cap | Loss | Energy | Mean reads | Mean elapsed time |
|---|---:|---:|---:|---:|
| Preallocated | $971/6480$ | $65/12$ | $11/6$ | $14/3$ |
| Feedback | $971/6480$ | $775/144$ | $2$ | $107/24$ |

Both rows attain their root bounds. The energy saving is $5/144$. The feedback policy actually executes **more** reads on average, not fewer. A retained first sign suffices for either policy when it continues.

## Sign-symmetric graded example: same stop branches

At each slot draw an independent uniform grade high, medium or weak. Report the grade and a sign that flips the truth with the following probabilities. The grade is not visible until completing that slot.

| Clock | High | Medium | Weak |
|---|---:|---:|---:|
| $S$ | $1/16$ | $1/6$ | $3/8$ |
| $L$ | $1/16$ | $1/6$ | $3/10$ |

A further flip with probability $3/16$ on weak long symbols only simulates the short report. The **complete** report always has positive likelihood under both truths and is informative. A grade by itself carries no truth information. Conditionally on a sign, its posterior error is the displayed number. After two reports with respective errors $a,b$, combine by multiplying the two likelihoods. The conditional loss before seeing the second sign but given its grade is
$$
\min\{1/3,a,b,(a+b+ab)/3\}.
$$
For this identity, agreement contributes the lesser of $ab$ and the agreement probability divided by three. Disagreement contributes the least of $(1-a)b,a(1-b)$ and the disagreement probability divided by three. If even agreement is too uncertain, disagreement is too, since the errors are below $1/2$. Otherwise add the agreement error to each possible disagreement contribution. Average over the new grade.

| First grade | Stop loss | Read $S$ | Read $L$ |
|---|---:|---:|---:|
| High, either first clock | $1/16$ | $43/768$ | $43/768$ if legal |
| Medium, either first clock | $1/6$ | $151/1296$ | $151/1296$ if legal |
| Weak after $S$ | $1/3$ | $101/576$ | $59/360$ |
| Weak after $L$ | $3/10$ | $59/360$ | – |

At $\lambda=1/200$, the three grades after $S$ strictly prefer stop, short and long, respectively. These are conditional decisions including the next charge. Their probabilities are $1/3$ each. The opposing pressures are $7/2880$ and $1/720$. Direct substitution gives
$$
A_S=2681/19440,\quad F_S=1327/9720,\quad
A_L=F_L=677/4860,\quad V_{\rm pre}-V_{\rm fb}=1/720.
$$

Take $p_4=1111/9720$. Both policies start short and report the first sign immediately on a high grade. Both continue on medium and weak. Preallocation uses long on both. Feedback uses short on medium and long on weak. On continuation, use the higher-confidence grade's sign when the grades differ; for two medium or two weak reports answer on agreement and abstain on disagreement. This describes the visited terminal decisions of these two policies, not a general voting rule. A weak first sign and a weak second sign here have different error rates, but their conflict is still too close to call. Neither policy changes the truth or is told that its answer is correct.

Both attain loss $(1/16+151/1296+59/360)/3=p_4$ and average $5/3$ reads. The preallocated time is 2 or 5, with mean 4, and the energy is $85/18$. Feedback uses times 2, 4, 5 equiprobably, with mean $11/3$, and energy $40/9$. Both attain the score certificate. This is a strict $5/18$ saving despite the same stopping event. It is about **mean** energy, not a reduced maximum: both have a path costing $35/6$. The change in duration is valuable because after a medium first sign, improving the next weak sign cannot change the optimal decision. After a weak first sign it can reduce the expected loss.

## Which constraints change

The common-risk examples grant both policies the same read opportunities, powered capacity, and pathwise deadline. The comparator can choose a different first duration and stop on a different event; it was not forced to mimic the feedback policy. The full convex chains and their supporting prices are finite computations in [EXACT.json](EXACT.json); the two numerical cap certificates above also have direct Lean proofs. The variable-message experiment in [MEMORY.md](MEMORY.md) changes the allowed information at a named cut. Its energy formula compares policies at **each capacity's own minimum feasible risk**, not along the fixed-risk frontier. No interpolation of either observation channel to other durations is assumed.
