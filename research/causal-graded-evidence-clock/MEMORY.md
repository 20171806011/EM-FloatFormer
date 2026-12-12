# The continuation-message cut

Use the sign-symmetric [graded experiment](PROOF.md). For clarity write $H_0,H_1,M_0,M_1,W_0,W_1$ for the six possible first reports. Here $M$ without a subscript is a **number of messages**, not a number of bits or a physical holding coefficient.

## Exactly what is charged

1. Both sides can stop before reading, or process the first report and stop with their final decision. On the latter path, no continuation message is sent. The final decision is not a new read.
2. **If continuing**, encode the first report into one of at most $M$ symbols. Only then is a second duration selected. The stage, fixed program and already chosen first duration are available. Feedback can use the message to select a legal second duration; preallocation cannot. There is no external transcript, bypass wire, observable wait, terminal access to a previous report, or separately retained choice of second duration made before the cut.
3. After the second read the decoder can use the message, chosen clock and new report. It cannot revisit the first report. The duration carries no independent side information: it is fixed by the message and program, or by the preallocation. Moving this choice before the cut and exposing it as a free separate label would be a different experiment.
4. At a fixed cap, both policies have the same capacity and price law. Varying $M$ restricts a logical interface under a common powered storage charge $\gamma m=1$. For example a three-bit physical register with only $M$ admissible codes can be kept powered until stopping in **every** case. $M=4$ requires exactly two bits of continuation information. This is **not** a peak space theorem: the incoming report buffer, final output, program, clock and transient arithmetic are not counted by $M$. No changing silicon price is inferred from the comparison.
5. The deterministic programs below need no seed memory. For the lower bound even an independent shared random tape can be granted separately to encoder and controller. Conditional on the entire tape the encoder is a function and the rules below apply. It cannot convey new information about the input through a seed-dependent addressing channel. An arbitrary interpolated lottery may require remembering its selected program, which the continuation-message count does not price. The common-cap binary witness randomizes only the stop decision; its booked word is fixed.

## Result

Let $p_4=1111/9720$, $\delta=29/12960$, $\sigma=5/4608$. The two clock classes have the **same minimum attainable loss** for $2\le M\le6$:
$$
p_M=p_4+(4-M)\begin{cases}\delta,&M\le4,\\\sigma,&M\ge4.\end{cases}
$$
Both prescriptions agree at $M=4$. The minimum expected energy **subject to this capacity-dependent loss floor** is
$$
E_{\rm pre}(M)=\frac52+\frac59\max(4,M),\qquad
E_{\rm fb}(M)=E_{\rm pre}(M)-\frac{5(M-2)}{36}.
$$

| Labels $M$ | Minimum loss $p_M$ | Preallocated energy at $p_M$ | Feedback energy at $p_M$ |
|---:|---:|---:|---:|
| 2 | $2309/19440$ | $85/18$ | $85/18$ |
| 3 | $4531/38880$ | $85/18$ | $55/12$ |
| 4 | $1111/9720$ | $85/18$ | $40/9$ |
| 5 | $70429/622080$ | $95/18$ | $175/36$ |
| 6 | $34877/311040$ | $35/6$ | $95/18$ |

Three labels cannot reach $p_4$, even at unlimited energy within the same clock menu and deadline. The table's increase in energy from four to five labels buys stricter risk. **At the fixed cap $p_4$**, four, five and six allowed labels have identical respective optima $85/18$ and $40/9$, by the unrestricted [root dual](PROOF.md) and the four-label witnesses. The one-label case has no duration choice among continuing messages; it is outside the displayed formula. Its finite enumeration is recorded in [EXACT.json](EXACT.json).

## A per-cell lower certificate

Use integer loss units $1/D$ with $D=3110400=6\cdot720^2$; this $D$ is a denominator, not the time deadline. The conditional likelihood count pair for each report, divided by 720, is

| First or second clock | $H_0$ | $H_1$ | $M_0$ | $M_1$ | $W_0$ | $W_1$ |
|---|---|---|---|---|---|---|
| $S$ | (225,15) | (15,225) | (200,40) | (40,200) | (150,90) | (90,150) |
| $L$ | (225,15) | (15,225) | (200,40) | (40,200) | (168,72) | (72,168) |

For counts $(a,b)$ set $\ell(a,b)=\min(3b,3a,a+b)$. After first duration $t$, the cost of stopping on a particular symbol $i$ is $\ell(720a_i,720b_i)$ units, including its probability. For a continuation cell $I$ of first symbols with the same message, pool their counts into $(a,b)=\sum_{i\in I}(a_i,b_i)$. If its second duration is $u$, the optimal terminal loss in units is
$$
L_{tu}(I)=\sum_j\ell(a a'_j,b b'_j),
$$
using counts $(a'_j,b'_j)$ at $u$. The aggregation occurs **before** minimizing a decoder's loss. This is why merely summing per-report optima would overstate what a compressed controller can do.

Take either rent $d\in\{6960,3375\}$ and assign each first symbol a credit, the same for either sign:
$$
c_H=32400,\qquad c_M=60400+d,\qquad c_W=84960+d.
$$
The stopping cost is at least that symbol's credit, with equality precisely for high reports. For every subset $I$ including the empty set, and each legal pair,
$$
\sum_{i\in I} c_i \ \le\ L_{tu}(I)+d .
$$
This is a finite certificate with $2\cdot64\cdot3=384$ checks. Here is its complete equality pattern. A “singleton” refers to either sign; a “same-sign pair” is $\{M_b,W_b\}$.

| Rent | $SS$ tight cells | $SL$ and $LS$ tight cells |
|---|---|---|
| 6960 | Medium singleton | Medium or weak singleton, or same-sign pair |
| 3375 | High or medium singleton | Any singleton |

One can verify the table using only the previous two count rows: for masks 0 through 63, take bit $i$ of the mask in the displayed column order, sum the included columns, and compare the two integers. The sum over all credits is $355520+4d$. Sum the bound over $M$ message cells (unused ones empty), together with the stopping inequalities. This yields $D\,\text{risk}\ge355520+(4-M)d$. Taking the larger of the two bounds gives exactly $p_M$. Before the first read, immediate stopping costs $1/3$, above these floors. A mixture can equal the minimum only when each positive-mass component does, or almost surely for an arbitrary tape.

## Attainment and optimal energy on the exposed floor

At equality all cells must be tight, all $M$ labels must be occupied, and only high reports may stop. For $M=2,3,4$ use the larger rent. Both high reports must stop and all four other reports must continue. There are exactly $4-M$ same-sign pairs and the rest are singletons. Achieve this by pairing medium and weak of **both** signs for $M=2$, only sign 0 for $M=3$, and neither sign for $M=4$. For $M=4,5,6$ use the smaller rent: every occupied cell is a singleton, all four medium and weak reports continue, and exactly $M-4$ high symbols continue. Choose either sign if just one high symbol continues. Where a pair is stored the decoder uses the pooled masses above, not an unrecorded grade.

Every symbol has probability $1/6$. Thus $N=\max(4,M)$ first symbols continue; average read count is $1+N/6$. Starting at $S$ and prebooking $L$ attains the floor. Starting at $S$ and prebooking $S$ cannot attain it, since no tight $SS$ cell contains a weak report. Starting at $L$ forces $S$ and costs $10/3+(N/6)(5/2)$, no less than $5/2+(N/6)(10/3)$ because $N\le6$. This proves the preallocated energy formula.

After a short start, feedback must also send all symbols in a weak-containing cell to the long clock. It can send every other continuation to the short clock. There are exactly $M-2$ such **symbols**: the unpaired medium singletons for $M\le4$, and all nonweak continuing singletons for $M\ge4$. Hence the saving is $(M-2)(10/3-5/2)/6$. Starting long cannot improve it. This comparison holds the label limit, offered reads, deadline, risk, and even the expected number of reads fixed within each row.
