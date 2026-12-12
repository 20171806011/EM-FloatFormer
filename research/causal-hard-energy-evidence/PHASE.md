# A sharp three-read separation under pathwise energy

Use the [same two clocks, resource accounting, and stopping rules](COMPILER.md). The hidden bit $Y$ is fair and constant. A correct bit costs 0, a wrong bit 1, and abstention $1/3$. Minimize expected loss, or ask which hard energy ceiling makes a given expected loss attainable. These are not constraints on realized per-leaf loss. Each read returns a **grade and sign** together. The grade is independent of $Y$, newly sampled on each slot. Given the grade, the sign is $Y$ passed through a fresh binary crossover:

| Grade | Probability | Short $S$ | Long $L$ |
|---|---:|---:|---:|
| Strong | $2/3$ | $h=1/16$ | $h=1/16$ |
| Weak | $1/3$ | $w=3/8$ | $q\in[1/16,3/8]$ |

Every complete symbol has strictly positive likelihood under both bits and is informative. No erasure or decisive read is present. Flipping the weak long sign with probability $(w-q)/(1-2q)$ and leaving all else alone gives exactly the short channel. This is a genuinely nested family, even though two short reads need not dominate one long read. For example at $q=3/32$, $G_{SS}(1/2)-G_L(1/2)=-7/288$ in the confidence test.

## Result

With at most three opportunities, the best feedback risk is **strictly lower** than that of every preallocation (including lotteries and optimal stopping) iff

$$
q<\frac{57}{512},\qquad D\ge6,\qquad E\ge\frac{15}{2},\qquad
\left(D<7\ \text{or}\ E<\frac{25}{3}\right).
$$

Equivalently, the noise must be on the strict side of the threshold, $SSS$ must fit and $SSL$ must not. All ties are excluded. Three opportunities are minimal in this nested two-clock model by the two-read argument in [COMPILER.md](COMPILER.md). This is not a claim of minimality for all experiment or resource models. The actual separation requires no external read cap: if $SSS$ fits but $SSL$ does not, four shorts cannot fit either.

At the interior setting $q=3/32,\ D=7,\ E=15/2$:

| Policy | Risk | Maximum energy | Maximum time |
|:---|---:|---:|---:|
| Best fixed: $SSS$ | $649/13824$ | $15/2$ | 6 |
| Other maximal fixed: $LL$ | $1393/27648$ | $20/3$ | 6 |
| Best feedback: $S$, then $SS$ on strong or $L$ on weak | **$311/6912$** | $15/2$ | 6 |
| Fixed $SSL$ at a raised ceiling | $175/5184$ | $25/3$ | 7 |

Thus the gap in loss at the same ceilings is **$1/512$**. At the **common expected loss cap** $311/6912$ and $D=7$, the minimum required pathwise energy ceiling drops from **$25/3$ to $15/2$**, a saving of $5/6$ (10% of the fixed ceiling). Indeed the only possible change in the frontier below $25/3$ is removal of some words in the displayed comparison. With ceiling strictly below $15/2$ there are at most two reads; both classes are bounded below by the $LL$ loss. At $25/3$ the cheaper-in-risk $SSL$ is legal. The same ceilings apply if risk is the maximum expected loss over the two fixed truths: fair-prior risk lower-bounds it, and the attaining rules are sign-symmetric.

This is **not** a pure accuracy improvement. Under the full-word realizations tabulated here, $SSS$ is wrong with probability $289/13824$ and abstains with probability $5/64$; feedback is wrong with probability $77/2304$ and abstains with probability $5/144$. The latter trades some errors for fewer abstentions under the declared loss. Its mean read count is $8/3$, mean elapsed time $17/3$ and mean energy $125/18$; these means are not the resource constraints or their optima.

Both sides can reserve nine bits, three per potential read (one clock label, one grade, one sign), at $\gamma=1/9$ and fixed total holding power 1. The next duration and output are deterministic finite functions of this register and public stage. No past report, chosen clock, elapsed-time history or seed memory is supplied through a separate uncharged register. The lower bounds allow perfect recall; nine bits are an upper bound, **not** a minimum. This is a word-level timing model, not a circuit or an energy measurement.

## Posterior calculation

The posterior probability that the first sign is wrong equals the crossover $x$ indicated by its grade and clock. Both signs give the same continuation losses by symmetry. For unnormalized masses $a,b$ define

$$
B(a,b)=\min(a,b,(a+b)/3).
$$

Choose a most likely bit if its posterior probability is at least $2/3$, otherwise abstain. The conditional Bayes loss of adding a sign of quality $y$ is

$$
P(x,y)=B((1-x)(1-y),xy)+B((1-x)y,x(1-y)).
$$

For two further signs of qualities $y,z$, let $T(x,y,z)$ be the analogous sum over the four agreement patterns with the first sign. For example the second agreeing and the third disagreeing contributes $B((1-x)(1-y)z,xy(1-z))$. This rule is symmetric in the qualities, by averaging the independently generated signs at the fair prior and using sign symmetry. Define

$$
A(x)=\frac{4T(x,h,h)+4T(x,h,w)+T(x,w,w)}9,\qquad
J(x,q)=\frac{2P(x,h)+P(x,q)}3.
$$

These are the risks of the suffixes $SS$ and $L$, without seeing their future grades. At the interior setting the complete conditional rows are:

| First receipt | Probability of grade | Posterior error $x$ | Stop | $A(x)$ | $J(x,q)$ |
|:---|---:|---:|---:|---:|---:|
| $S$, strong | $2/3$ | $1/16$ | $1/16$ | $143/4608$ | $215/4608$ |
| $S$, weak | $1/3$ | $3/8$ | $1/3$ | $121/1536$ | $7/96$ |
| $L$, strong | $2/3$ | $1/16$ | $1/16$ | $143/4608$ | $215/4608$ |
| $L$, weak | $1/3$ | $3/32$ | $3/32$ | $271/6912$ | $533/9216$ |

The last two $A(x)$ entries are **counterfactual at the smaller ceiling**: $LSS$ costs $25/3$. They matter at the next budget, not at $15/2$. Both suffixes strictly improve on stopping in each of the first two rows. Strong does not mean resolved: two further shorts can corroborate or overturn it. Weak instead calls for the single more informative long read. A fixed $SSS$ cannot implement the latter continuation merely by stopping, and a fixed $SL$ cannot generate the third report.

## Proof over the full noise interval

First eliminate all resource cases except the claimed window.

1. If even $SSS$ does not fit, at most two reads fit. The one-remaining-read compiler applies.
2. If $SLL$ fits and the opportunity cap is three, a fixed triple with as many longs as fit dominates all shorter words. To check the feedback issue directly: when $LLL$ fits, use it. When just $SLL$ fits, an initial $S$ leaves $LL$, an initial $L$ leaves $SL$ as the best fixed suffix. In each suffix the two-slot result removes adaptation, and both completed words have the same risk.
3. Suppose $SSL$ fits but $SLL$ does not. After $S$, the best suffix is $SL$ in some order; after $L$, compare $SS$ and $L$. In the latter comparison, $A(x)<J(x,q)$ at **both** reachable posterior errors $x=h,q$. Thus a fixed $SSL$ again suffices. A uniform estimate proving the strict inequality is given just below.
4. If $SSS$ fits and $SSL$ does not, $LL$ necessarily fits (time 6, energy $20/3$). Starting with a long permits only one more read, best chosen long. Starting short leaves the incomparable suffixes $SS$ and $L$. If a second short is chosen, a third short can always be taken and ignored if useless. An intermediate stop cannot add value. The fixed word $SL$ is dominated by $LL$. The only remaining choices are therefore exactly those compared below.

**Uniform bound for case 3 and for a strong first short.** Whenever $h\le x\le q\le w$,

$$
A(x)\le\frac{17}{576}+\frac{47x}{288},\qquad
J(x,q)\ge\frac23\frac{11}{256}+\frac{2x}{9},\qquad
J(x,q)-A(x)\ge\frac{13}{4608}.
$$

For the upper bound, if both extra grades are strong, take majority of the three signs (loss $h^2+2h(1-h)x$); with just one strong follow it; otherwise keep the first. Weight these losses by $4/9,4/9,1/9$. For the lower bound, $P(a,b)\ge P(a,a)=a(a+2)/3$ for $0\le a\le b\le w$: a noisier sign is a degradation, or expand the minima. Hence $P(x,h)\ge P(h,h)=11/256$ and $P(x,q)\ge 2x/3$. Subtract and use $x\ge h$.

**Crossing in case 4.** Put

$$
a=A(h)=143/4608,\quad b=A(w)=121/1536,\quad
m=(2h+q)/3,\quad \theta=57/512.
$$

The constants follow by summing the four likelihood products. For $q\le\theta$, a weak short followed by either long grade always takes the long sign: $P(w,q)=q$ and $P(w,h)=h$, since $q\le\theta<3/13$. So $J(w,q)=m$ and $b-m=(\theta-q)/3$. For $q\ge\theta$ degradation can only increase $J(w,q)$, and then $SS$ is optimal after either short grade. There is no feedback advantage in that region, including the tie.

For $q\le\theta$ the $LL$ decoder follows signs on agreement and abstains on disagreement. Indeed $h\le x,y\le\theta<2/17$ ensures $P(x,y)=(x+y+xy)/3$: even the most unequal sign disagreement stays within the abstention interval. Thus $LL$ has risk $m(m+2)/3$. The short-first feedback candidate costs $(2a+m)/3$ in risk. Compared with $LL$ its advantage is

$$
\frac{m^2+m-143/2304}{3}\ \ge\ \frac5{3456}>0
$$

using $m\ge h$. Compared with $SSS$ it saves $(\theta-q)/9$. The root gap is exactly

$$
V_{\rm pre}-V_{\rm fb}
=\min\left(\frac{\theta-q}{9},\frac{m^2+m-143/2304}{3}\right)
\quad(h\le q\le\theta).
$$

The second term matters: near $q=h$ the best fixed plan is $LL$, **not** $SSS$. This final root comparison prevents a branchwise gain from being mistaken for an overall separation.
