# The reset correlation that changes the cost of forgetting

**Scope.** A two-acquisition decision theorem with deterministic old
memory, a late binary task, an unknown exchangeable pair of faults, and
pointwise expected cost. This is a mathematical extension of the model
at EM-FloatFormer commit d00a2cbae62db103e20afcd52835f290eaeba5bd,
not a test on an instrument. The interval in Section 6 is a continuum
of *sensor laws*, not a confidence interval. All the formulas below are
model statements, not claims about calibrated physical devices.

## 1. Timing, uncertainty and observations

Let $h$ be a finite history. Before any task is revealed, encode $h$ by
a **single deterministic** name. The late task $j$ specifies a bit
$b_j(h)$, an admissible set of sensor laws, an expected cost cap $c$
and an error tolerance. One task per episode is scored. The controller
gets only the name and task, then private randomness independent of
the inputs and noise. It must meet both bounds separately for every
history, task and admissible law. The full-history reference obeys the
same sensing rules, but can report the known bit with zero acquisitions.
Working registers for the task, a finite stage, a receipt and the few
random decisions are not charged as old memory.

At most two calls are allowed. Every call costs one, including a pilot
or erasure. The commands are data D (input $b_j(h)$) and a reference R
(input zero). At step $i$ the sensor returns an erasure on $E$, the input
on $C$, and its complement on $F$. The hidden pair of symbols is drawn
before the episode, not conditioned on commands, coins, query answers or
the truth. Its matrix $q$ is symmetric, nonnegative and normalized;
row and column marginal probabilities are $(e,k,f)$, respectively.
Unless stated otherwise these are known and common to every mode,
$a=k+f=1-e$, $0<e<1$, $k\ge f$, $g=(k-f)/2$. A single D with a fair guess
on erasure has error $1/2-g$. A lone reference contains no information
about the truth.

The following are *joint law parameters*, not receipts for the online
controller:
$$
 A=(q_{EC}-q_{EF})/2,\qquad B=q_{FF}-q_{CF},\qquad
 G=(q_{CC}-q_{CF})/2=g-A+B/2.                         \tag{1}
$$
If separately archived, fully labeled trials with **two commanded
known-zero inputs** expose the ordered pairs directly. They cost two
calls per trial; no pilot pairs of this kind are granted free inside our
two-call episode. An anonymous data receipt alone does not label the
hidden sign. The results take the admissible set as an input. They do
not estimate it, turn a finite histogram into exact probabilities, or
promise that calibration trials share a deployment law.

## 2. Exact reduction of all causal controllers

On a cell containing both truths choose two histories with different
answers. Average these histories equally only for a converse. Let $U$
denote the accuracy advantage over fair guessing. A pointwise bound
implies its pair-average bound. The reverse direction requires a single
achievable policy, not just this average.

**Theorem 1 (signed flow).** A per-law advantage target $v_q$ and cost
cap $c$ are simultaneously feasible on both truths iff the following
15-variable linear constraints have a common solution for all $q$:

* Choose data-first mass $d$ and pilot-first mass $p$ with
  $d,p\ge0$, $d+p\le1$. The remainder skips both calls.
* After D, use second-call masses $0\le l,r\le d$ on loss and display,
  respectively. After R, use $0\le h_E,h_C,h_F\le p$ by first receipt.
  These are branch-selection masses before multiplying by receipt
  probabilities, not conditional frequencies estimated from the trial.
* Signed response masses satisfy
  $|x|\le l,\ |t|\le d-r,\ |y|,|z|,|w|\le r,\ |u_i|\le h_i$.
* For each admissible $q$ require
$$
\begin{aligned}
 L &= d+p+e l+a r+e h_E+k h_C+f h_F \le c,\\
 U_q &= g t + A(x+y+u_E)+G(z+u_C)-\tfrac B2(w+u_F)\ \ge v_q.
\end{aligned}                                                     \tag{2}
$$

There is no hidden-mode index on the decision variables. An infinite
admissible set gives semi-infinite constraints; for a polytope of laws
and a common $v$, only the vertices matter. The reduction has constant
decision dimension regardless of the number of laws or histories.

**Proof.** A randomized binary decision of total mass $m$ has signed
mass $z=P(1)-P(0)$ with $|z|\le m$. Conversely its two output masses are
$(m\pm z)/2$. Group a pure tree or private mixture by first choice and
first receipt. Conditional on each such receipt its total outgoing mass
is the original first-choice mass, since these are dispositions to act
*if* the receipt occurs. Equivalently, the branch kernel is fixed by
the controller, and the sensor's symbol probabilities multiply it only
when computing the score. A stop and the D and R continuation masses
sum to that original mass. An action on a null receipt can be completed
arbitrarily. Past private coins may be integrated into these conditional
kernels: they reveal no new information about the noise once the chosen
commands and receipts are given.

For a first receipt carrying no target sign, a further D against an
unnormalized noise row $(l_0,c_0,f_0)$ contributes
$(c_0-f_0)/2$ times the average response orientation to its two possible
displayed bits. A stop or another uninformative pilot gives zero. This
gives the terms $Ax$ and $A u_E+G u_C-Bu_F/2$ in (2).

For a displayed first datum use the first displayed bit as origin:
positive orientation means keep it. Stop contributes $g$ times the
orientation. A further R separates the three signed contributions
$A,G,-B/2$ on lost, clean and inverted pilots. A further D has
contributions $A$ on loss and $g-A$ on agreement; disagreement is a tie
because $q_{CF}=q_{FC}$. Since $G-B/2=g-A$, a DD branch is represented
by using its agreement orientation for **both** visible R responses.
This representation equates pair score and cost, not transcripts. A
second R on a lost first D or after a pilot can similarly be represented
by a D with zero orientation at the same cost. Average the two first
display branch dispositions equally. Under the pair average the first
displayed values have equal mass $a/2$, and the two possible first
truths are not revealed. Summing gives exactly (2), including the
cost of unnecessary calls. A zero-call guess contributes zero pair
advantage, not the single-D baseline. This covers arbitrary mixtures
with skipped trials and all pilot-first stopping decisions.

Conversely, implement a feasible flow by taking the indicated first
lottery, guessing fairly when skipping. Divide each branch mass by its
first-choice mass when positive. After D loss, ask D with mass $l$ and
use response orientation $x/l$ relative to its display. Guess fairly
on further loss or stopping there. After D display, stop with mass
$d-r$ and orientation $t/(d-r)$ or ask R with mass $r$ and use
$y/r,z/r,w/r$ relative to the first display. After pilot $i$, ask D with
mass $h_i$ and orientation $u_i/h_i$ on its display, otherwise guess
fairly. Zero-mass branches require no division. An orientation $z$ is
realized by keeping the display with probability $(1+z)/2$. Direct
substitution gives (2) for **each truth separately**. No call uses a
value of $q$ learned during the trial. This proves both directions.

### Full two-call budget, no positivity assumption on A or B

At $c=2$ every strategy can be replaced, for its two-truth average, by
one D followed by D on loss and R on display. It need not stop early.
Use three signs $\xi,\eta,\zeta\in[-1,1]$: $\xi$ orients a lone data
display paired with an erasure in either order, while $\eta,\zeta$
orient the data display after clean and flipped pilots. In (2) set
$$
 (\xi,\eta,\zeta)=((x+y+u_E+t)/2,\ z+u_C+t,\ w+u_F+t).
$$
These satisfy the cube bounds. The signs give, pointwise under the
replacement,
$$
 U_q=2A\xi+G\eta-B\zeta/2.                              \tag{3}
$$
For fixed $q$ the best advantage is $2|A|+|G|+|B|/2$. For a compact
admissible set $K$, maximizing the common worst-case advantage in (3)
gives
$$
 V_2(K)=\min_{(A,B)\in\operatorname{conv}\{(A_q,B_q):q\in K\}}
    \left(2|A|+|g-A+B/2|+|B|/2\right).                  \tag{4}
$$
Indeed linear payoffs are unchanged by taking the convex hull for
Nature, and the bilinear minimax theorem swaps the compact convex
players. The controller chooses **one** support sign vector at the
saddle, not the signs of each actual mode. Merely choosing arbitrary
signs at zero coordinates of a minimizing mixture need not work.
The exact feasible cube, not the minimax theorem over real compact
sets, is the part formalized.

As an example outside the positive cone, take $(e,k,f)=(8,21,3)/32$
and off-diagonal entries $(q_{EC},q_{EF},q_{CF})=(0,2,0)/32$ or
$(6,0,2)/32$. In the first law $A=-1/32$, in the second $A=3/32$.
The signs $(3/4,1,-1)$ attain error $13/64$ in both laws. Mixing laws
with probabilities $(3/4,1/4)$ gives the matching bound. Always trusting
the first available data display after an erasure is not generally safe.

### Optional all-budget supporting formula (written)

For any compact $K$ and common score target, (2) also gives the best
advantage at cost cap $1\le c\le2$. Write $[x]_+=\max(0,x)$ and
$W=|A|+|G|+|B|/2$. With $\mu\ge0$ the shadow price per call, the value
is the minimum over $\bar q\in\operatorname{conv}K,\mu\ge0$ of
$$
 \mu c+\max\{0,J_D,J_R\},\qquad
 \begin{aligned}
 J_D&=-\mu+[|A|-e\mu]_++\max(g,W-a\mu),\\
 J_R&=-\mu+[|A|-e\mu]_++[|G|-k\mu]_++[|B|/2-f\mu]_+.
 \end{aligned}                                                   \tag{5}
$$
Here the contrasts are evaluated on $\bar q$. First apply bilinear
minimax on the flow polytope cut by the common cost cap. For each
mixed kernel, dualize its one cost inequality by ordinary finite LP
duality. Maximizing the remaining priced reward over (2) chooses the
best first root and its independently priced branches, giving the two
expressions. The zero root is essential for mixtures that skip. The
dual may be restricted to bounded prices since the zero root gives a
lower bound $\mu c$ and the value at $\mu=0$ is at most $1/2$. One
can recover a common policy by solving (2) at the resulting value.

## 3. A sharp pre-launch switch, including lower expected budgets

Use the following **retry-priority cone**, an explicit restriction
satisfied on the entire rectangle in Section 6:
$$
 A\ge0,\qquad G\ge\max(0,B),\qquad
 A\le eg,\qquad eB\le a A.                                    \tag{6}
$$
The last inequalities compare effects per paid call, not merely gains
per opportunity. For budget $1+\rho$, $0\le\rho\le1$, set
$$
 u=\min(1,\rho/e),\qquad T=(\rho-eu)/a.
$$

**Theorem 2 (one scalar duty for the entire admissible set).** If
every law satisfies (6), arbitrary targets $v_q$ are feasible iff a
single $0\le s\le T$ satisfies
$$
  g+uA_q+sB_q\ \ge v_q \qquad(q\in K).                           \tag{7}
$$
Take D. On loss, retry D with probability $u$, otherwise guess fairly;
guess fairly also on two erasures. On display, call the pilot with
probability $s$ and invert the first display exactly on a pilot one.
This has pointwise cost $1+eu+as$. In (7), $s$ is a probability
conditional on an initial display, not a proportion of all sessions.
For $c=2$, (7) holds under only $A,G\ge0$: in (3) set the first two
signs to one and $\zeta=1-2s$.

**Converse for (6).** The following projection is independent of
$q$. For a feasible flow define
$$
 s_D=(r-w)/2,\quad s_R=(p-u_F)/2,\quad y_R=[s_R-(p-h_C)]_+,
 \quad y=s_D+y_R,\quad d_0=d+p .
$$
The data-first part of (2) is at most $dg+l A+s_D B$ by
$t\le d-r$, $x\le l$, $y_{\rm flow},z\le r$ and (1); here
$y_{\rm flow}$ is the signed variable in (2). The pilot-first part is
at most $pg+s_R B - G(p-h_C)$ because $u_E\le p$ and $u_C\le h_C$.
As $0\le s_R-y_R\le p-h_C$ and $G\ge\max(0,B)$ it is at most
$pg+y_R B$. Also
$$
 a y_R\le e h_E+k h_C+f h_F.
$$
For $y_R>0$, use $y_R\le h_C-(p-h_F)/2$ and
$f(p-h_C)+(k-f)(p-h_F)/2\ge0$; otherwise the claim is immediate.
Since $s_D\le r$ this proves
$$
 U_q \le d_0 g+l A+y B,\qquad
 d_0+el+a y\le1+eu+aT.                                          \tag{8}
$$
In particular, a pilot-first policy cannot obtain a free oracle by
selectively paying for data after seeing its pilot.

Replace the right hand side of the advantage bound in (8) by
$g+uA+\min(y,T)B$. If $y\le T$ and $u=1$, this weakly increases the
bound. If $y\le T$ and $u<1$, then $y=T=0$; use
$e(l-u)\le1-d_0$ and $A/e\le g$. Finally if $y>T$, then
$$
 (l-u)A+(y-T)B\le (A/e)\{e(l-u)+a(y-T)\}\le(1-d_0)g .
$$
Thus clipping to $s=\min(y,T)$ gives a **single**, cost-feasible rule
which dominates on every mode, including mixtures using zero-call
trials. Attainment follows by the stated policy. Neither picking a
new $s$ for each $q$ nor counting the pilot only when it reports a flip
would prove this theorem.

### Minimax error versus minimax regret

For a common error tolerance the optimal error is
$$
 1/2 - \left[g+\max_{s\in[0,T]}\ \min_{q\in K}
                  (u A_q+s B_q)\right].                        \tag{9}
$$
For a finite family, check both bounds on $s$ and all intersections
of different slopes in the interval. Formula (7) is also a direct
tolerance test: every $B_q>0$ imposes a lower bound on $s$, every
$B_q<0$ an upper bound, and $B_q=0$ tests the intercept. The nonempty
intersection is the exact certification condition.

For two active endpoint laws with $B_-=-b_-<0<B_+=b_+$ the optimum
absolute duty is
$$
 s_{\rm abs}=\operatorname{clip}_{[0,T]}
        \frac{u(A_- - A_+)}{b_-+b_+}.                           \tag{10}
$$
This is because the two affine lines have opposite slopes. It cannot
be applied to a curved family by taking just its parameter endpoints.

As a **different objective**, compare a common policy against a
policy told the kernel before the episode but still not the target,
and required to meet the same cap. The latter's best worst-truth
advantage is $g+uA_q+T[B_q]_+$. Suppose the minimum and maximum $B_q$
over all modes are $-b_-<0<b_+$. By (7), a duty $s$ has worst regret
$\max\{b_-s,b_+(T-s)\}$. The exact optimum is therefore
$$
 s_{\rm reg}=\frac{Tb_+}{b_-+b_+},\qquad
 R^*=\frac{T b_- b_+}{b_-+b_+}.                               \tag{11}
$$
Equalizing the terms is necessary and sufficient; one-signed families
have zero regret. The decision-maker is not told any mode. This
regret benchmark is not the full-history reference of Section 1.
In particular, (11) alone is **not** a resource guarantee at a given
absolute error.

## 4. The operational statistic and the limits of agreement

Suppose one scalar carry-over report is the probability that the two
noise symbols are identical,
$$
 H=q_{EE}+q_{CC}+q_{FF}.
$$
Rescaling this between independent sampling and full identity changes
none of the collisions at fixed marginals. This is a statistic of the
noise pair; agreement of unlabeled task answers should not be silently
substituted for it.

The two signed contrasts $(A,B)$ suffice by (1)–(2); their necessity
for preserving all flow scores is immediate from a full retry with no
pilot and a full retry with pilot duty one. We now give stronger
statements for preserving *optimal* memory decisions over budgets and
tolerances. Fix $(e,k,f)=(8,21,3)/32$; the conditional probability of
inversion on a display is $1/8$.

### Independent persistence of erasure and inversion

Draw a stationary Bernoulli erasure flag with probability $1/4$ and an
independent Bernoulli sign flag with probability $1/8$. Before the
second call, each flag separately either reuses its previous value
(with probabilities $r$ and $s$ respectively) or is redrawn. Flags,
retention choices and redraws are independent across the two types.
The sign exists even when the first call was lost. Do not confuse the
persistence parameter $s$ here with the controller's pilot duty, denoted
$d$ below.

Write $t=P(E,\text{visible})=3(1-r)/16$, $D=P(\text{both visible})=3/4-t$.
Then $q_{EC}=7t/8,\ q_{EF}=t/8,\ q_{CF}=7D(1-s)/64$, and
$$
 A=3t/8,\quad B=D(7s-3)/32,\quad H=1-2(t+q_{CF}).
$$
In particular $B>0$ iff $s>3/7$ for a known kernel. At full budget
that is the sharp sign switch for asking the pilot on a display:
$A,G\ge0$ in this subclass. For hidden kernels the robust duty must
still solve (7) or (3), not a pointwise sign test.

Two models give the same $H=109/160$:

| $(r,s)$ | $A$ | $B$ | best two-call error |
|---|---:|---:|---:|
| $(31/75,33/112)$ | $33/800$ | $-3/160$ | $71/400$ |
| $(23/75,123/217)$ | $39/800$ | $+3/160$ | $121/800$ |

The first declines the pilot and the second takes it. A tolerance
$17/100$ separates their memory requirements. Thus $H$ is insufficient;
**one** extra scalar suffices here and is minimal given this report:
$q_{EE}$ determines $t=1/4-q_{EE}$ and
$$
 A=3t/8,\qquad B=H-29/32+15t/8 .
$$
This is a deterministic population identity, not an estimation guarantee.

### Arbitrary exchangeable laws

Even the extra $q_{EE}$ can now fail. The following two upper triangles
are in units of $1/1600$, entries ordered $EE,EC,EF,CC,CF,FF$:

| row | six entries | $A$ | $B$ | best error |
|---|---|---:|---:|---:|
| I | 208, 176, 16, 811, 63, 71 | $1/20$ | $1/200$ | $131/800$ |
| II | 208, 160, 32, 827, 63, 55 | $1/25$ | $-1/200$ | $143/800$ |

Both have the same marginals, $H=109/160$, $q_{EE}$ and $q_{CF}$.
They differ at tolerance $17/100$. If **both** $H,q_{EE}$ are
already known, the extra off-diagonal $q_{EF}$ is sufficient: the
sum $q_{EC}+q_{EF}=e-q_{EE}$ and
$q_{CF}=(1-H)/2-(e-q_{EE})$ fix all remaining entries by the margins.

For **only** $H$ given, two additional continuous real coordinates
are necessary and sufficient for all optimal decisions, even locally
on this class. In off-diagonal coordinates
$(v,w,u)=(q_{EC},q_{EF},q_{CF})$,
$$
 A=(v-w)/2,\quad B=f-2u-w,\quad H=1-2(v+w+u).
$$
At fixed $H$, arbitrary small increments satisfy
$\Delta v=(\Delta B+2\Delta A)/3$,
$\Delta w=(\Delta B-4\Delta A)/3$,
$\Delta u=2(\Delta A-\Delta B)/3$. At row I all cells are positive
and (6), $A>0$ and $B>0$ have strict slack. Hence a small open
disk of $(A,B)$ lies in this slice of the simplex. By (7), the
two optimal advantages at budgets $5/4$ and $2$ are $g+A$ and
$g+A+B$. Knowing all tolerance decisions recovers both, so a single
extra continuous scalar would have to be injective there. On a small
circle in the disk, subtract its value at the opposite point. This is
continuous and reverses sign along a half-turn, so some antipodal pair
collides. This proves the minimal continuous dimension, not a
bit-complexity claim about pathological discontinuous encodings of
reals. A yes/no answer at one already fixed tolerance is not the
object being dimension-counted.

## 5. A single old representation for every late task

Call $j$ hard when (2) fails at $v_q=1/2-\varepsilon_j$ for its
admissible laws and cost bound. Equivalently use (7) when possible,
or (3) at the full two-call budget. For a nonempty finite history
set and a nonempty ability to store at least one name,
$$
 K_{\min}
   =\left|\left\{(b_j(h))_{j\ {\rm hard}}:h\in\mathcal H\right\}\right|,
 \qquad B_{\rm old}=\lceil\log_2 K_{\min}\rceil .                \tag{12}
$$
Indeed any two histories with different hard-task profiles collide
illegally by the pair converse. Conversely record the hard-task tuple
once. At a hard task read its bit from the tuple with zero cost and
error. All other tasks use the corresponding common policy with no
dependence on the history. The script is a single precommitted lookup
table from name and task to a causal policy; it sees neither the hidden
mode nor the underlying truth. Equation (12) also holds with
law-dependent targets at most $1/2$ for the advantage; the advantage of
reporting a known bit is exactly $1/2$.

In the next example $\mathcal H=\{0,1\}^m$ with one adversarially
chosen late coordinate. Thus if every coordinate is hard, all
$2^m$ old names are required, and if none is hard one name suffices.
There is no direct-product assumption on simultaneous demands.

## 6. Same two persistence intervals, opposite memory decisions

Return to the independent flag dynamics. A hidden parameter
$z\in[0,1]$ is chosen before the episode, with no prior. The two
**admissible sets**, known to the planner as alternative design cases,
are
$$
 \mathcal K_\uparrow:\ (r,s)=((1+z)/4,(1+2z)/4),\qquad
 \mathcal K_\downarrow:\ (r,s)=((1+z)/4,(3-2z)/4).
$$
Both report the same individual ranges $r\in[1/4,1/2]$ and
$s\in[1/4,3/4]$, straddling the sign switch $s=3/7$. They differ
only in **which values can occur together**. The controller is told
the admissible set, never $z$. Knowing only the separate ranges
cannot justify the more favorable decision.

Throughout the entire rectangle,
$9/256\le A\le27/512$, $-105/4096\le B\le189/4096$,
$G=9/32-A+B/2$, so (6) holds. In both paths
$$
 A(z)=(27-9z)/512,\quad
 B_\uparrow(z)=(-195+531z+42z^2)/8192,\quad
 B_\downarrow(z)=(39+3z)(9-14z)/8192.                         \tag{13}
$$
For budgets $1\le c\le5/4$ there is no pilot duty and both paths
have error $7/32-(9/256)\,4(c-1)$. For $c\ge5/4$, the falling set
has exact error $47/256$: always retry an erasure, never calibrate.
In fact $z=1$ has the smallest $A$ and negative $B$, so adding
pilot duty cannot help. The same conclusion holds if only a rectangular
envelope of both ranges is known. No allowance of more than two
in expectation changes the hard two-call limit.

### The interior worst law is not on the endpoint chord

For $5/4\le c\le2$ set $T=(4c-5)/3$. On the rising path write
$P(z,d)=A(z)+dB_\uparrow(z)$. The optimal display-pilot duty and a
least-favorable parameter are
$$
 d_*=\min(T,48/187),\qquad z_*=
 \begin{cases}
 1&T\le48/205,\\
 (144-531T)/(84T)&48/205<T\le48/187,\\
 5/14&T>48/187.
 \end{cases}
$$
The exact error is $7/32-P(z_*,d_*)$. Equivalently, the gain over one D
is
$$
 \begin{cases}
 (288+378T)/8192 & 0\le T\le48/205,\\
 (432-195T-(144-531T)^2/(168T))/8192 & 48/205<T<48/187,\\
 333/7168 & 48/187\le T\le1 .
 \end{cases}                                                   \tag{14}
$$

**Saddle certificate.** The identity
$$
8192(P(z,d)-P(z_*,d))=(z-z_*)(-144+531d+84dz_*)+42d(z-z_*)^2
$$
is nonnegative at $d=d_*$, since the first term either vanishes or
is the product of two nonpositive numbers at $z_*=1$. Conversely
$B_\uparrow(z_*)\ge0$ and either $d_*=T$ or $B_\uparrow(z_*)=0$,
so no admissible duty improves the score at that same hidden law.
The projection theorem extends the certificate to every causal tree.
At saturation the explicit excess is
$P(z,48/187)-333/7168=(48/187)(42/8192)(z-5/14)^2$.
The best worst-case error is reached already at expected cost
$1079/748$, even if the cap is larger.

If only the two rising **endpoints** were possible, at $c=29/16$
equation (10) would choose duty $48/191$ and predict error
$4205/24448$. In the actual continuum this policy has error
$33703/195584$ at $z=1/2$, worse than the true robust optimum
$1235/7168$, itself worse than the endpoint prediction. The predicted
error is too optimistic by $405/1369088$ **even if the policy is
reoptimized**. An interval in the primitive persistence parameters
does not imply an affine segment of joint laws. By contrast the
minimax-regret comparator uses only the extrema of $B_\uparrow$;
those are $-195/8192$ and $189/4096$ at the endpoints. At $c=29/16$
the regret-optimal duty is $189/382$, and sharp regret is
$36855/3129344$. It is not the absolute-risk-optimal duty.

### Exact decision before the late query

Fix tolerance $9/50$. Equation (14) first meets that tolerance at
$d_*=368/4725$ and $c_*=8243/6300$. The active endpoint law $z=1$
prevents any improvement at a smaller allowance; the policy above
works on the entire interval at equality. On the falling path even the
best full-budget policy cannot pass. Thus for every $m\ge1$ and every
nonnegative expected cap,
$$
 \boxed{B_{\rm old}^{\uparrow}(c)=
 \begin{cases}
 m & c<8243/6300,\\
 0 & c\ge8243/6300,
 \end{cases}
 \qquad B_{\rm old}^{\downarrow}(c)=m.}                        \tag{15}
$$
For example at $c=29/16$, the two exact errors on an unresolved
bit are $1235/7168\approx0.17229$ and $47/256\approx0.18359$.
The strict separation in old memory follows from the chosen absolute
tolerance, not from a claim of a large absolute change in accuracy.

For an entire continuum the outcomes conditional on a particular
$z$ are not promised to match an observed experiment. Nothing in
this argument licenses substituting a point guess for the uncertainty
set, or gives control of a stochastic pre-lock encoder, additional
questions using the same faults, asymmetric/adaptive noise, unequal call
prices, or a sensor whose state changes with the command.
