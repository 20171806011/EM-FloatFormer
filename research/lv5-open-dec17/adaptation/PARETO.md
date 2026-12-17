# Unknown drift law: the price of preserving the option to adapt

**Scope.** This note builds on the protocol and the one-packet price game in [The price of remembering unused experiments](README.md). The packet label budget $B$ is fixed; the controller may have a growing state and unlimited within-round computation, but knows neither the terminal time nor which of two nested drift promises holds. It must use the same controller, without free future information. Fixed inputs are chosen obliviously. One valid first read reveals the target; a tagged miss reveals the mode and permits a correct second read for one credit. Hard spending is at most $at$ at every prefix, on all input paths. Loss is cumulative expected loss per tick, worst over fixed sequences at each deterministic horizon, then limsup. This is **not** per-query conditional loss or a theorem about a failed read that is indistinguishable from a valid one.

Write $\gamma=1-1/m$ for $m$ modes, with mode telemetry after the first read, and suppose $0<a<p<q<\gamma$. Rational model parameters suffice. At cap $d$, every prefix has $K_t\le dt$ changes, including the first transition from a known mode. Write $J_d$ for the controller's risk on that class and $V_d=dF(a/d)$ for its best risk if told that class in advance. Here
$$
F(s)=\max_{\lambda\ge0}\{L(\lambda)-\lambda s\},\quad
L(\lambda)=\min_{\pi}\max_{(x,i)}
\mathbb E_\pi[e+\lambda z],
$$
where a mixed code seals a $B$-bit message from $x$ and on the later query $i$ either requests another read ($z=1,e=0$) or answers with loss $e\in[0,1]$ ($z=0$). Prices above 1 are unnecessary because an ordinary answer can replace any request at cost at most 1. Thus $F$ is convex, nonincreasing and 1-Lipschitz. There is a supporting **actual game price** in $[0,1]$ at each $s$. No concavity of $L$ in price is assumed.

## 1. Two nested promises: exact Pareto value

Set
$$
r=\frac{\gamma-q}{\gamma-p},\qquad
\frac a q\le s\le\frac a p,\qquad
\sigma=\frac{a-rps}{(1-r)\gamma}.
$$
Then $a/\gamma\le\sigma\le a/q\le s$. If the active price at $s$ can be taken positive (in particular whenever $F(s)>0$), then
$$
\boxed{\ \inf_{J_p\le p F(s)} J_q
= H(s)= r p F(s)+(1-r)\gamma F(\sigma).\ }
$$
The infimum is over the **same** controller on both classes. If $F$ is strictly decreasing throughout the indicated interval this parameterizes the efficient part of the two-risk tradeoff, with any flat or dominated pieces discarded. At the low-class optimum $s=a/p$, the high-class value is the chord between $(p,V_p)$ and $(\gamma,\gamma F(a/\gamma))$, evaluated at $q$. It strictly exceeds $V_q$ if $F$ is strictly convex between the two service ratios. This impossibility persists even with an unlimited credit ledger and indefinite observation of past modes: an irreversible choice is made before a statistical clue can arrive.

### 1a. Converse on a common prefix

Fix $\lambda_s,\lambda_\sigma$ attaining the maxima at the displayed ratios, with $0<\lambda_s\le\lambda_\sigma$. Monotonicity follows by adding the two optimizing inequalities (if equal ratios, take the same price). By finite minimax there is a **fixed distribution** over packets and later queries for each price, with scalar loss at least $L$ against all deterministic codes. Choose a long quiet initial stretch of $N$ ticks, then continue with uniform independent modes until two candidate endpoints
$$
T_1=\left\lfloor\frac{\gamma N}{\gamma-p}\right\rfloor,\qquad
T_2=\left\lfloor\frac{\gamma N}{\gamma-q}\right\rfloor .
$$
Use the first dual packet distribution from $N+1$ to $T_1$ and the second from $T_1+1$ to $T_2$. Draw each packet independently. In the first burst segment, if a proposed change would breach the $p$ prefix cap, keep the previous mode; in the second enforce $q$ the same way. These draws can all occur before execution. The $T_1$ prefix can be extended without further switches in the $p$ class. Its law is *identical* to the prefix of the long test. An agent with access to a deadline or the true cap would not be subject to this coupling.

The expected number of ticks without an unrestricted uniform mode is $O(\sqrt N)$ apart from the quiet stretch. To see this, generate independent change proposals with probability $\gamma$ and on change choose a uniform alternative. Let $Y_j$ be cumulative proposed changes and $b_j$ the applicable integer cap at tick $N+j$. The cap never falls and $b_j\ge\gamma j-1$. The cumulative number of clipped proposals is $\max_{i\le j}(Y_i-b_i)_+$ by greedy admission. Its expectation is $O(\sqrt N)$ by the maximal inequality for centered independent increments. A tick with no room for a change is determined before the proposal; hence the expected number of such ticks equals the expected number clipped divided by $\gamma$. On every other tick the current mode is uniform independent of the code and task. Conditioning on a miss does not bias the task; any additional mode telemetry can be simulated on the null path. The one-packet lower bound therefore applies at the designated price, up to $o(N)$ total. This calculation does not condition private draws on a future good event or select a task after observing the private state.

Let $A_1$ be expected spending through $T_1$, including any expenditure in the quiet prefix, and put $D=ps-A_1/T_1$. The first realized average expected loss is at least
$$
pF(s)+\lambda_sD-o(1).
$$
This uses $\gamma(T_1-N)=pT_1+O(1)$. The constraint on $J_p$ forces $D\le o(1)$. The remaining expected expenditure is at most $aT_2-A_1$. Adding the lower bounds at both prices and using $T_1/T_2=r+o(1)$, $rp s+(1-r)\gamma\sigma=a$ gives
$$
J_q\ \ge\ H(s)-r(\lambda_\sigma-\lambda_s)D-o(1)
$$
in the limiting sense, proving the claim. If $J_p$ is allowed a positive excess $\delta$ above $p F(s)$, the same argument yields
$J_q\ge H(s)-r(\lambda_\sigma/\lambda_s-1)\delta$.

### 1b. A controller not told either the terminal time or the true class

Put $c=\gamma(q-p)/(\gamma-q)$, so $r=1/(1+c/\gamma)$. In every phase, the intended second reads and packet representation are chosen with the price/debt rule in the base proof at the specified service ratio. The rule selects a fresh code **before seeing the new record**, then that code sees the whole record to compute its label. No oracle about whether old guesses were right is supplied. Accrue $a$ credits per tick in an actual ledger; greedily admit intended reads only if affordable. If refused, answer arbitrarily. The virtual updates use the originally intended requests, not admissions.

1. Predict the previous mode, with service ratio $s$, until the first tick $\tau$ with $K_\tau>p\tau$. Include that tick in phase 1; if it never occurs stay there forever.
2. Switch to a forecast competing with both uniform and previous-mode predictors. Use service ratio $\sigma$ until **the number of misses**, not changes or ticks, reaches $U=\lceil c\tau\rceil$.
3. Predict the previous mode with service ratio $a/q$ thereafter.

For phase 2, take doubling time blocks of lengths $b=1,2,4,\ldots$. Start each with mixing probability $v=0$, choose uniform with probability $v$ and sticky otherwise, and use $v'=\mathrm{clip}(v-\eta(\gamma-k))$ with switch indicator $k$ and $\eta=1/\lceil\sqrt b\rceil$. The squared-distance estimate to $0$ and $1$ bounds expected misses in every prefix of a block by the smaller of its change count and $\gamma$ times its length plus $O(\sqrt b)$. The draws for a fixed input sequence are independent in a virtual run that does not stop this phase. Their centered partial sums have expected maximum absolute value $O(\sqrt T)$. Thus throughout an actual stopped phase 2 of length $v_2$ with $K_2$ switches and $M_2$ misses,
$$
M_2\le \min\{\gamma v_2,K_2\}+D_T,\qquad \mathbb E D_T=O(\sqrt T),
$$
with the same nonnegative discrepancy applicable at all prefixes. This is not a claim that a realized forecast cannot lose more often than the uniform comparator.

Run doubling epochs of misses separately in each phase. The base debt lemma says expected intended loss is bounded by the sum of the assigned values $F$ over misses plus $O(T^{3/4})$; expected maximum positive prefix excess of intended purchases over assigned service is also $O(T^{3/4})$. For the latter apply the maximum estimate and sum the three phase contributions. Conditioning on the virtual forecast path is legitimate because it has no dependence on code draws or credit admissions.

Here is the deterministic envelope check for service and loss. Before crossing, $K_t\le pt$, $sp\le a$ and $pF(s)\le H$. At crossing $p\tau<K_\tau\le p\tau+1$. During phase 2, $M_2\le c\tau+1$, $v_2\ge(M_2-D_T)/\gamma$. The assigned service through $t=\tau+v_2$, minus $at$, is at most
$$
(ps-a)\tau+(\sigma-a/\gamma)M_2+s+(a/\gamma)D_T
\ \le\ 2+D_T
$$
by $(\sigma-a/\gamma)c=a-ps$. For loss, replace $ps,\sigma,a,s$ by $pF(s),F(\sigma),H,F(s)$ in the preceding expression. The same bound holds since $F(\sigma)\ge H/\gamma$ and $pF(s)+cF(\sigma)=H(1+c/\gamma)$.

If phase 3 is reached let $Z=t-\tau-U_0/\gamma$ with $U_0=c\tau$, so $Z\ge-D_T/\gamma$. Its number $K_3$ of misses equals its switches, and
$$
K_3\le qt-p\tau-U_0+D_T=qZ+D_T .
$$
The full assigned service is therefore at most $at+2+D_T$. Assigned loss is at most
$$
H(\tau+U_0/\gamma)+qF(a/q)Z+2+D_T
\ \le\ Ht+2+2D_T,
$$
since $qF(a/q)\le H$ by convexity and $H\le\gamma$. These estimates hold whether the class is ever identified or not. Greedy ledger refusals equal the peak positive prefix shortfall relative to $\lfloor at\rfloor$; hence their expected number is $o(T)$ on both classes while the cap always holds even on out-of-class paths. On the low class the switch never triggers. This proves both promised risks, and uses only logarithmically growing counters at fixed rational parameters and task. Exact rational choices of $s$ suffice; other points are infima by rational approximation from above, since $F$ is continuous and the low bound is preserved.

## 2. An exact, nonzero ignorance price

Use the base three-class packet with $B=1$, classification wrong-answer costs $(1,1,1/5)$ and two modes. In the range $4/49\le u\le4/9$,
$$
F(u)=\tfrac15(1-\sqrt u)^2.
$$
Indeed put $x=\sqrt u$, $\lambda=(1/x-1)/5\in[1/10,1/2]$. Mixing code A (sacrifice class 2) with probability $\lambda/(\lambda+1/5)$ and B (isolate class 2 and request on the other label) otherwise bounds the scalar game above by $\lambda/(1+5\lambda)$ for every nonnegative price. Subtract $\lambda u$ and maximize; the optimum is the indicated price. Conversely take prior $(x/2,x/2,1-x)$. Two ordinary labels must sacrifice mass of weighted loss at least $\min(x/2,(1-x)/5)=\lambda x$. An ordinary label plus request incurs at least $\lambda\min\{x,1-x/2\}=\lambda x$ if the remaining class is answered correctly; incorrect non-request assignments cannot do better: (i) if the ordinary label is 2, each heavy class costs at least $\lambda$ per occurrence, (ii) if the ordinary label is heavy, the other heavy class costs at least $\lambda$ and the soft class at least $\min\{\lambda,1/5\}$, so the lower bound is $\lambda x/2+\min\{\lambda,1/5\}(1-x)\ge\lambda x$. All-request is no better. This gives the stated formula exactly.

Choose $a=1/18$, $p=1/8$, $q=2/9$, $\gamma=1/2$. Then $r=20/27$, $\sigma=(3-5s)/7$, $1/4\le s\le4/9$. The low and high informed optima are $1/360$ and $1/90$. Enforcing the low optimum forces the high optimum up to **$11/810$**, a gap of **$1/405$**. The converse also yields $\Delta_q+(20/9)\Delta_p\ge1/405$ for excesses above the informed optima. This last line alone is not the whole frontier.

The exact best simultaneous worst excess is the intersection of the decreasing low excess and increasing high excess on this interval; increasing follows by strict convexity, since the derivative of $H$ is $rp(F'(s)-F'(\sigma))$. At the endpoints either the low or high excess vanishes. If a policy does worse on the low class than the point $s=a/q$, that point already dominates it. With $x=\sqrt s$, equating excesses gives
$$
27s-24-14\sqrt s+56\sqrt{\sigma}=0,
\qquad 243x^4-252x^3+380x^2+224x-256=0.
$$
Squaring is reversible because $24+14x-27x^2>0$ on $[1/2,2/3]$. The quartic has positive derivative there (in particular $760x-756x^2>0$). Its unique root gives $0.3750504112<s<0.3750504113$ and minimax excess strictly between **0.00097780275 and 0.00097780276**.

Run [pareto_check.py](pareto_check.py) to reproduce [the exact checks](pareto_check.json). Prior to this check the decimal estimates were **known**, and the displayed brackets and quartic were recorded for independent algebraic verification; this is not a blind experiment. The program uses 100 rational bisections, separately encloses the unsquared radical expressions with integer square roots, tests all 128 codes at each of 129 rational square-root points, and checks 38,208 small phase aggregates (three rational settings through time 33). These finite tests are not an end-to-end formal proof.

## 3. Interpretation and limits

Making a low-drift guarantee tight consumes initial credit and selects a packet representation that cannot be revised after the stream becomes less predictable. This is an example of a self-update being locally optimal yet constraining future performance **without** a capacity limit on the credit ledger. The unknown-law obstruction vanishes for an affine service-error curve over the relevant ratios. It does not establish that the real sensor has a verified miss flag, that an environment may be replayed causally, or that any language model has been trained.

The proof uses finite minimax, the price/debt code and ordinary online projection as documented in the base paper. The question is related to adapting without knowing an environment's variation budget, but the hard prefixes, later questions, fresh compressions, telemetry, risk definition, and irreversible expenditure are all specific assumptions here. No claim of literature priority or of an unrestricted universal law is made.
