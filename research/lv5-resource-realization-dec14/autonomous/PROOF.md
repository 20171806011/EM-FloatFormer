# When finite-horizon guarantees give one autonomous controller

For a fixed implementation budget, separately optimizing a terminal test at every horizon is not the same as finding a controller that works without knowing when the test will occur. The distinction survives noisy observations and stationary mixing sources. It concerns the order of quantifiers, not the quality of a planner.

## 1. Model and exact quantifier exchange

Fix a finite state alphabet of size $M$ and a finite interface at each tick. A controller consists of an initialization kernel, a fixed action/observation rule, a fixed state transition kernel, and a terminal output kernel. An optional stop flag says *answer now*; it need not supply the elapsed time. A finite tick can have several fixed parts (e.g. acquire, update, then optionally answer), each using the same part of the kernel on every tick. These parts do not provide an accumulating clock. The controller may draw new independent randomness within a tick. All carried information, including a counter, a persistent random seed, or retained informative outputs, must be in the $M$ states. These are **latent label and observation** budgets, not claims about computation needed to sample arbitrary real-valued kernels.

The set $\Theta$ of admissible kernel parameters is a closed subset of a finite product of probability simplexes, hence compact. It can include structural restrictions such as deterministic rows or uniformly bounded probabilities. A finite program/rational-parameter restriction is covered only if the resulting parameter class is compact or is replaced by a separately justified compact class. Conditions on realized cumulative observation count belong to the tests, unless already enforced by a finite state machine that is counted in the interface.

A test is a fixed finite-horizon protocol, possibly branching on the observed transcript, with a bounded loss or a closed budget condition. The world kernels are fixed once the test is fixed; they can depend on past actions and need not be stationary. Given finite interface alphabets, each finite path has probability equal to a fixed world factor times a finite product of controller probabilities. A hidden world variable can be integrated into those fixed coefficients; no finite-hidden-state assumption is needed for this step. Thus expected bounded terminal loss, observed costs, and ordinary event probabilities are continuous functions of the controller. Equivalently, coupling matching finite rows gives a risk change bounded by the number of kernel calls times the largest row total variation, for losses in $[0,1]$. This does not require continuity in the hidden state. A fixed conditional risk cap can be written with its denominator cleared, when null events are taken as vacuous. A strict positive lower bound is a different constraint.

Let $\Sigma_1\subseteq\Sigma_2\subseteq\dots$ be the obligations imposed by the first $T$ levels, with each closed sublevel condition. These include, for example, budgets in every prefix and **all** terminal tests at horizons at most $T$. For an unknown stopping criterion, include every admissible stopping test bounded by $T$ instead. Let $F_T$ be the controllers passing those obligations.

**Theorem (prefix compactness).** If the same closed compact autonomous class is used at all levels, then
$$
(\forall T\ F_T\ne\varnothing)\quad\Longleftrightarrow\quad
\exists \theta\in\Theta\ \forall T,\ \theta\in F_T .
$$
Proof: each $F_T$ is closed, with $F_{T+1}\subseteq F_T$. The forward direction is the finite intersection property: choose $\theta_T\in F_T$ and extract a convergent subsequence. For any fixed $s$, its tail lies in $F_s$, so the limit lies in $F_s$. The reverse direction is immediate. In particular infeasibility has a finite-prefix witness, although the statement does not bound that length or produce a fast search procedure.

**Value form.** Suppose the risk functions $R_\sigma$ are continuous and bounded, with nonempty $\Sigma_T$. Put $V_T=\min_{\theta\in \Theta_T}\sup_{\sigma\in\Sigma_T}R_\sigma(\theta)$, where $\Theta_T$ is the closed, nested set passing any hard budget/feasibility obligations for that prefix. Assume each $\Theta_T$ is nonempty. The supremum is lower semicontinuous, so the finite minima exist. The $V_T$ increase, and
$$
\min_{\theta\in\bigcap_T\Theta_T}\ \sup_{\sigma\in\bigcup_T\Sigma_T}R_\sigma(\theta)
=\sup_T V_T
$$
with a single attaining homogeneous controller. The upper bound is prefix compactness applied at level $\sup_T V_T$; the lower bound holds at every level. The same proof handles a prescribed risk curve $(\epsilon_t)$ rather than a constant. A fixed total observation budget can be imposed as $\Pr_\theta(N_t>C)=0$ at every prefix; expected costs or chance bounds also work when expressed as closed inequalities. Accidentally allowing a free, state-dependent budget counter would change $\Theta$.

### What does “up to $T$” mean?

* **Unknown but independent stop.** At fixed $\theta$, if $\tau$ is statistically independent of the process and private coins and the controller is not told $\tau$ beforehand, then $R_\tau=\sum_t\Pr(\tau=t)R_t$. Hence all deterministic-time guarantees imply all independent-stop guarantees, and the reverse holds by point masses. These are risks of the **same** controller, not a mixture of controllers redesigned for the announced stop.
* **Adapted stop.** For stopping times based on an allowed observed transcript, putting all tests with $\tau\le T$ into each prefix is sufficient. For a fixed $\theta$ from the theorem and fixed almost-surely finite $\tau$, use $\tau\wedge T$. The decisions and bounded losses agree on $\{\tau\le T\}$; their expected difference is at most $\Pr_\theta(\tau>T)$ for $[0,1]$ loss. Thus bounded-stop feasibility at a common level transfers to all almost-surely finite admissible stops. This does not imply that deterministic-horizon constraints cover adaptive stopping. One must also specify what the stopper knows and not silently give the decoder either the rule or advance knowledge of the stopping time.

### Sharpness and repairs

**Why compactness matters.** A one-label controller uses a fixed private coin with observation probability $p$. Require strictly positive exploration $p>0$ and a chance cap $\Pr(\text{any observation by }T)\le1/4$ (risk of exceeding an observation budget of zero). Every finite prefix is feasible at $p=1/[4(T+1)]$, by the union bound. For every fixed $p>0$ the eventual chance is 1. This is the excluded boundary of a compact family, not a failure of finite-prefix stitching with a closed family. The same failure occurs if positivity is phrased as a strict test instead of a parameter restriction. Requiring a **closed** rule, such as an explicit uniform $p\ge p_0>0$, restores the implication and makes some finite prefixes correctly infeasible.

**What stationarity can repair.** If the actual joint law of world and controller is admissibly invariant under each candidate kernel, and the terminal loss is the same function of the current joint state/evidence at every tick, the risk of each controller is constant in time. Terminal-only tests then already coincide with the anytime tests. Stationarity of the world *alone* is insufficient. In finite dimension, the invariant-initialization equality $\pi_\theta=\pi_\theta P_\theta$ is closed if $\pi_\theta,P_\theta$ are part of the continuous kernel protocol. It is not permission to choose a correlated initialization that the decoder cannot realize from its actual observations.

There is a weaker late-time repair. If $\sup_\theta|R_t(\theta)-\overline R(\theta)|\to0$ uniformly, then $\lim_t\min_\theta R_t(\theta)=\min_\theta\overline R(\theta)$. The limit is continuous as a uniform limit; the value difference is bounded by the uniform error. One optimal controller then meets the late-time threshold up to any positive slack, not necessarily from the beginning. For example, on a compact family of jointly primitive finite Markov matrices, for each matrix a power has strictly positive entries and stays positive in a neighborhood. Finitely many such neighborhoods cover the family. Taking the largest of their powers preserves the lower entry bound by left multiplication by a stochastic matrix. A common positive entry bound yields a uniform TV contraction by stripping off a common uniform component. This gives uniform convergence for bounded stage losses; it gives no early-time or adaptive-stop guarantee.

**What time-dependence changes.** A time-indexed sequence of compact row choices has a diagonal compactness argument for nested tests depending on finitely many coordinates. This yields a single *time-indexed* policy, not a homogeneous one. A periodic time schedule of period $m$ can be implemented autonomously by paying a phase register (multiply the label alphabet by $m$). Section 3 shows this cost can be necessary.

## 2. A stationary mixing experiment where announced horizons fail to compose

Fix $d\ge2$, $m=2^d$, and let $\mathbb F$ be the field of $m$ elements. Use a generator $\alpha$ of its multiplicative group and a nonzero binary-linear form $g:\mathbb F\to\mathbb F_2$. The fixed target at time $t$ is $g(X_t)$. The latent state $X_0$ is uniform. At each step use $X_{t+1}=\alpha X_t$ with probability $1-\gamma$, and redraw $X_{t+1}$ uniformly with probability $\gamma=1/(8m)$. Its transition matrix is doubly stochastic and every entry is positive. The world is therefore stationary, irreducible and aperiodic. The controller gets **one** informative observation: an initial beacon $Y=X_0$ with probability $7/8$, otherwise independent uniform. Subsequent observations are absent or can be replaced by independent uninformative receipts. Neither case spends more than the one informative read. If dummy receipts are included physically, their read costs are identical for every controller in the comparison.

For fixed old beacon $Y=y$, the time-$t$ posterior is
$$
\rho_t\delta_{\alpha^t y}+(1-\rho_t)\operatorname{Unif}(\mathbb F),
\qquad \rho_t=(7/8)(1-\gamma)^t .
$$
At $t=0$ this is symmetry of the old channel; the induction uses that multiplication preserves uniform and a redraw erases the point component. Every nonzero linear bit is balanced. The unique Bayes answer is $g(\alpha^t y)$ with error $R_t^*=(1-\rho_t)/2$.

For **each announced horizon** $T$, use two labels: initialize the label to $g(\alpha^T Y)$ and hold it. This is an autonomous width-two controller, but its initializer changes with $T$. A single controller can attain all the Bayes floors by instead initializing to $Y$ in $m$ labels and multiplying its label by $\alpha$ every tick. This costs $d$ bits and no clock, external seed, or new experiment.

The gap is not merely exact-fit. Let $L=m-1$ and consider $t=0,\ldots,L-1$. The linear forms $y\mapsto g(\alpha^t y)$ are exactly the $L$ nonzero linear forms: any repeated form would have difference $g((\alpha^t+\alpha^s)y)=0$ for all $y$, impossible if the multiplier is nonzero. Choose coordinates identifying these forms with $u\cdot y$. The first period has $\rho_t\ge49/64$ by Bernoulli's inequality, so $R_t^*\le15/128$. At the fixed error target $3/16$, at every announced $t$ a one-bit controller passes. So does the *same* $d$-bit controller at every $t$ in the period.

**Converse, even giving the output stage the elapsed time.** Let $p_s(y)$ be the probability of initial label $s$ on beacon $y$. It is the same kernel for every possible stop. Once conditioned on this label, all future inputs and fresh randomness are independent of $Y$; no carried random seed or decoder scratch bypass is permitted. Let $b_s(t)\in[-1,1]$ be the signed mean output after $t$ ticks from that label. To strengthen the lower bound, the $b_s(t)$ can be any bounded functions of $t$, not necessarily realizable homogeneous transitions. This also permits telling the decoder $t$ at emission. The old beacon is not re-readable. Put
$$
\widehat p_s(u)=\mathbb E_Y p_s(Y)(-1)^{u\cdot Y},\qquad
\overline{\rho G}=\frac1L\sum_{t=0}^{L-1}\sum_{s=1}^M
      \widehat p_s(u_t)\rho_t b_s(t).
$$
The uniformly random independent stop on these $L$ horizons has error $(1-\overline{\rho G})/2$. By Parseval and the fact that each row of probabilities sums to one,
$$
\begin{aligned}
\sum_{s,u\ne0}\widehat p_s(u)^2
&=\mathbb E_Y\sum_s p_s(Y)^2-\sum_s(\mathbb E_Yp_s(Y))^2\\
&\le 1-1/M.
\end{aligned}
$$
Each decoder entry $\rho_t b_s(t)$ has magnitude at most $7/8$. Cauchy–Schwarz gives
$$
|\overline{\rho G}|\le (7/8)\sqrt{(M-1)/L}.
$$
Error at most $3/16$ requires $\overline{\rho G}\ge5/8$. Hence
$$
M\ge 1+(25/49)L > m/2 .
$$
This proves **exact optimal bit count** $d$ both for the uniform surprise-stop test and for the maximum of all $L$ deterministic-time risks. The exact optimum count of approximate labels need not be $m$.

Two useful all-horizon statements:
* To attain $R_t^*$ for every $t$, remove the factors $\rho_t$ and apply the same energy inequality to retained gain one. This forces $M\ge m$; the rotation implementation attains exact Bayes with $m$ labels.
* The same construction has error at most $R_t^*+1/16$ at every horizon. Any controller promising this additive tolerance on all horizons must pass the first-period absolute cap since $15/128+1/16=23/128<3/16$. Thus the minimum **bits** at tolerance $1/16$ are still $d$, although a separate one-bit controller meets the tolerance for every horizon. This is a fixed excess-risk gap in a primitive source. We do not falsely demand a constant absolute error below $1/2$ for arbitrarily late times, when all information from the single beacon decays.

The root obstruction is one frozen initialization serving all potential future times. No optimizing experimental policy or changing posterior correctness criterion is needed.

## 3. Free time versus autonomous realization

A separate exact example isolates clocking from the shared initialization problem. Let the physical world phase be $X_t=X_0+t\pmod{2m}$ with uniform $X_0$ for integer $m\ge3$. This stationary cycle has no preferred initial phase. Let the old polarity $C$ be the indicator of $X_0\ge m$. Observe only $B=C\oplus E$, with $E\sim\operatorname{Bernoulli}(1/10)$ independent, then no further information. At time $t$, ask whether the old polarity is complemented by return to the old residue modulo $m$:
$$
T_t=C\oplus \mathbf1\{X_t\equiv X_0\pmod m\}
=C\oplus \mathbf1\{t\equiv0\pmod m\}.
$$
The target is relational to the old observation. Although the world is stationary, one must not mistake the anchored target for a stationary function of only the current physical phase. The oracle error is $1/10$ at every horizon. The optimal output is $B\oplus\mathbf1\{t=0\bmod m\}$.

With a free clock, store $B$ in two states and use the phase in the output map. Without a free clock, store $(B,t\bmod m)$ in $2m$ states and advance that phase. **All $2m$ states are necessary** for exact Bayes at every horizon, even allowing stochastic homogeneous transitions and independent dummy inputs. Here is the support proof. At a reachable label, the distribution of the future output after any number of silent ticks is fixed by the label, independent of prefix. For an exact Bayes controller the output at each such length must be the unique Bayes bit with probability one, since every defining prefix event has positive probability. Thus two prefix classes with different future required bit sequences have disjoint reachable supports. For a fixed $B$, the sequence has a single pulse in its period, at a shift determined by phase. For opposite $B$, it is its complement, distinguished by the number of ones per period for $m\ge3$. These give $2m$ distinct sequences, each on a nonempty reachable support. This argument uses homogeneous suffixes; conditioning on a different external tape of private coins for each prefix would not be a valid state-count proof.

There is a degenerate endpoint $m=2$: one pulse and its complement have the same count, only two distinct sequences remain, and a two-label oscillator suffices. At $m=5$ the genuine floor is ten; a free output clock changes it to two. If a hidden always-on stopwatch is present, it is precisely the omitted phase resource, not a counterexample to the lower bound.

## 4. Deterministic-time versus adapted stopping

Each tick independently draw $H\sim\operatorname{Bernoulli}(1/8)$ and $U$ fair. The decoder receives $(H,U)$ at a fixed single-receipt rate. The target is $U\oplus E$, with fresh independent errors conditional on flags, $\Pr(E=1|H=0)=1/10$, $\Pr(E=1|H=1)=3/10$. The stopper may observe the flags, never the unknown flips, and can announce a stop after the receipt. Both the source and query are stationary here. One bit suffices to retain $U$; the Bayes decision at any permitted stop remains $U$.

Every deterministic horizon and any independent stop has optimal error exactly $1/8$. For stops bounded by $T\ge1$, use the first high flag, or the last tick if none arrives. That obtains a high flag whenever the finite prefix contains one. No allowed stopping rule can choose high otherwise. The robust optimum (upper and lower with the same one-bit controller) is therefore
$$
\frac{3}{10}-\frac15(7/8)^T.
$$
The first high flag arrives almost surely and the adapted optimum is $3/10$. This difference is not due to changing the decoder clock budget, amount of informative history, or success criterion. It is the difference between selecting a path by a stopping rule and independently mixing fixed-time risks.

## 5. What this does, and does not, buy for general realizability

1. If $\mathfrak R^{\rm auto}_{\epsilon,T}$ is a resource region for a **prefix** objective using the same compact homogeneous implementation class at any fixed resource vector, the infinite region is exactly the intersection of all finite-prefix regions. Padding with unused labels lets bounds use at most $M$. Unknown adapted stopping is included only if the finite regions actually contain the corresponding stopped risk tests.
2. The exchange is structural but is not a general algorithm for the finite regions, a bound on how long a certificate must be, or an implementation theorem that makes the required stochastic kernels computationally free. The finite-horizon checker must certify *one common* model of the decoder and all intervening constraints, not report terminal optima separately. Requirements about eventual liveness, arbitrary precision, resource costs unbounded on a fixed prefix, or noncompact classes need separate arguments.
3. Terminal Bayes scores and individual optimal policies are insufficient even for a primitive latent source. Reuse of the same initial representation is an additional quantitative constraint. A time-indexed construction additionally owes a clock implementation before it can count as autonomous. Whether an independent stop or a history-dependent stop is meant must be specified.
4. A possible generalization is to replace the finite kernel cube by a compact class of continuous observation updates, with a verified finite-prefix continuity property in a topology strong enough for the risk and budget tests, and preserve a genuinely implementable limit. Without both properties, the finite-prefix implication is not established. This is a route to an autonomous resource theorem, not a universal observational sufficiency or hardware result.

