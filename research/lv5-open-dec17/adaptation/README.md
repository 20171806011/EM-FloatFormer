# The price of remembering unused experiments

**A conditional resource theorem.** An agent encounters a changing, hidden sensor mode and an unknown future task. How much old data can it discard? Even if a second read is priced identically on every occasion, the answer depends on **where knowledge of unused credits lives**. This is a mathematical model, not a measured performance law for hardware or learned models.

## 1. Protocol and quantifiers

Fix a finite set of admissible pairs $u=(x,i)$, a deterministic target $g(x,i)$ and a loss in $[0,1]$ for ordinary answers, with loss zero for the target. All alphabets are finite. Nature fixes the entire sequence $(x_t,i_t,\theta_t)$ obliviously; it does not see private draws. The regime $\theta_t$ takes $m\ge2$ values, with a public initialization $\theta_0$. For a prefix of length $j$ let $K_j$ count changes, including the transition from $\theta_0$.

1. At the boundary an autonomous controller carries $U$ (including model updates, prior mode, seed, clock, credit account and any other persistent information). It sees $x_t$ and seals a label with at most $2^B$ values before $i_t$ is revealed. The incoming $U$ can be retained read-only until the query. **All dependence on this new record** across this cut must pass through the label. A policy may freely choose any function of $x_t$ given its pre-existing controller state and private randomness. There is no obligation to precommit its answer, and no free channel to write into $U$ before the cut.
2. After seeing $i_t$ the agent chooses one sensor. Correct choice returns the target; incorrect choice returns an unmistakable miss. The current mode is revealed at that point (automatic for two sensors, **extra telemetry** for more). After a miss the agent can take one more, now correct, read or answer from memory. The read consumes one credit. No extra label feedback is required.
3. At the boundary the controller updates $U$. Fresh coins are allowed, but persistent correlations must be carried in $U$. It receives no external clock, query archive, budget meter or attempt-then-refuse service. The controller itself must admit the paid read before issuing it.

Performance is measured on **every** sequence with $K_j\le\kappa j$ at all prefixes, whereas the physical spending guarantee $A_j\le a j$ must hold on every sequence with $K_j\le\beta j$ and every supported random trajectory. Here $A_j$ counts paid reads. Assume rational $0<\kappa\le\beta\le1$, $0\le a\le1$. The two contracts may coincide. The stricter safety scope $\beta=1$ means that the implementation must remain solvent even under out-of-class drift. This distinction matters.

For one single controller, not told the end time, define

$$
J=\limsup_{T\to\infty}\sup_{\text{performance sequences}}
\frac1T\,\mathbb E\sum_{t=1}^T\ell_t.
$$

The sup is over fixed sequences, outside private expectation. This includes all deterministic endpoints in the worst-asymptotic sense; it is **not** conditional risk at an adversarial stop selected from the agent's hidden errors. Let $V_{\rm bank}$ be the infimum of $J$ over autonomous controllers with growing state; $V_{\rm fin}$ over controllers with some fixed finite boundary state set. In the latter case the infimum is outside the time limit; a different controller for each $T$ is not a finite autonomous controller. The per-record $B$ and boundary state are different resources. Total simultaneous retained information is at most $B+\log_2 |U|$ bits at the cut, not $B$ alone. Unbounded processing within a tick is allowed; no computational speed or energy-optimality claim is made.

## 2. One packet determines the frontier

A deterministic *fallback code* $c$ consists of an encoder and decoder with that label budget. Its decoder can output an ordinary answer or request a second read, denoted by $z_c(u)=1$. Set $e_c(u)=0$ for a request, otherwise the ordinary loss. Define

$$
L_B(\lambda)=\min_{\pi\in\Delta(\mathrm{codes})}\max_u
\mathbb E_{c\sim\pi}\big[e_c(u)+\lambda z_c(u)\big],
\qquad
F_B(s)=\sup_{\lambda\ge0}\{L_B(\lambda)-\lambda s\}.
$$

A shared draw selecting a deterministic code may be made before the packet and stored in the controller; the decoder therefore knows it. Equivalently, by finite minimax and linear programming duality,

$$
F_B(s)=\sup_\mu\min_{\pi:\mathbb E_{\mu,\pi}z\le s}\mathbb E_{\mu,\pi}e .
$$

The two suprema over $\lambda,\mu$ commute. A never-request code makes the constraint feasible; finite LP duality includes $s=0$. This is a **single-packet** game; no policy trees of unbounded length are searched. It can still be computationally large. $F_B$ is nonnegative, nonincreasing, convex, at most one, and zero for $s\ge1$.

**Theorem.** Write $\gamma=1-1/m$, $p=\min(\kappa,\gamma)$ and $d=\min(\beta,\gamma)$. Then

$$
\boxed{ V_{\rm bank}=p F_B(a/p), \qquad V_{\rm fin}=p F_B(a/d). }
$$

Thus the exact equality criterion in this model is $F_B(a/p)=F_B(a/d)$. In particular there is no extra price of finite-state accounting when $\beta=\kappa$. With a known mode path and a free regime oracle the per-packet problem instead costs zero; merely distinguishing the last observed mode does not give such an oracle.

For a fixed task alphabet and rational costs the bank construction uses $O(\log T)$ persistent bits through tick $T$, plus fixed code-selection storage. Conversely any uniform improvement by a fixed positive amount over $V_{\rm fin}$ for all large $T$ requires $\Omega(T)$ distinct reachable boundary states *through* $T$, hence at least $\log_2 T-O(1)$ bits. That lower bound counts all persistent state, not necessarily a designated counter.

## 3. Converse: a silent prefix has a price

It suffices to consider $\kappa\le\gamma$ and use $p=\kappa$: for larger $\kappa$, the class with performance cap $\gamma$ is a subset and the finite-state upper bound below still achieves $\gamma F_B(a/\gamma)$.

Take $w=T^{2/3}$, $L=\lfloor(pT-w)/\gamma\rfloor$ for large $T$, and $N=T-L$. Start with $N$ quiet ticks at $\theta_0$ with fixed packet and query. During the remaining $L$ ticks take modes independently uniformly and take pairs $u$ independently from the finite-game dual distribution $\mu_\lambda$ at any fixed price $\lambda\ge0$, all independent of each other and of the controller. This prior is fixed **before** the run, not chosen separately for each private state. The change indicators in the suffix have conditional chance $\gamma$ given the entire past, so they are i.i.d. Bernoulli. With probability $1-o(1)$, every suffix prefix of length $j$ has at most $\gamma j+w$ changes (for example, a union bound with Hoeffding). On this good event all performance caps hold since $(\gamma-p)j+w\le pN$. Sequences can be extended by keeping the final mode fixed.

On each suffix tick any first choice misses with probability $\gamma$, independent of the packet, choice, code and past. Conditional on a miss the revealed mode is uniform over the other $m-1$ possibilities. A hypothetical reader can simulate exactly that response using only the label, query and controller, with fresh randomness. After fixing its coins this is an ordinary fallback code, including any data-dependent choice of first action. Thus

$$
\mathbb E[\text{suffix loss}+\lambda A_{\rm suffix}]\ \ge\ L\gamma L_B(\lambda).
$$

Here and below extend the policy arbitrarily on out-of-class histories, issuing at most one extra read per tick. The loss and payment allowances for the bad event cost at most $(1+\lambda)L\,o(1)$; no conditioning on the good event was used to simulate misses.

For the bank, $A_{\rm suffix}\le aT$ on good paths. For a finite controller with $S$ states put

$$
h=\left\lceil\frac{(\gamma-\beta)_+L+w}{\beta}\right\rceil \le N .
$$

Any realized quiet prefix can be shortened, **retaining its first $h$ ticks**, to a quiet prefix of length at most $h+S-1$ reaching the identical boundary state. Delete cycles in the remaining quiet state path. For stochastic kernels the resulting path is supported: transitions and suffix behavior depend on the current state, not a free clock or inaccessible past random tape. The shortened suffix still satisfies the *safety* drift cap since $\gamma j+w\le\beta(h+j)$; it need not satisfy the performance cap. The original suffix payments can therefore be at most

$$
A_{\rm suffix}\le a(L+h+S-1).
$$

This is why a broader safety contract matters. It uses the cap on a different, shorter, supported input path, not an assumption that a finite-state controller must approximate a particular token bucket. With rational finite inputs and finite outputs, pathwise safety can equivalently be imposed almost surely for each fixed finite trajectory.

Since $L\gamma/T\to p$ and $(L+h)/T\to p/d$, division by $T$ gives the lower bounds $pL_B(\lambda)-a\lambda$ and $pL_B(\lambda)-(p/d)a\lambda$. Take the supremum over *fixed* $\lambda$ after the limit. If the state count through $T$ is $S_T$ instead, the second bound simply loses $a\lambda S_T/T+o(1)$. When the improvement is strict, choose a finite price within half the required improvement of the supremum. This forces $S_T=\Omega(T)$ (if $a\lambda=0$ the improvement is impossible).

## 4. Realization: change the code using a virtual debt

For $s=\min(1,a/p)$ or $\min(1,a/d)$ as appropriate, consider an epoch of at most $b$ **misses**. Use $Q=0$ initially and $\eta=1/\lceil\sqrt b\rceil$. Before each record choose a mixed code minimizing $L_B(\eta Q)$, independently of the current prediction draw. On a miss form its intended request $z$; update $Q'=(Q+z-s)_+$ even if hard accounting refuses it. Only a request, not the true loss, is needed for this learning rule. If refused, an arbitrary ordinary answer adds at most one to intended loss. On a hit there is no charge or update to $Q$.

For an oblivious packet list with a fixed set of miss times (the predictors below do not depend on code draws), the conditional inequality is

$$
\mathbb E[e\mid\text{past}]+\frac{\eta}{2}\mathbb E[Q'^2-Q^2\mid\text{past}]
 \le F_B(s)+\eta/2.
$$

Indeed $Q'^2-Q^2\le2Q(z-s)+1$ and $L_B(\eta Q)-\eta Qs\le F_B(s)$. Hence over $r\le b$ misses the expected intended loss is at most $r(F_B(s)+\eta/2)$. Also $\mathbb E\max_{j\le r} Q_j\le2\sqrt{b(1+2/\eta)}$: stop the squared debt at first crossing $y$, sum its conditional drift bound $1+2/\eta$, then integrate the tail bound $\min(1,b(1+2/\eta)/y^2)$. Every prefix discrepancy $\sum(z-s)$ is bounded above by the corresponding debt. Thus the expected maximum positive discrepancy is $O(b^{3/4})$ uniformly in inputs.

**Bank.** Predict last mode. Its miss count at every prefix is $K_j\le pj$ on performance paths for $\kappa\le\gamma$. Run the debt algorithm in successive epochs of $1,2,4,\dots$ misses. Accumulate actual credit by adding $a$ each tick and paying one whenever requested and affordable. This guarantees the hard cap on *all* traces. The number refused through $T$ is the largest positive prefix excess of intended requests over $\lfloor aj\rfloor$, by the integer greedy admission recursion. Since $sK_j\le aj$, its expectation is at most one plus the sum of the epoch maximum discrepancies, $O(T^{3/4})$. Summing the intended loss bounds gives the bank result without knowing $T$. The rational counters, epoch lengths and debt use $O(\log T)$ bits; the code index is from a fixed finite set. For rational games the LP at a rational price can be solved by fixed-dimension basis enumeration with $O(\log T)$-bit rational entries (constants depend on the whole task); this is not a polynomial-time promise in $B$ or input alphabet size.

**Finite controller, $\beta<\gamma$.** Predict last mode. Split time by groups of $b$ misses, with an arbitrary large but fixed $b$. Issue no extra reads in group one and admit at most $\lfloor sb\rfloor$ in each later group. During group $j$ the total spent is at most $(j-1)sb\le sK_t\le s\beta t\le at$ on safety paths. Run one debt epoch per group; all denied requests in a completed paid group have expected count at most $O(b^{3/4})+1$. The first and last groups cost at most $2b$ in total. This gives $J\le pF_B(s)+O(b^{-1/4})$.

**Finite controller, $\beta\ge\gamma$.** Use groups of $b$ ticks, paying zero in the first and at most $\lfloor ab\rfloor$ in each subsequent one. This is safe on every path. A fixed block must handle a wholly unpredictable local burst but should also do well on quiet inputs. Before each tick choose the uniform predictor with probability $v$ and otherwise predict the last mode. Initially $v=0$ in each block. With switch indicator $k\in\{0,1\}$, update
$v'=\mathrm{clip}_{[0,1]}(v-\eta(\gamma-k))$.
The conditional expected miss cost is $k+v(\gamma-k)$. Squaring distances to either constant comparator $v_*\in\{0,1\}$ telescopes to give
$\mathbb EM\le\min(K_{\rm block},\gamma b)+O(\sqrt b)$ for the block miss count $M$. The distribution is a sum of independent Bernoulli variables on each fixed mode sequence, since $v$ updates only from the actual switches. Consequently $\mathbb E(M-\gamma b)_+=O(\sqrt b)$ by the variance bound $b/4$. Apply one debt epoch to the misses in this time block. The expected denials are at most $O(b^{3/4})+1+s\mathbb E(M-\gamma b)_+$, since $s\gamma\le a$. Summing, using both comparator bounds and then sending $T\to\infty$, gives $J\le pF_B(s)+O(b^{-1/4})$. In either finite case only finitely many counter and action states are needed at fixed $b$. Taking the infimum over $b$ finishes the proof; we do **not** claim a single optimal finite machine attains it.

## 5. A strict value of representation updates, not just better accounting

Take a packet with three possible classes $0,1,2$, one classification task, $B=1$, wrong-answer costs $(1,1,1/5)$, and $s=1/4$. This can be embedded as a query to classify the current item after its feature record vanishes. Let $c=1/5$. Code A separates 0 and 1, sacrifices 2, and never requests. Code B isolates class 2 and requests on its other label. At price $\lambda$ mix A with probability $\lambda/(\lambda+c)$, B otherwise. Every class costs at most $c\lambda/(c+\lambda)$ including the price. Subtracting $\lambda/4$ leaves at most $c/4$ by $(\lambda-c)^2\ge0$. At $\lambda=1/5$ the prior $(1/4,1/4,1/2)$ gives cost at least $1/10$ for **every** deterministic encoder/decoder pair. Thus $F_1(1/4)=1/20$.

Compare a *content-independent representation schedule*. Its encoding maps $x\mapsto m$ may be arbitrary, may change over time, and may depend on a clock, private randomization and a mode path, but the law of its sequence of maps on a fixed mode path may **not** change with past packets, past decoder requests or feedback about their content. The encoder still sees $x$ and applies any selected map to it. Randomized encoders can be viewed by fixing common coins as deterministic maps of $x$. The decoder may adapt and even know the test prior; only what crosses the cut is limited. This restriction is not imposed on the main theorem.

In the fair suffix let $r$ be the fraction in expectation of these maps isolating 2 from $\{0,1\}$. It is common to the following two tests because mode distributions coincide and the schedules are content-independent. At price $1/5$, prior $(1/7,1/7,5/7)$, scalar risk is at least $1/7-3r/35$. At price $1/2$, prior $(1/2,1/2,0)$, it is at least $r/2$. For the first inequality each class has weighted error mass $1/7$; a non-isolating ambiguous label either incurs that much or pays at least that much to request. Isolating 2 leaves the heavy pair costing at least $2/35$. For the second, the heavy pair shares a label whenever 2 is isolated. These inequalities also hold with arbitrary adaptation by the decoder conditional on prior history. Subtract the corresponding price times $s=1/4$ in the suffix converse. The larger lower bound is at least

$$
\min_{0\le r\le1}\max(13/140-3r/35,\ r/2-1/8)=5/82>1/20,
$$

with intersection $r=61/164$. Multiply both values by $p$. This applies to the bank with $a/p=1/4$ and separately to the finite class with $a/d=1/4$. A fixed gap of at least $9p/820$ remains even against time-varying **oblivious encodings**, not just an unchanging decoder. The update rule uses only its own query request history; it need not be told which guessed outputs were wrong.

## 6. Many bits: where zero error moves

For arbitrary $x\in\{0,1\}^n$ and an index $i$ revealed after the seal, answer $x_i$ with zero-one error. Set $B=\lfloor nR\rfloor$. Then for $0\le s<1$,

$$
\lim_{n\to\infty}F_B(s)=(1-s)h_2^{-1}\left(\left[1-\frac R{1-s}\right]_+\right)
$$

where inverse entropy is taken on $[0,1/2]$; at $s=1$ take zero. Take the long-time limit for each task size **first**. This neither charges a large shared seed to the record label nor calls it free.

For the lower bound take uniform independent $X,I$. Conditional on the shared code index and label, each coordinate is either requested or guessed. If average request probability is $z$ and average wrong-without-request probability is $e$, conditional entropy subadditivity and binary error entropy give $B/n\ge(1-z)(1-h_2(e/(1-z)))$. If the conditional error exceeds $1/2$ the claimed lower bound is already true. The RHS inversion is nonincreasing in allowed $z$; use $z\le s$ and the dual formula above.

For achievability, reserve roughly $sn$ erased positions and Hamming-cover the others. For a block of length $\ell$ and radius $\lfloor D\ell\rfloor$, a uniform independent list of $\lceil(\ell+1)2^\ell/\mathrm{Vol}\rceil$ centers covers with positive probability by a union bound, where $\mathrm{Vol}=\sum_{j\le\lfloor D\ell\rfloor}\binom{\ell}{j}$. Thus the log list size is $\ell(1-h_2(D))+o(\ell)$ for $0<D<1/2$. Use $\ell=\lfloor\log_2 n\rfloor$ and repeat the same codebook on disjoint blocks, keeping a short tail exactly. Rotate the whole record by a uniform private offset independent of $x$, and XOR every retained full block with the **same** uniform $\ell$-bit dither before encoding, undoing it during decoding. These shared seeds occupy $O(\log n)$ extra boundary bits. Every fixed query position is then uniformly distributed over relative positions, with a uniform masked block at each; the error bound holds for every fixed input and index, not merely under uniform data. Choose $D$ slightly above the inverse-entropy target to fit the rate and let the slack vanish. Endpoint $R=0$ uses random request with probability $s$ and a fair guess otherwise; if $R>1-s$, store all non-erased positions, and the equality endpoint follows by continuity with arbitrarily small distortion. No large pre-existing random mask is necessary.

At $\kappa=1/4,\ \beta=1,\ a=1/16,\ m=2$, the asymptotic vanishing-error sealing threshold is $3/4$ with an expanding ledger versus $7/8$ without it. At $R=3/4$ the finite-state limit is approximately $0.00443028$. A fixed finite controller with narrow safety $\beta=\kappa$ recovers threshold $3/4$. This is not a finite-length, zero-mistakes promise.

## 7. Scope and tests

* The finite-state impossibility counts every external credit balance, writeable environment trace, random seed and elapsed-time signal. A free service that denies unaffordable requests can itself implement the ledger: when it preserves unlimited credit, the finite-state impossibility no longer applies to the agent plus service. Expected spending in place of pathwise prefix spending also invalidates the path-shortening proof.
* The calculation needs verifiable misses and exact second reads, and for multiple sensors it needs mode telemetry. A noisy valid read, untagged invalid values, or physically destructive calibration is outside the theorem. Neither shuffled text nor repeated reads of an old table are new experiments. A real EM validation would require independently switchable, physically charged access and independently recorded readings.
* The model separates paid extra reads from data memory and boundary memory. It does not bound general peak compute, invent a universal energy law, or solve unrestricted long-term intelligence. The simple pilot prediction applies to a **synthetic** acquisition interface. The result is also a caution for controlled comparisons: an external admission gate carrying a credit balance is a resource, even if its visible reply is one bit.

See [the prior prediction](PROTOCOL.md) and run the standard-library test script on Python 3.12:

~~~sh
python3 -B replay.py --certificates-only
python3 -B replay.py
~~~

The first command checks 128 scalar fallback codes, 66,066 binary forecast paths and 530 small support graphs, and finds the intended out-of-class violation. The full run adds 16 synthetic paths totalling 4,194,304 real generated 4,096-bit packets per compared policy. The ordinary, **non-optimal** cyclic omission code made 425 errors with the bank, 65,093 with the wide-safety fixed time blocks, 4,809 with in-class fixed miss blocks: rates 0.0101%, 1.5519%, 0.1147%. All audited prefixes obeyed their respective contracts; deliberately running the last policy on the all-switches all-requests path exceeded the broad cap at tick 1,093. These simulations concern a particular code and a stress generator, not an empirical proof of the minimax law. [Raw aggregates and all 16 roots](replay.json).

### Provenance and prior art

* The one-packet price game uses standard finite minimax; the debt argument is in the tradition of [Blackwell's approachability](https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-p.pdf) and [online projection](https://www.cs.cmu.edu/~maz/publications/ICML03.pdf). The forecast comparator is related to [Feder, Merhav and Gutman on individual sequences](https://ieeexplore.ieee.org/document/144706/). The formulas above are not a claim to have invented any of those ingredients.
* The binary case combines classical Hamming covering and random-access information bounds; see [Shannon's fidelity criterion](https://gwern.net/doc/cs/algorithm/information/1959-shannon.pdf) and [Nayak's treatment of random-access coding](https://www.math.uwaterloo.ca/~anayak/papers/Nayak99b.pdf). A physical finite battery is another resource model; compare [Shaviv, Nguyen and Özgür, 2016](https://ieeexplore.ieee.org/abstract/document/7551234/).
* Earlier repository packages address [an autonomous common horizon and compactness](https://github.com/20171806011/EM-FloatFormer/blob/0e8ada649196c3c04b3c36cd558af41c70191c71/research/lv5-resource-realization-dec14/autonomous/README.md), [reset-law uncertainty](https://github.com/20171806011/EM-FloatFormer/blob/9c4a810da73de1fd61c392933b8593f67aa3b8ef/research/lv5-pair-reset-robust-switch-dec14/README.md), and [late noisy threshold/parity tasks](https://github.com/20171806011/EM-FloatFormer/blob/0a4c7cef368a82c5580c97e3d7dd47e798f556e8/research/lv5-memory-measurement-exchange-dec14/README.md). The question here is a distinct conjunction: repeated new packets, exact prefix-safe spending, changing hidden modes, and the cost of retaining the ability to redeem old credits. No literature-priority claim is made.
