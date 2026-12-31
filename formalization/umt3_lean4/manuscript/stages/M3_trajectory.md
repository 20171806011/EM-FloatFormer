### H5. One long record: phase-staggered cyclic spectra without circular wrap

The repeat bridge in I3 is not the only route from data to H2 and I6. Here is a **single-trajectory** result for samples of a periodically correlated process. In particular a linearly filtered record need not be recast as independent circular packets. Fixed alignment, summability and statistical assumptions still matter.

#### What is averaged

Use a discrete two-coordinate record $Y_t$ (possibly $(y_t,\bar y_t)^\top$), with a known integer period $T\ge2$ of all its joint moments through order four: simultaneous translation of all times by $T$ preserves the moments. A multiple of the true period suffices. The origin may be arbitrary but is fixed throughout. Let $p=2$ or $4$, choose one scalar coordinate in each slot, take the positive slots first and conjugate the last $p/2$, using signs $\epsilon_j$ as in H1. Use frequencies $f_j$ with cycle $\xi=\sum_j\epsilon_j f_j\in (2\pi/T)\mathbb Z$ modulo $2\pi$. For a lag tuple $\ell$ set $\ell_p=0$, $d(\ell)=\max_j\ell_j-\min_j\ell_j$. Denote by $\kappa_t(\ell)$ the joint cumulant at times $t+\ell_j$ and put
$$
c^\xi(\ell)=T^{-1}\sum_{t=0}^{T-1}e^{-i\xi t}\kappa_t(\ell),\qquad
S_p=\sum_\ell c^\xi(\ell)e^{-i\sum_j\epsilon_j f_j\ell_j}.
$$
Assume $\sum_\ell|c^\xi(\ell)|<\infty$ at the selected cycles. This is precisely the infinite discrete-stream spectrum in H1, not a product of random infinite Fourier values.

At a window length $b$, form **local-time** Fourier words
$$
Z_{a,f,b}=b^{-1/2}\sum_{u=0}^{b-1}Y_{a+u}e^{-ifu}.
$$
Take the order-$p$ cumulant of the specified components of these words from a common window, with the same conjugations, denoted $K_{p,b}(a)$ at start phase $a\bmod T$. One must subtract products of second moments **within each phase**, even if just one cyclic coefficient is desired. Define
$$
D_{p,b}=b^{p/2-1}\,\frac1T\sum_{a=0}^{T-1}e^{-i\xi a}K_{p,b}(a),\qquad
D_p^\triangle=2D_{p,2B}-D_{p,B}.
$$

**Theorem H5 (flat interior, tapered exterior).** With the same physical frequencies at both scales,
$$
\begin{split}
D_{p,b}&=\sum_\ell (1-d(\ell)/b)_+ c^\xi(\ell)e^{-i\sum_j\epsilon_j f_j\ell_j},\\
|D_p^\triangle-S_p|&\le T_p(B):=\sum_{d(\ell)>B}|c^\xi(\ell)|.
\end{split}\tag{41}
$$
Thus the combination is exact even at finite $B$ if the relevant lag spans are at most $B$. Independent stationary noise through the specified orders, including non-Gaussian colored noise, contributes **exactly zero** at nonzero cycles already in each population $D_{p,b}$, without assuming independence of neighboring samples. The two-scale operation also allows a differentially smooth estimator: linear combinations of sample cumulants are real polynomials in the window data and their conjugates. Median variants below are piecewise smooth.

**Proof.** Expand the cumulant by multilinearity. Set $u=u_p$ and $\ell_j=u_j-u$. The slot phases give $e^{-i\xi u}e^{-i\sum_j\epsilon_j f_j\ell_j}$. Including $e^{-i\xi a}$ and averaging over all start phases gives $c^\xi(\ell)$ since $a+u$ ranges over a complete period. There are exactly $(b-d(\ell))_+$ allowed $u$. This proves the first formula, with one net factor $1/b$ from the normalization. Subtracting the two weights gives one for $d\le B$, $2-d/B$ for $B\le d\le2B$ and zero afterwards. This proves (41) by triangle inequality. For stationary noise the sum over phases of its cumulant is zero after modulation, by the geometric sum. It is enough that the **selected cyclic cumulant** be summable; a stationary contribution that cancels here can still preclude concentration. No lag is evaluated by wrapping the last recorded sample to the first. $\square$

#### A simultaneous finite-sample budget

Take $B$ a multiple of $T$. For $b=B,2B$ use windows starting at $j(b+1)$ for $0\le j<mT$, enough samples being $N\ge mT(2B+1)$. Then $j\bmod T$ gives the actual start phase, with $m$ windows per phase. Windows at different scales may overlap. At each phase form the usual plug-in cumulants, centering each slot by its empirical mean there. Do not pool phases before centering or computing cumulants.

For the proof, subtract the true phase means from all slot variables first; this does not change the sample or population cumulant. Write $M=\sqrt{\max(1,B_8)}$ for a bound from the eighth absolute moments $B_8$ of these **centered normalized Fourier components**. This moment assumption is about the actual window lengths, not the per-tick marginal alone. For each requested scalar cumulant at each scale and phase take the product over every nonempty subset of its centered slots. Denote the number of such scalar moments by $D$ (at most $15$ per fourth cumulant, counting duplicates is safe). For each such product sequence $V_i$ over same-phase windows assume
$$
\max_i\sum_{j=1}^m |E[(V_i-EV_i)\overline{(V_j-EV_j)}]|\le \nu .
$$
Products use fixed slots and fixed frequencies across the $m$ windows. This assumption does not demand independence between the different statistics.

For $0<\delta<1$ put
$$
\begin{split}
z&=\sqrt{\nu D/(m\delta)},\qquad
a_2(z)=z+z^2,\\
a_4(z)&=z+4z(M+z)+3(2Mz+z^2)+12z^2(M+z)+6z^4 .
\end{split}
$$
Then, simultaneously on the measured list, with probability at least $1-\delta$,
$$
|\widehat D_p^\triangle-S_p|
\le T_p(B)+[2(2B)^{p/2-1}+B^{p/2-1}]\,a_p(z).
\tag{42}
$$

**Proof.** The mean of each product has squared estimation error in expectation at most $\nu/m$ by summing covariances. Markov and a union bound give the simultaneous raw bound $z$. True products have means of modulus at most $M$ by Hölder, and singletons have mean zero. For the centered second cumulant subtracting the product of the estimated means costs at most $z^2$. For the fourth, expand the centered product and the three centered pair products. In terms of uncentered sample averages the result is the fourfold average, minus the four singleton-triple and three pair-pair products, plus twice the six products of one pair and two singletons, minus six times the four-singleton product. The same formula holds in the population. Bounding the errors in that order gives exactly $a_4$. This argument analyzes the plug-in bias as well as fluctuation; it does not assume that sample cumulants are unbiased. Sum over phases and both scales and apply (41). $\square$

**Logarithmic list cost with independent groups.** If the $m$ windows of each fixed phase and length are independent, split them into $r$ disjoint equal groups of size $h=\lfloor m/r\rfloor\ge1$ (discard extras). For each cumulant take coordinatewise real and imaginary medians of the $r$ group plug-in cumulants **before** the phase transform. Use odd $r$ with $D2^{-r/2}\le\delta$. Then (42) holds with $a_p(z)$ replaced by $\sqrt2\,a_p(\sqrt{120M^2/h})$. Indeed the second moments of the at most 15 products are bounded by $M^2$ by Hölder. In each group the failure probability in the raw-moment argument is at most $15/120=1/8$. A majority of failed groups has probability at most $2^r(1/8)^{r/2}$ by independence and summing over subsets. A good majority controls both scalar medians; convert the two bounds to Euclidean error and union bound. For example the same-phase windows are independent for a causal finite moving average of independent innovations with maximum delay at most $B$, since their starts are spaced by $T(b+1)$ and $T\ge2$. Independence across phases or lengths is not used.

For either variant multiply an entrywise bound by the square root of the entry count to obtain a Frobenius bound. For a fourth block sliced into four pairings count four copies as in I6. These are probabilistic **input** budgets for (25), (31), (37) or (37a), not assertions that the resulting identifiability or error tests pass. The statistical terms alone do not include numerical error. Even a perfect stationary-noise cancellation in (41) need not produce a small (42).

#### Verifiable assumptions for linear filtering with memory

Here is one sufficient class, covering ordinary I/Q image maps by augmenting the inputs. Suppose the centered observed process is
$$
Y_t-EY_t=\sum_{l\ge0}H_l U_{t-l},
\quad
\sup_t(E\|U_t\|^8)^{1/8}\le A,\qquad h_0=\sum_{l\ge0}\|H_l\|<\infty ,
$$
where the $U_t$ are independent centered vectors with $T$-periodic laws. They can include stationary noise innovations as well as several independent modulated sources. Write $h_q=\sum_{l\ge q}\|H_l\|$ and $M_1=\max(1,8Ah_0)$. Then one may take
$$
B_8=M_1^8,\qquad
\nu=M_1^8+64 A M_1^7\sum_{q\ge1}h_q,\qquad
T_p(B)\le c_p A^p\,p\, h_0^{p-1} h_{B+1},
\quad c_2=1,\quad c_4=4.
\tag{43}
$$
Use the covariance bound when $\sum l\|H_l\|<\infty$; the other two bounds need only absolute summability.

**Proof.** For one fixed tap, expand the eighth absolute moment of a normalized window sum in four ordinary and four conjugated factors. By independence and centering, a contributing time pattern has no singleton, hence at most four distinct times. At most $8^8$ partitions and $b^4$ assignments per partition suffice. Hölder bounds each term by $(A\|H_l\|)^8$ before normalization. The factors $b^4$ cancel. Summing the resulting $L^8$ bounds by triangle gives $M_1$ for a slot and $8Ah_q$ for its tail from lag $q$. Products of at most four slots have $L^2$ norm at most $M_1^4$; replacing every filter by its truncation at delays $<q$ changes such a product by at most $4M_1^3\,8Ah_q$ in $L^2$ by telescoping, since truncated slots have the same uniform bound.

For two windows at start distance $d\ge b$, truncate just the later one at delays $<q=d-b+1$. Its earliest input is strictly after the earlier window. Thus the truncated product is independent of the earlier one. Cauchy–Schwarz on the centered covariance and the last estimate give the summand bound $32 A M_1^7 h_q$. Count each positive $q$ at most twice per row, and add the diagonal. For the lag estimate, a cumulant of the innovations vanishes unless all innovation times coincide by independence. In the surviving terms $\ell_j=l_j-l_p$ for filter delays $l_j$. Each term is bounded by $c_p A^p\prod_j\|H_{l_j}\|$ by Hölder and the pair subtractions. A span above $B$ requires at least one $l_j>B$. Sum over the exceptional slot and all delays, proving (43). Absolute summability justifies all series by finite truncation and the given moment bounds. $\square$

#### Cost, consistency and failure modes

With $O(B)$ selected scalar entries on the $B$-bin grid, use FFTs of length $B,2B$ and the **even bins** of the latter. With $T$ fixed the two scans cost $O(N\log(2B))$ including a fixed number of products per entry per window. Even sorting $r$ group estimates per phase and entry costs $O(T B r\log(2r))$, within $O(N\log(2N))$ if $r\le m$. Fixed off-grid lists admit direct sums in linear time. No such claim is made for a growing arbitrary off-grid list or the entire fourth grid. The ordinary estimator is real differentiable for fixed window choices; medians are locally a choice of one estimate in each real coordinate away from ties.

If $m=\lfloor N/[T(2B+1)]\rfloor$, the moments are uniformly bounded as stated, and lag tails vanish uniformly, (42) tends to zero at fixed confidence for a fixed list as $B\to\infty$ with $B^3/N\to0$ and uniformly bounded $\nu$. In this consistency statement $T$ is fixed. For $O(B)$ entries the corresponding conditions are $B^4/N\to0$ with the covariance bound, or $B^3\log(2B)/N\to0$ under the independent-group hypothesis **taking the smallest admissible odd $r$**, hence $r=O(\log(2D/\delta))$. In general the latter argument requires $B^2/h\to0$; a confidence constraint alone bounds $r$ below, not above. Indeed $r=m$ odd makes $h=1$ and every centered cumulant identically zero. Independent signs with powers $1+\tfrac12(-1)^t$ have a true alternating CAF of $1/2$ nevertheless. The implementation rejects singleton groups and subtracts a common window within each group before transforming, then centers; this algebraically redundant subtraction improves cancellation of large deterministic periodic means. The powers here are sufficient, not minimax lower bounds. The extra factor $B$ for fourth-order *spectral* error must not be dropped. Separating increasingly many lines may also require improving conditioning or smaller **stacked** error than entrywise consistency alone guarantees.

If a common time translation changes the chosen origin by $u$ ticks, $c^\xi$ for the translated record $Y_{t+u}$ gains $e^{i\xi u}$, a product of vertex phases which cancels from H2. The argument fails for drift or a period assignment not containing the true cycles. For example mixing two equally likely phases of a proper centered Gaussian scalar of variances $1\pm a$ gives fourth balanced cumulant $2a^2$, although each individual phase is Gaussian with cumulant zero. Treating those phases as one can create a false contrast. Likewise a random record-wide amplitude multiplying a periodic process may preserve its periodic moments but make the empirical products converge to amplitude-dependent limits: for independent unit signs times a single independent random positive factor, the empirical power equals that factor squared. No amount of window bookkeeping turns this example into independent repetitions.
