### W7. The sharp bounded-depth edge in the analog one-chip channel

The power exponent in W6 does not decide whether a small but vanishing advantage can still be obtained with **one** read. The answer contains a logarithm, even though the fixed-gap cost in W has no logarithm in the archive slack.

Return to analog W with one chip $Y=X+\sqrt s Z$ and $R,s>0$ fixed. Let $G_k(\varepsilon)=v-F_{k,0}(\varepsilon)$ for $k\ge1$, the best improvement over reading the requested side sample alone. There exist positive constants $c,C,c_1$ depending on $s,R$ such that for all sufficiently small $\varepsilon>0$,
$$
 c\,\varepsilon\log(e/\varepsilon)
 \ \le\ G_1(\varepsilon)\le G_k(\varepsilon)
 \ \le\ C(k+1)\varepsilon\log\!\frac{e}{(k+1)\varepsilon}
 \quad\text{if }(k+1)\varepsilon\le c_1 . \tag{12k}
$$
In particular the order is exact at **each fixed positive depth**. For improvement $\eta\le c\varepsilon\log(e/\varepsilon)$ one read suffices and is necessary for small slack. For $\eta/(\varepsilon\log(e/\varepsilon))\to\infty$ the required depth diverges. These conclusions concern a local target near $v$, not near $b$. We will need a scalar smoothing inequality.

#### From small information to small scalar posterior improvement

Let $X_0$ be a nondegenerate centered real Gaussian of fixed variance and $Y_0=X_0+N$, with independent real noise $N\sim\mathcal N(0,a)$ of fixed positive variance $a$. Let $U-X_0-Y_0$ be a Markov chain with arbitrary auxiliary $U$ admitting conditional distributions. Write $I=I(U;Y_0)$ in this proof. For all sufficiently small $I$,
$$
E|E[X_0|U,Y_0]-E[X_0|Y_0]|^2 \le C I\log(e/I) , \tag{12l}
$$
with the continuous convention at zero. The following proof keeps the Gaussian tail cost to one logarithm.

Write $\phi$ for the centered Gaussian density of $Y_0$. At a fixed value of $U$, write $p$ for its conditional density (a variance-$a$ Gaussian mixture), $r=p/\phi$, and $\delta=\int p\log r$. The average of $\delta$ is $I$. We first work at $0<\delta<\delta_0$ for a sufficiently small constant $\delta_0$. The case $\delta=0$ gives identical smooth densities by nonnegativity and strictness of KL. The squared Hellinger integral $\int(\sqrt p-\sqrt\phi)^2\le\delta$, by $-\log t\ge1-t$ applied to $\sqrt{\phi/p}$.

**Central region.** Choose a fixed large constant $K$, and $T\ge4$ satisfying $\phi(T)/T=K\delta$ (decrease $\delta_0$ after choosing $K$). The ratio on the left decreases to zero and $T^2\le C\log(e/\delta)$. Then
$$
1/2\le r(y)\le2\quad(|y|\le T). \tag{12m}
$$
To see this, $w=(p+\phi)/2$ is a mixture of the same variance-$a$ kernels. At $y$, write $b_X=(2\pi a)^{-1/2}\exp[-(y-X)^2/(2a)]$ for such a kernel with random center. With $b_*=(2\pi a)^{-1/2}$, differentiation, Cauchy–Schwarz and concavity of $t\log(b_*/t)$ give
$$
|w'|^2\le (2/a) w E[b_X\log(b_*/b_X)]
\le(2/a)w^2\log(b_*/w).
$$
Since $w\ge\phi/2$, $|\partial_y\log(w/\phi)|\le C T$ on the interval. If (12m) failed, $|\log(w/\phi)|$ would be separated from zero by an absolute constant at that point, hence also by half that constant on an adjacent inner interval of length $c/T$. There $(\sqrt p-\sqrt\phi)^2\ge c'\phi(T)$. Integration contradicts the Hellinger bound for $K$ large enough; none of these derivative constants depend on $K$. This proves (12m).

**Interior derivative estimate.** Define $f=(p-\phi)/\sqrt{\phi}$, using the entire Gaussian square root in complex arguments. On $[-T,T]$, $\int |f|^2\le C\delta$ by (12m) and Hellinger. Both the mixture and $f$ are entire: on each bounded complex disk the kernel and every fixed derivative are dominated uniformly in the center by a polynomial times a decaying real Gaussian. Alternatively expand around any real center, where absolute power sums on a fixed disk are dominated by $C\exp[-(y-X)^2/(2a)+C|y-X|]$. For $z=y+\mathrm{i}t$ and $|y|\le T$,
$$
|f(z)|\le C\sqrt{\phi(y)}\,e^{C t^2}
$$
because $|p(z)|\le p(y)e^{t^2/(2a)}$, the marginal Gaussian has the analogous bound, and $|\sqrt{\phi(z)}|\ge\sqrt{\phi(y)}$.

We show that
$$
\int_{|y|\le T-1/T}|f'(y)|^2\,dy\le C T^2\delta . \tag{12n}
$$
Cover the positive half by the intervals $[T-2d,T-d]$ for $d=T/2,T/4,T/8,\ldots$ down to the first $d\le1/T$, and reflect for the negative half. Thus $Td>1/2$ except possibly equality, which is harmless. In an interval with midpoint $c$ use the larger real interval $I_d$ of radius $3d/4$ and the complex circle of radius $d$ about $c$. These lie within the central real strip, with $T-|\operatorname{Re}z|\le 5d/2$ there. Thus the circle bound is
$$
\sup_{|z-c|=d}|f(z)|\le C\sqrt{\delta T}\,\exp(C T d).
$$
This follows from $\phi(T)=K\delta T$ by expanding the Gaussian exponent and using $d\le T/2$. Truncate the Taylor series at degree $m=\lceil C_1 T d\rceil$. On $I_d$ its remainder $f-P$ and $d(f'-P')$ are bounded in magnitude by $C\sqrt{\delta T}\,e^{-T d}$ for a fixed sufficiently large $C_1$. Indeed the circle bound times $d^{-j}$ bounds the coefficient of degree $j$ by integrating against the opposite harmonic. Sum the geometric tails with ratio $3/4$, including the factor $j$ for the derivative; $C_1$ absorbs the growth and polynomial prefactor.

For a polynomial of degree $m$ on $[-1,1]$,
$$
\int_{-1}^1(1-x^2)|P'|^2\,dx\le m(m+1)\int_{-1}^1|P|^2\,dx .
$$
The operator $-((1-x^2)P')'$ is symmetric by integration by parts with zero boundary weight, preserves each degree filtration and has leading multiplier $j(j+1)$ on degree $j$. Orthogonalizing $1,x,\ldots,x^m$ therefore gives eigenpolynomials with just these multipliers: the image is orthogonal to all lower degrees. Expand $P$ in this basis. Rescaling shows that on the original interval of radius $d/2$, the integral of $|P'|^2$ is at most $C T^2\int_{I_d}|P|^2$, because the rescaled weight is bounded below and $m/d\le C T$. Incorporating the two Taylor errors bounds the integral of $|f'|^2$ there by
$$
C T^2\left(\int_{I_d}|f|^2 +\delta T d\, e^{-2 T d}\right).
$$
Here $1/d\le2T$ was used for the derivative remainder. The enlarged intervals have bounded overlap: distance from their corresponding outer endpoint $\pm T$ is between $3d/4$ and $9d/4$. The sum of $T d\,e^{-2Td}$ along either geometric list is bounded by an absolute constant (read from the smallest $d$ upwards). Summing proves (12n).

**Conclusion of (12l).** The mean difference at $y$ is $a\,\partial_y\log r(y)$ by differentiating the two real Gaussian convolutions. On $|y|\le T-1/T$, (12m) gives
$$
\int p\,|\partial_y\log r|^2
\le C\int\left(|f'|^2+T^2|f|^2\right)
\le C\delta\log(e/\delta)
$$
with the first two integrals restricted to this inner interval, using $r=1+f/\sqrt\phi$. Its complement has conditional probability $\le C\delta$: use $p\le2(\sqrt p-\sqrt\phi)^2+2\phi$ and the Gaussian tail bound $C\phi(T-1/T)/(T-1/T)\le C'\phi(T)/T$, obtained by integrating the derivative of the Gaussian. If $\delta\ge\delta_0$ put the entire conditional law into this exceptional set. The total exceptional probability is $O(I)$. Under the actual joint law both conditional means have a bounded exponential moment of their squares by Jensen and the Gaussian marginal. Thus on any event of probability $p_0$ their squared difference costs at most $C p_0\log(e/p_0)$ in expectation: condition the exponential bound on the event and use Jensen again. Finally average the central bound by concavity of $t\log(e/t)$ on $[0,1]$, using $\delta 1_{\{\delta<\delta_0\}}$ with mean at most $I$. This proves (12l). $\square$

For the normalized proper complex additive Gaussian channel of W (first apply J0 for a general correlated pair) the same result holds, with possibly larger constants. For the real part use the auxiliary $(U,\operatorname{Im}Y)$ against $\operatorname{Re}Y$, and conversely for the imaginary part. The extra measurement is independent of that component measurement before seeing $U$. The conditional Markov property holds here since the real and imaginary receiver noises are independent of each other, $X$ and $U$. Each information is bounded by $I(U;Y)$ by the chain rule. The conditional mean without $U$ uses only its own axis. Sum the two inequalities.

#### Adaptive lower bound on the number of reads

As in W1 the full cap implies $\ell=I(W;Y^n)/n\le\varepsilon/b+o(1)$. For each uniform question $J$ independently reveal to an enhanced decoder the sample $Y_J$ and a subset $S_p$ of the remaining samples with iid inclusion probability $p=k/(k+1)$. The chain rule in uniform random order gives
$$
\ell=\int_0^1 E_{J,S_t} I(W,Y_{S_t};Y_J)\,dt .
$$
The identity is the predecessor argument of Q4d using marginal independence of the $Y_i$; the information inside is for fixed indices. The integrand is nondecreasing. Hence $U=(W,S_p,Y_{S_p},J)$ has $I(U;Y_J)\le(k+1)\ell$, since the subset and index themselves are independent of $Y_J$. Also $U-X_J-Y_J$ by the noise law. Apply (12l) and its complex extension. The improvement available with these data is at most $C(k+1)\ell\log(e/((k+1)\ell))$ in the indicated small range.

Pad each original adaptive path to touch exactly $k$ distinct **nontarget** rows, using deterministic unused addresses after the original calls if necessary ($n>k$). The enhanced observer attempts to follow the path, using $Y_J$ directly when needed and checking the mask at each new nontarget address. If any check fails, including a padding check, return $Y_J/(1+s)$; otherwise return the original local decision. Given the entire original data and tape, the event of success is that a fixed set of $k$ addresses is present, hence has probability $p^k\ge e^{-1}$. Thus the original improvement times $p^k$ is achieved in this experiment; no conditioning bias from adaptive success remains. Take the length limit and choose $c_1$ small. This proves the last inequality of (12k).

#### One read attains the logarithmic improvement

A high-frequency test of an auxiliary, made locally decodable without side reads, is more efficient in this regime than simple time sharing. Take $a=c_2\varepsilon$ with small fixed $c_2>0$, $R'=R-2a>0$ and
$$
V=X+N',\quad N'\sim\mathcal{CN}(0,r),\quad
r=\frac{v}{e^{R'}-1},\qquad
M=Y/(1+s).
$$
Take the added noise independent. Given $V$, draw a sign $T$ independently of everything else with conditional mean $\cos(\omega\operatorname{Re} V)$, where
$$
\omega^2=\frac{2\log(1/a)}{v+r},\qquad A=e^{-(v+r)\omega^2/4}=\sqrt a .
$$
The full conditional risk from $Y,V$ is $v e^{-R'}$ by completing the square, at most $b+\varepsilon/2$ for small $c_2,\varepsilon$. Also $I(X;V)-I(Y;V)=\log((v+r)/r)=R'$. Conditional on $Y$, $X-M$ is independent centered proper Gaussian of variance $v$. Integration of the Gaussian characteristic function gives
$$
E[T|Y]=A\cos(\omega\operatorname{Re} M),\qquad
E[(X-M)T|Y]=-\tfrac{v\omega}{2} A\sin(\omega\operatorname{Re}M).
$$
For example the characteristic function of a real variance-$b_1$ Gaussian has derivative $-b_1 t$ times itself by integrating by parts and initial value one; the second identity uses that derivative on the real part of $X-M$. Comparing the sign conditional law to a fair sign and using KL bounded by chi-square as in (12g) gives $I(Y;T)\le A^2=a$. The conditional regression of $X-M$ on $T-E[T|Y]$ is exact since the sign is binary. Its squared norm is
$$
E\frac{|E[(X-M)T|Y]|^2}{1-E[T|Y]^2}
\ \ge\ \frac{v^2\omega^2 a}{8}
\big(1-e^{-\omega^2/(1+s)}\big)
\ \ge\ c\,\varepsilon\log(e/\varepsilon)
$$
for small $\varepsilon$, since $\operatorname{Re}M$ has variance $1/[2(1+s)]$. This is the desired improvement if $T$ is available from the index and $V$ is decoded only at full read.

**Operational justification.** We give the details, since sending an iid sign word literally would generally violate the rate. Temporarily use finite partitions $A_0,B_0,V_0$ of $X,Y,V$, and the auxiliary law
$$
P(X,A_0,B_0)\,P(T,V_0|A_0).
$$
The same symbols $X,A_0,B_0$ in this display have their original joint law. Given $A_0^n$, select $T^n$ with the exponential clocks of Q4b on its conditional product kernel; send its **rank** in clock order relative to the marginal product law $P_T^n$, up to a cap of $\lceil e^{n(I(A_0;T)+\xi)}\rceil$, with one overflow flag. This is a function of the encoder data and public table alone; the decoder can unrank without side information. With independent clocks conditional on that selected word, choose $V_0^n$ from the product kernel given $A_0^n,T^n$ and bin for decoding with $T^n,B_0^n$ at rate $I(A_0;V_0|B_0,T)+2\xi$. Use the second comparator $P(V_0|B_0,T)$ under this **resampled finite auxiliary law**. Analyze both races with the true selected first word, even on a first overflow, averaging over independent clocks, not conditioning on first success; union-bound the two failures. Both failure probabilities vanish: in the first rank formula use the information density $\log[p(T|A_0)/p_T]$, in the second use $\log[p(V_0|A_0,T)/p(V_0|B_0,T)]$. The iid sums divided by $n$ converge in probability to their means by finite variance at fixed partitions. The expected-rank bound conditional on a typical winner and Markov give the first overflow bound and a high-probability rank below $e^{n(I(A_0;V_0|B_0,T)+\xi)}$ for the second; first matching bin then succeeds except for the union bound $e^{-n\xi}$ and atypical events. Words of zero probability can be left out of their clock races. Use bounded decisions and defaults so vanishing failures cost $o(1)$ in risk. The local reader uses only the first rank and the requested side sample. Before the arbitrarily small rate margins the sum rate equals
$$
I(A_0;T,V_0)-I(B_0;V_0|T)
\le I(X;V)-I(B_0;V_0)+I(B_0;T)
$$
by the Markov structure, data processing on the original $(A_0,T,V_0)$ marginal, and the chain rule.

For fixed side and auxiliary partitions, refining $A_0$ makes the displayed finite auxiliary law agree in the limit with the original joint law on the needed variables. Indeed resample $X'$ independently given $A_0$. Then $E|X-X'|^2\to0$ by approximation with bounded rectangular representatives. Couple $V'=X'+N'$ with $V$ using identical fresh noise and the signs by identical uniform draws. Label mismatches vanish since Gaussian rectangular boundaries have probability zero and the conditional sign probability is continuous. This gives convergence of all finite mutual informations on the right and of bounded-decision risks by Cauchy–Schwarz. Now refine the $B_0,V_0$ rectangles. On the original law $I(B_0;T)\le I(Y;T)$ and $I(B_0;V_0)\to I(Y;V)$. For the latter, split Gaussian density versus product density into rectangles. On each growing compact the likelihood ratios are bounded and continuous; cell averages thus recover the integral of the ratio times its log on fixed compact boxes with aligned edges. The remaining contribution is bounded **below** by minus the product-law tail mass divided by $e$, since $x\log x\ge-1/e$. Data processing gives the other direction. Gaussian log ratios are integrable under the joint law. The two conditional predictors above can be approximated by bounded decisions on these refined partitions: clip and restrict to large compacts, where the Gaussian linear predictor and sign regression are continuous with the sign variance at least $1-a$. Choose the fine side and auxiliary partitions first, then the source partition and the coding margins.

The limiting rate is at most $R'+I(Y;T)\le R-a$. Using the available strict rate and full-risk margins and retaining, say, half the sign improvement proves the first inequality of (12k). The zero-read impossibility for any improvement near $v$ follows from W1. This proves W7. The frequency parameter here defines a mathematical coding test, not an extra physical carrier observation. $\square$
