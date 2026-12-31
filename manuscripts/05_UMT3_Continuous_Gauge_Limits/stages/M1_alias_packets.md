### G8. A time-shift alias that changes the exponent

Here the unknown shift **actually mixes distinct source symbols**, with no change in the noise energy per matched degree of freedom. In particular the effect does not require varying the group dimension, adding independent pilot sensors, or spreading one symbol over $P$ otherwise unused chips.

#### Physical interpolation and signed aliases

Use $n=4q$ ticks, with unit clock spacing. At positions $4i,4i+1$ put a two-symbol packet for every $0\le i<q$. Partition the remaining positions $4i+2,4i+3$ in their natural order into packets of lengths $P=2^l,\ l\ge1$. Every tick carries an iid standard proper **source** symbol. The packet layout is public. The first two positions per four will be called the short lane. This is a designed waveform family, not an assertion about an unidentified protocol in an arbitrary crop.

In a packet let $\widehat X=F_P X$ be its unitary DFT in packet order. Choose bits $b_k\in\{0,1\}$ known to everyone and frequencies
$$
f_k=2\pi(k/P+2b_k),\qquad 0\le k<P .
$$
Within a guard of radius $1/4$ about the physical tick $a$ with packet index $j$, define
$$
x(a+t)=P^{-1/2}\sum_{k=0}^{P-1}\widehat X_k e^{i f_k(j+t)} .
$$
This is a genuine continuous-time waveform: extend the expression in each tick with a common smooth window equal to one throughout the guard and zero for $|t|\ge 1/2$. For instance integrate a positive smooth bump supported between $1/4$ and $1/2$, normalize the integral to fall from one to zero there, and reflect at zero. The separate terms join with zero derivatives. No assertion of ideal band limitation is made. The pulse windows allow nonconsecutive packet positions; $j$ is the packet index, not an unrecorded alteration of the physical clock.

A common delay $u\in[-1/4,1/4]$ induces the packet unitary
$$
U_P(u)=F_P^*\operatorname{diag}(e^{-if_k u})F_P.
\tag{13r}
$$
Indeed $e^{i4\pi b_k j}=1$ at integer packet indices. Thus $U_P(0)=I$ for **every** bit pattern, and $\|U_P(u)-U_P(u')\|\le6\pi|u-u'|$ by the exponential chord bound. The received tick is
$$
C_a=g e^{i(\phi+\omega a)} x(a-u)+Z_a ,
$$
with unknown $1\le g\le g_{\max}$, arbitrary phase and angular frequency, and iid proper post-gain noise of variance $s>0$. There is no separate pilot word. The source-only encoder sees the registered $X$ but none of the four nuisance parameters. The absolute target is $X_J$ as in G5. Require the same full and local caps uniformly and take the length limit first. All these statements concern **analog** observations.

At length two take $b_k=0$, so the vectors $(1,1)$ and $(1,-1)$ are eigenvectors with eigenvalues $1,e^{-i\pi u}$. For each larger $P=2^l$ use the signs of the first polynomial in the recursion
$$
A_0(z)=B_0(z)=1,\qquad
A_{l+1}(z)=A_l(z)+z^{2^l}B_l(z),\qquad
B_{l+1}(z)=A_l(z)-z^{2^l}B_l(z).
$$
That is, the coefficient of $z^k$ in $A_l$ is $(-1)^{b_k}$. The two halves do not overlap. For every $|z|=1$,
$|A_l(z)|^2+|B_l(z)|^2=2P$
by adding the two squares at each step. At $u=1/4$ the diagonal phases in (13r) are $(-1)^{b_k}e^{-2\pi i k/(4P)}$. Every matrix entry is therefore $A_l$ at a unit phasor divided by $P$, of squared modulus at most $2/P$ (the same bound is trivial at two). The exact alias at zero delay has become a dense **intersymbol** rotation. Both cases have unit singular values. This construction exploits a lack of a Nyquist restriction on the pulse shape, not an exact finite-dimensional continuous Weyl representation.

#### A fixed law of packet sizes

Fix $\alpha>0$. Of the $2q$ positions outside the short lane let the limiting **row fractions**, not packet fractions, be
$$
\pi_l=(1-2^{-\alpha})2^{-\alpha(l-1)},\qquad l=1,2,\ldots .
$$
One deterministic layout takes $\lfloor 2q\,\pi_l/2^l\rfloor$ packets of each length $2^l$ through $l=\lfloor(\log_2 q)/2\rfloor$ and fills the remaining even length with pairs. The rounding loss is $O(\sqrt q)$ rows before filling and the omitted limiting tail tends to zero by the geometric series. Thus for each fixed $L\ge2$ the limiting fraction of **all** rows in packets larger than $L$ is $\tfrac12 2^{-\alpha\lfloor\log_2 L\rfloor}$, between constant multiples of $L^{-\alpha}$.

**Theorem G8.** Write $h_*=\min(\varepsilon,\tau)$. For fixed $s,R,\alpha,g_{\max}$ and $0<\tau\le\tau_0<v-b$, sufficiently small $h_*>0$, the optimal worst-path read budget in this one-stream experiment satisfies
$$
\boxed{\displaystyle
K^*_{\mathrm{mix}}\asymp h_*^{-2}\log(e/\tau)+\tau^{-1/\alpha}.}
\tag{13s}
$$
With delay restricted to zero the second term is not needed. With a single common payload size $P=2^l$ instead of this tail (take $P\mid2q$ or fill fewer than $P$ terminal rows with pairs), the analog order for sufficiently small $\tau$ is $h_*^{-2}\log(e/\tau)+P$, uniformly in $P$ after the length limit. The full-read endpoint in all these cases is $b$.

At $\varepsilon=\tau\downarrow0$ there is a genuine **power change at $\alpha=1/2$**: the first term dominates for $\alpha\ge1/2$ including the logarithm at equality, and the second for $\alpha<1/2$. At fixed positive $\tau$ the first dominates. The register, ticks, variances and **ambient** action are the same with and without delay, but fixing the delay does remove one unknown. There are also comparisons with identical nuisance domains: replace the payload by flat guard pulses while keeping the short lane, or compare the two fixed shifts zero and $1/4$. It is the aperture needed to capture the column energy under a permitted shift that causes the extra cost. It would be incorrect to ascribe the exponent to a dimension of the gauge group.

**Lower bound.** At unit gain, zero phase and offsets we have W exactly, giving the first term and the full lower bound. At unit gain, zero carrier and phase and $u=1/4$ apply (13o) to the direct sum of (13r) placed at the known packet addresses. In every packet with $P>4k$ even the best $k$ raw probes see at most half of each column's energy. The limiting average unread energy is therefore at least $c_\alpha k^{-\alpha}$ for $k\ge1$. This forces the second term. For a single common $P$ the same argument gives a constant lower bound on excess when $k<P/4$, since half the ticks are payload. The maximum of the two costs bounds half their sum. By G7 the first term is necessary even at the fixed shift $1/4$ alone, as are the aperture cost and full lower bound. No estimation of $u$ is needed in this converse.


#### Proof of the matching upper bound

**Four reference probes in the short lane.** Apply (13e) to the $q$ groups of four ticks. Reserve **only the short pairs** of the selected groups as references. Use zero predictions at these $o(n)$ positions; the payload of those groups still carries ordinary data. On each reserved pair send a three-valued flag for the source vector lying within Euclidean distance one of $a_q(1,1)$, within one of $a_q(1,-1)$, or neither, where $a_q=(\log q)^{1/4}$. The balls are disjoint for large $q$. Each nontrivial flag has probability at least $\exp(-C\sqrt{\log q})$ by integrating the density over its ball of fixed volume. These flags cost $o(n)$ nats *in the worst case*. For every group $i$ use the first of its disjoint triples in (13e) with flags $+,+,-$, in that order. The probability that even one group fails is bounded by
$$
q\exp\{-\lfloor\sqrt q\rfloor\exp(-3C\sqrt{\log q})\}=o(1).
$$
Use clipped defaults on failure.

Read the first tick of each such pair and the second tick of the first pair. Write $A,B,C'$ for the phasors of the three first ticks and $A'$ for that of the additional tick (use unit fallback at zero). The four estimators are
$$
A^2\bar B,\qquad A'\bar A,\qquad C'A\bar B^2,\qquad
\Pi_{[1,g_{\max}]}\bigl(|C_{4(i+j)}|/a_q\bigr)
$$
for $e^{i(\phi+4i\omega)}, e^{i\omega}, e^{-i\pi u}, g$, respectively. Indeed the first two plus packets have no extra eigenphase and the minus packet has eigenphase $e^{-i\pi u}$. In the first product the offsets cancel by $2j-2j=0$; in the third they cancel by $3j+j-4j=0$. Thus the first two estimates raised only to powers at most three and multiplied give the ordinary phasors within the group. To recover the delay take a nearest point on the closed arc for $u\in[-1/4,1/4]$, breaking ties deterministically. The inverse is uniformly continuous there by the chord formula.

All errors tend to zero in probability uniformly over the nuisance and the **choice of group**. Conditional on the selected flags and reserved source, the departure of each reference from its stated noiseless model is bounded by $g_{\max}$ plus the modulus of its fresh noise, by unitarity on pairs. Each denominator scales at least as $a_q$ in the ideal model. Selection inspects no noises. We use convergence jointly on any bounded number of groups by a union bound, not a bound on the maximum noise of all $q$ groups.

**Converting a whole packet.** For an ordinary packet of length $P$ read its $P$ raw entries and at most $4P$ reference entries. Use the gain and phase estimates of the corresponding group for each tick. Divide out those estimated coefficients, and add fresh independent proper Gaussian noise of variance $s(1-\widehat g^{-2})$ at each tick. Apply $U_P(\widehat u)^*$ with a single estimate of delay for the packet, say that of its first tick. Use the same reference choices and simulated noises on repeats within a decoding operation. Conditional on all reserved symbols and their observations and the whole ordinary source, the recovered packet has exact noise covariance $sI$ and is proper Gaussian, with noises independent across disjoint ordinary packets. Its mean is
$$
U_P(\widehat u)^* D U_P(u) X^{(P)}
$$
where $D$ is diagonal with actual-to-estimated coefficient ratios. The deviation of this linear map from the identity in operator norm is at most $\|D-I\|+6\pi|\widehat u-u|$. This is bounded and tends to zero in probability uniformly for each fixed cap on $P$.

Consequently for any collection of such packets at public addresses with a fixed bound on their total row count, the joint law including the ordinary source, **W4 coding tape** and message is $o_q(1)$ in total variation from that using independent variance-$s$ observations of the ordinary symbols, uniformly over the nuisance. The private synthesis coins must be integrated out, not returned as extra variables of the comparison. Count the missing-triple event separately by its vanishing probability. Otherwise condition as above: the Gaussian KL is the squared mean discrepancy divided by $s$, and in expectation it tends to zero by independence of ordinary sources from references and their bounded second moments. Apply W3, average and discard unused coordinates. This comparison is **local to each finite code**, not to the entire growing record.

**Two cutoffs and packing.** Fix the two tolerances first. Choose a dyadic $L\asymp_{\alpha} \max(2,\tau^{-1/\alpha})$ so the limiting fraction with $P>L$ is less than $\tau/8$. Choose a finite dyadic $H\ge L$ so the fraction with $P>H$ is less than $h_*/8$. In the single-size case take $H=L=P$. Form two public lists of ordinary positions: packets of size $\le L$, and packets with $L<P\le H$. Keep each packet together in its list, which need not be physically consecutive. Ignore all larger packets. All ignored rows get the zero decision.

Take a finite W4 code with one chip per symbol, using tolerances $\varepsilon/4,\tau/4$, inner size $m=\lceil C h_*^{-2}\log(e/\tau)\rceil$ and sufficiently large **fixed** outer length $n_0$ divisible by $m$. The rate can be made strictly less than $R$ and the risks below $b+\varepsilon/2,b+\tau/2$ by the margins in (7), increasing $C$ if needed. Clip the decisions at a fixed sufficiently large level, using those margins. Repeat this code on consecutive $n_0$-row pieces in each list, discarding at most $2n_0$ terminal rows. No packet is split between lists. A packet can straddle codewords or contain discarded rows; include its **whole** observations when converting it. All indices and flags are charged, and both readers use this one archive.

For the full reader every finite codeword involves only a bounded number of packets of size at most $H$; the preceding comparison and W3 loss truncation therefore transfer its two average risks uniformly. Averaging needs no independence between copies of the code. Use the local rule only on the first list. On the other list and all discarded or reserved rows its zero decisions cost at most the corresponding fractions in expectation, since these positions are fixed independently of the ordinary data and the reference set itself is deterministic. The full and local caps follow for sufficiently large lengths. In a local question the $m$ inner rows are consecutive **in the list**, hence the complete packets intersecting them have at most $m+2L$ rows in total. The cost on every path is at most $5(m+2L)$ including references; the larger cutoff $H$ does not enter. With $u=0$ known, use the same references and singleton ordinary rows without any packet cutoff, since all signal maps are the identity. With flat payload guard pulses $x(a+t)=X_a$ for $|t|\le1/4$ and the original short lane, use singleton payloads and the original pair conversions on the short lane; the same bound without aperture then holds on the entire nuisance domain. This proves (13s). Sending both tolerances to zero proves the full endpoint. $\square$

This result uses no hypothesis of independent archival information across physically adjacent rows. It **does** use registered tick guards, unbounded Gaussian amplitudes and a length-first limit allowing an arbitrarily large but fixed full code before repetition. Smooth interpolation alone does not enforce a uniform physical bandwidth or locality of the fractional-delay kernel. An ordinary Nyquist receiver may exclude this particular obstruction; (13o) tests its actual sampling geometry rather than presupposing such an exclusion.
