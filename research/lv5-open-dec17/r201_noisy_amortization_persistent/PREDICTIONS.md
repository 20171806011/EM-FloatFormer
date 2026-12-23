# R201 finite predictions and phase boundaries

See [the assumptions](NOISY_AMORTIZATION_FRONTIER.md#1-contract-and-results-at-a-glance), [the full phase diagram](NOISY_AMORTIZATION_FRONTIER.md#12-reading-the-phase-diagram-without-extrapolating) and [the replay](audit.json). Risk is mean error with the worst **fixed** law chosen outside the time average. The known-law risk is zero. Every record has the literal $k+1$ bit seal and its separate exact reference. Every paid reply has independent new noise. The next address can depend on previous replies. No truth feedback, archive rewind or balance oracle is available.

Endpoint A sends $W$ bits from a global session with no later calls. Endpoint B has no cross-root state. Public time supplies the date only. Autonomous controllers pay for time and phase inside $W$. All tests below use the full address menu.

## Finite tests

The first group preserves the initial predictions. The second records further results obtained during the investigation. All listed fractions are exact.

| $k,N,Q,q,W,p$ | Initial prediction |
|---|---|
| $2,8,16,2,1,1/4$ | Cold, autonomous, zero start. Refresh one coordinate on directions zero and one, keeping the old bit on a split. Worst risk $25022900109/137438953472<3/16$. This rule crosses B between $N=6$ and $7$ at $Q=2N$. |
| $2,2,4,2,1,1/4$ | Same rule with one fair initial bit stored inside $W$. Every law gives $93/512$. Starting this particular rule at zero fails. B gives $3/16$. Even the omniscient one-bit prior floor for A is $3/16$. |
| $4,15,1,1,3,1/4$ | Cold autonomous three-row menu with seven states gives $5101760499795024669/11529215046068469760<29/64$. A and public B tie at $29/64$. Autonomous B gives $15/32$. |
| $2,256,18,1,8,1/4$ | The 139-state autonomous controller pays for all 18 training roots. Risk $311124462449/4398046511104<39/256$, the latter a lower bound at every $W<2$. Public B gives $741/2048$. Moving the same coordinate code before production costs 18 pre-calls, needs two surviving bits and gives $1640002903/34359738368$. |

| Further test | Prediction and what would falsify it |
|---|---|
| Two roots, $k=q=2,Q=4,W=1,p=1/4$ | The four minimax risks in (25e) obey $177/1024$ (public private) $<1419/8192$ (public deterministic) $<3739/21504$ (autonomous private) $<11631/65536$ (autonomous deterministic) $<3/16$ (B) $<R_A$. Both private rules equalize every law, with initial minus probability $88/189$ in the autonomous case. The deterministic optima have different losses across laws. |
| Five calls, $N=2,q=3,W=1,p=1/4$ | The autonomous spending decision (24O) costs $1041/8192$ for $k=2$ and $4921/32768$ for $k=3$. Public B costs $39/256$ and $91/512$. Both gains and the strict win over A persist for every $k\ge2$, $1/4\le p<1/2$. |
| $4,15,1,1,2,1/4$ | Four autonomous labels and (27a) attain the unrestricted optimum $1008966444517742055/2305843009213693952$. All 16 fixed laws must attain it despite the missing address. Check every nonconstant coefficient through $k=9$. |
| Five return switch, $k=N=2,Q=5,q=3$ | At $p=1/4$, the best adaptive A with $W=3$ gives $149/1024$, public B $156/1024$ and both A with $W=2$ and the best fixed list with $W=3$ give $161/1024$. The first comparison reverses at $p_*\in(0.310601649935,0.310601649936)$. Verify all 70 four-table menus in (4h). |
| Global-only A, $k=W=2,p=1/4$ | At $Q=7$ (12ct) gives $1955/16384$ on every law, below $2097/16384$ even for an unrestricted list decoder. At $Q=10000$ the parity tree has log inverse risk above 1130 and every list below 971. |
| $2,1000,100000,60000,20,1/4$ | The cold autonomous controller in (12dh) has risk between $3 e_{60000}/4000$ and $1+10^{-63}$ times that number. It uses 60,000 then 40,000 calls, with one balanced rounding between dates. |
| Two dates, one bit, cold, formal fair-limit game | At $k=2$, $m=h'=41$, $J=2^{20}$, (24BL) gives $13743882240007/22539988369408$ with reviews $16,25$. The difference from $25/41$ is positive and below $6\cdot10^{-7}$. This is a normalized exponent. At an exactly fair real channel the error stays at the no-information value. |
| Uniform latent law, $\Delta=2^{-64}$ | Under the nearly fair transcript condition $\mathcal D\le2^{-128}$ in (53e), through $8\cdot 2^{128}$ calls the probability that any nonzero parity reaches posterior bias $1/4$ is below $2^{-40}$. This test assumes no incoming information. |
| Independent optimal-tree checks | At $p=1/4$, the full-history cold values at $(k,N,Q,q)=(2,3,5,2)$ and $(3,2,2,1)$ are $305/2048$ and $7/32$. Full history is a lower benchmark at restricted width. |
| $1,6,12,2,1,1/4$ | The exact deterministic autonomous risk is $1234503179/17179869184$. The public sequence (34b) attains $36671/524288$. Check the four-count search against complete count enumeration and both fixed laws. |
| High-rate code, $k=1600,p=1/4,Q=10000$ | With $(N,q,W)=(10^{10},10000,1601)$ cold autonomous error is in $(1.968,2.448)$ per million. At $(10^{12},1,10014)$ it is in $(1.968,2.453)$ per million, including the first 9,999 responses. These are minimax intervals from the exact integer tests following (12aw). The installed code is existential. |
| Six law bits, five public bits, $p=1/4$, $N=10^6,Q=10^{11},q=2\cdot10^6$ | By (24AE) the public controller has $\ln(1/R)>4.11 E_p\,10^5$. A law-independent state distribution forces $\ln(1/R)<3.89 E_p\,10^5$. The worst path spends at most $99\,948\,150\,400$ returns. These are finite bounds. |
| Public, $k=18,W=15,N=65537,p=1/4,r=2^{28},Q=Nr,q=20r$ | The calendar (24AZ1) guarantees log inverse risk $>3.987E_p r$ for every law. Every policy with law-independent incoming distributions has worst-law log inverse risk below $3.821E_p r$. |
| Later correction, $k=2,N=3,Q=8,q=4,W=7,p=1/4$ | Across all 16,384 equally weighted law, direction and noise cases, count 600 with the first deadline wrong, the block right, both corrected equations right and full rank for the remaining column. The first answer is final. |

**Controls.** Reusing the same flip twice in the eight-root tie rule restores $3/16$. An unmatched fair production reference gives $1/2$. The initial unrelated-response control incorrectly required $3/8$ under each law at a zero start. Its correct prior average is $3/8$, its worst is $845407/2097152$, and random initialization gives $3/8$ in every law. The discrepancy is the nonzero probability of retaining the initial bit. The fresh-noise predictions were unchanged.

## Phase boundaries

Write $M=2^k$, $K=2^W$, $\Delta=1-2p$, $D=\Delta\ln((1-p)/p)$, $E_p=-\ln(2\sqrt{p(1-p)})$, $D_0=D/E_p$. Let $C=1-h_2(p)$, $T=Q$ warm or $\min(Q,Nq)$ cold, $h=\min(q,T)$, $z=Ch$, $r=\min(q,T/N)$, $x=Cr$, $L=CT$, $g=(L-k)_+^2/L$ (zero at zero) and $D_*=2^{W-k}$. Cold $f=\min(1,(1+k/z)/N)$, $H=\ln(1/f)$ with $f=1$ at $z=0$. The scale $a$ below means $\ln(1/R^*)=\Theta(1+a)$. The majority tail $e_q$ includes half of a tie. Constants in a scale can change the error exponentially.

| Contract | Prediction |
|---|---|
| $W=0$ | Autonomous maximum $\lfloor\min(q,Q/N)\rfloor$ calls per root. Public integer allocation (4) can spend when $0<Q<N$. |
| Short global pre-session, $1\le Q\le k$, $W\ge Q$, $q>0,k>1$ | A gives $R_A=(1-(1+\Delta)^Q/2^k)/2$, $\Delta=1-2p$. The public tie with B is at $N=Q\Delta(2^k-1)/((1+\Delta)^Q-1)$ if integral, e.g. $12$ at $k=4,Q=2,p=1/4$. Autonomous B wins exactly through $N=Q$. See (4e–g) for extra calls. |
| $W<k$ | Scale $x$ at every budget. At $Q\ge Nq$, B is within a factor $8/3$ in risk. At fixed deficit, $k,u=q(1-2p)^2\to\infty$, cold (24f) holds exactly when $N/(1+k/u)\to\infty$. |
| Binding total, $W<k$ | With $W,N,x\to\infty$, autonomy gives log inverse risk $\sim\min(E_p q,Dr)$ where $D=(1-2p)\ln((1-p)/p)$, $r=x/C$. At $p=1/4$, $W=k-1$, $N=k^2$, $Q=kN$, $q=10k$, the public exponent is twice the autonomous one to leading order. |
| Public, fixed $k,W<k$, $N,x\to\infty$ | The log inverse risk divided by $E_p r$ is $\mathscr V_{k,K}(p,r/q)+o(1)$ for all cap ratios by (24BA–BE). At fixed horizon and any width (24BK) gives finite bounds using the same local costs. |
| Fixed $W=1<k$, $N,x\to\infty$, $p=1/4$, $q/r\ge2$ | Divide log inverse risk by $E_p r$. Equations (24P–Z) and §6.4.13 give a limit between $1.55975$ and $1.55977$ under autonomy, and between $1.5600857$ and $1.56192$ with public time. In the latter case (24X) bounds the reciprocal within $1/n$ by a length-$n$ optimization. |
| Autonomous $W<k$, $m=\min(K,N)\to\infty$, $E_p r\gg m^2\ln m$, $q\ge5r$ | Set $A=2p(1-p)\ln^2((1-p)/p)/E_p$. By (24AN), $D_0-\ln(1/R^*)/(E_p r)\sim A(4/K+\ln N/N)$. At $N=\lceil K\ln K\rceil$ the deficit is asymptotic to $5A/K$. |
| Public, $k,N\to\infty$, $q\ge20r$, $X_0=E_pr\ge C_*2^k$ | By (24AR–AS), the least width beating $Dr$ in log inverse risk is $\max(k/2,k-\log_2(N/\ln(eN)))+O(1)$. At $N=\lceil2^{k/3}\rceil$ this gives $2k/3+\log_2 k+O(1)$. At $N\asymp k2^{k/2}$ it gives $k/2+O(1)$. |
| Warm, $W\ge k$ | Scale $\max(x,g)$. At the normal transition under (12c), A and B switch at $F_*=2e_q$, and one additional bit permits risk $e_q(F_*+o(1))$. |
| Zero rate, $k\ge2$, $k=o(L)$ | Write $F_p=E_p-\ln\cosh(\ln((1-p)/p)/6)$. Warm $W\ge k$, $N\ge2$ gives $\ln(1/R^*)\sim F_pT$. Cold at $h=o(T)$ with the workspace of (12ck–cs) use $\min(F_pT,H+\ln(1/e_h))$. |
| Cold $k=o(L)$, $\liminf h/T>0$, $W/k\to\infty$ | Use the game (12cz) for the normalized log inverse risk. At $\Delta\to0$, $\ln N=o(E_pT)$, $0<\liminf h/T\le\limsup h/T<56/81$, (12cw) predicts $R^*\sim d e_h/N$. |
| Warm moderate window, any cap, $W\ge k+1$ | Let $Y=s z\sqrt N$, $s=(L-k)/L\to0^+$ and $g\to\infty$. With $\rho_Q=1-G_k(Q,p)$ as in §2.2, the ratio $R^*/(\rho_Q e_h)$ tends to one exactly at $\min(Y,z)\to0$. At diverging $\min(Y,z,g)$ and $Nh\le Q$ its log has that order. |
| Normal window with a positive production fraction | Set $p=1/4,q=1,T$ nearest to $k/C,N=2T$. At $W=2k$ on either clock, (12t) puts the limiting cold risk in $[0.35632,0.35985]$ and warm risk in $[0.23815,0.24168]$. At $W=kT$ cold gives $1/4$ and warm gives $[0.2260630161,0.2260630162]$ by (12v–w). The independent grid interval for the last entry is $[0.22350,0.22703]$. |
| Cold, $L\ge4\cdot10^6 k$ | With (17), risk has ramp $f e_h$ plus an exponentially small term in $L$ up to the constants of (14). For autonomous $W\ge k+1$ the scale at $N\ge(T+2)2^W$ is $\min(L,H+z,\max(z,z^{3/4})\sqrt{D_*})$ uniformly in noise. |
| Cold saturation at fixed noise, $W\ge k$ | Autonomous scale $z+\min(H,zD_*)$. Public scale $z+\min(H,k)$ at $W=k$ and $z+H$ above it. At exactly $k$ autonomous bits the scale for **any** total is $x$. |
| Public startup, $k=n$, $\Delta=2^{-n}$, $q=1$, $Q=N=\lceil2^{cn}\rceil$, $c>2$, $W=n+\lfloor b n\rfloor$, $b\ge0$ | Risk is bounded away from zero for $c\le3-b$. For $c>3-b$ the scale is $n$. The transition term is $U^3/2^{W-k}$ roots for $U=\max(1,z^{-1/2})$ in (77a–f). The pre-root variant at $W=k$ has vanishing risk throughout. |
| Feedback test, fixed $p$, $k=N=n^3,Q=\lceil(n^3+2n^2)/C\rceil,q=\lceil n/C\rceil$ | Any list chosen before the current replies, even stopped adaptively, has log inverse risk $O(\sqrt n)$. Adaptive queries at public $W=k$ or autonomous $W=k+1$ attain at least order $n/(\ln n)^{1+o(1)}$. The necessary number of changed addresses is quantified by (59i). On the same family with $\ln(1/\Delta)=o(\ln k)$, including $\Delta=\exp(-(\ln k)^{4/5})$, the list bound is unchanged and the active scale is $n^{1+o(1)}$ by (59g6). |
| One-bit surplus | At $N=k$, $Q=\lceil(k+k^{2/3})/C\rceil$, $q=\lceil c k^{1/3}/C\rceil$, public $W=k$ and fixed noise, predict scale $\Theta(\ln k)$ for fixed $0<c\le1$ and at least $k^{1/3}$ divided by $(\ln k)^{1+o(1)}$ for fixed $c>1$. The equality case uses (57). |
| Cold $k<L<4\cdot10^6 k$ | Take $S=L-k$, $J_0=T/h$. Define $g_W=(S-J_0+2\min(\sqrt{W/z},J_0/2))_+^2/L$. For public $W\ge k$ take $m=\infty$. For autonomous $W\ge k+1$ take $m=\max(z,z^{3/4})\sqrt{D_*}$. With $V_W=1+\max(x,\min(g,H+z,H+g_W,m))$, (59g7) places the scale between order $V_W/[\ln(e k)]^{1+o(1)}$ and order $V_W+\ln(e k)$ for $\Delta^{-1}\ln(e/\Delta)=o(\ln\ln k)$, including fixed noise. Under $C\min(g_W,z)\ge A\ln(eT)$ the lower bound is at least order $1+\min(Cg_W,z/L_{\rm sh})$ with (52b). |

Run `python audit.py --check` for the exact checks. No physical channel, trace, energy or learned host is tested.
