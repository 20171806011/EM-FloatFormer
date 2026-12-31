### G7. Coherent mixing between different source coordinates

Spreading one symbol over repeated chips is different from hiding it in a square unitary mixture of **other** source symbols. Here is a lower bound that sees the latter effect. It will yield a physical example where changing just the fractional timing offset changes the read exponent even though the full-read risk is unchanged.

**Known mixing experiment.** Use analog W, one complex measurement per source coordinate, but let $C=U X+Z$ for a deterministic unitary $n$-by-$n$ matrix $U=U_n$. The source is the iid standard proper word, $Z$ is independent iid proper noise of variance $s$, and the encoder sees only the source. The target is still $X_J$, not $(U X)_J$. A read returns one **raw** entry of $C$; the full matched record is $U^*C$. The known experiment also bounds a harder one in which the decoder does not know $U$. Write
$$
w_i(k)=\max_{|S|\le k}\sum_{j\in S}|U_{ji}|^2,\qquad
\bar w_n(k)=\frac1n\sum_i w_i(k).
$$

**Theorem G7.** For any adaptive tree with probed set $S_J$ and any archive as in W,
$$
D_k-b\ \ge\ \frac{b^2}{(\sqrt b+\sqrt s)^2}
E\sum_{j\notin S_J}|U_{jJ}|^2-o(1)
\ \ge\ \frac{b^2}{(\sqrt b+\sqrt s)^2}(1-\bar w_n(k))-o(1).
\tag{13o}
$$
Here $D_k$ in the first inequality is the attained risk of the specified rule. No near-full-risk assumption is required. Moreover, at **any** such unitary sequence the other, W3 lower bound $K^*\ge c h_*^{-2}\log(e/\tau)$ remains valid in W's regime. Also for **fixed** $k$ in the known mixing experiment, if the mean mass has limit $w(k)$ along the lengths used,
$$
\lim_{\varepsilon\downarrow0}F_{k,0}(\varepsilon)=1-\frac{w(k)}{1+s}.
\tag{13p}
$$
If arbitrary unbounded subsequences are permitted and there is no limit, use the limsup of the mass in this optimum statement. The result is independent of the locations of the large coefficients and allows decision-dependent overlaps among the trees.

#### Proof of the unread-energy bound

Take $r=x s$ with $0<x<1$ and couple $C^r=U X+Z_r$, $C^s=C^r+E$ with independent proper noises of variances $r,s-r$. On applying $U^*$ to the full records this is exactly the W3 enhanced experiment. The KL comparison (4) was valid for **any** vector of local predictions $f$ from the entire base data, so with $Y^r=U^*C^r$, $Y^s=U^*C^s$ and $g=E[X|W,C^r]$,
$$
E|g_J-A f_J-B(Y^r_J-(r/s)Y^s_J)|^2
\le A(D_k-b)+o(1),
\quad A=\frac{xs}{(1-x)b+xs},\quad B=\frac{b}{(1-x)b+xs}.
$$
The letter $E$ on the left denotes expectation. Condition on $W,J,C^r$, the coins and the actual raw read transcript. It reveals the extra noises at the visited addresses. On any path all remaining noises are still independent with their original laws: the decisions used only the background and the previous queried coordinates. Thus the conditional variance of the residual is exactly
$$
B^2(r/s)^2(s-r)\sum_{j\notin S_J}|U_{jJ}|^2.
$$
Bound the second moment below by this expected conditional variance and divide by $A$. This gives coefficient
$$
\frac{b^2x(1-x)}{(1-x)b+xs}
=\frac{b^2}{b/x+s/(1-x)}\le\frac{b^2}{(\sqrt b+\sqrt s)^2}.
$$
Choose $x=\sqrt b/(\sqrt b+\sqrt s)$, which makes this last Cauchy–Schwarz inequality an equality and proves (13o). Predicting the unvisited **signal** perfectly would not predict these independent added noises. This is a lower bound without an implicit restriction on address loads. $\square$

#### Why the other W lower bound also survives

At increased variance $t=s+\delta$ from W1, the full observer still sees matched iid variance-$t$ noise after multiplication by $U^*$. Given $X,W,J$ the raw fresh-noise KL for a depth-$k$ tree is at most $k(\delta/s)^2/2$, since the increased-to-base single-sample divergence is $\delta/s-\log(1+\delta/s)$. This suffices for W3's constant-gap comparison. For its rare-failure argument use the coupling above with $r=s/2$, changing the variance of the extra noises from $s-r$ to $t-r$. Append just the scalar $Y^t_J=(U^* C^t)_J$ to the comparison experiment; this is a proof device, not a free probe. Given the enhanced background $C^r,X,W,J$ and the actual raw path, the seen terms are fixed, and the unseen part has common mean and proper variance
$$
(t-r)\sum_{j\notin S_J}|U_{jJ}|^2
$$
versus the same expression with $s$ at base. The conditional means agree because the unseen extra noises are centered and still independent. If the mass vanishes this costs zero KL; otherwise it costs at most $(\delta/(s-r))^2/2$. Thus W3's (5) is replaced by $(k+1)(\delta/(s-r))^2/2$. In the forward coupling the change in the matched scalar still has second moment $\delta$ by unitarity. The failure event, its two probabilities and clipping argument in W3 apply without any other change. This proves the second lower bound. $\square$

#### Proof of the fixed-depth formula

The full observer can invert $U$ before decoding, so its frontier remains $b$. The W4 full codes can be used along any favorable lengths by leaving fewer than the fixed inner size $m$ rows unencoded, then increasing $m$ diagonally. For the local upper bound ignore the index and read the strongest entries in the requested column; $U X$ has independent standard proper entries, so its coordinate regressions give risk $1-\bar w_n(k)/(1+s)$.

For the converse take the worse noise $t=s+\delta$ of W1 with $v_t-d(t)\le\zeta$, $\delta\le C_\zeta\varepsilon$ at large lengths, for fixed $\zeta>0$. This works after the unitary change of coordinates in the full record. For now evaluate the same adaptive addresses at $t$, and put
$$
V=U X,\qquad
d_j=E[V_j|W,C^t]-C_j^t/(1+t),\qquad
E\|d\|^2/n\le\zeta .
$$
Use one collection of coins for all the per-question trees independent of the data, included in $W$. For any sets $S_i$ of size at most $k$, even sets chosen from the data, there is the pointwise bound
$$
\sum_i\left|\sum_{j\in S_i}\bar U_{ji}d_j\right|^2
\le k\sum_i\sum_{j\in S_i}|U_{ji}|^2|d_j|^2\le k\|d\|^2.
\tag{13q}
$$
Orthogonality gives $\|U^*d\|=\|d\|$ for the unmasked sum. This is the step that prevents shared addresses from amplifying a small global error arbitrarily.

Let $\mathcal T$ include $J,W$ and the transcript for this question. Write $S=S_J$ and $H=\sum_{j\in S}\bar U_{jJ} C_j^t$. For an unvisited coordinate the expectation of $1_{\{j\notin S\}}(C_j^t-V_j)$ conditional on the transcript is zero: condition first on the hidden word and use independence of unvisited noises. Thus the conditional means of the unread sums of $C^t$ and $V$ agree. Projecting the definition of $d$ on the transcript shows
$$
E[X_J|\mathcal T]-\frac{H}{1+t}
=E\left[\sum_{j\in S}\bar U_{jJ}d_j+
\frac{1+t}{t}\sum_{j\notin S}\bar U_{jJ}d_j\,\middle|\,\mathcal T\right].
$$
By (13q), subtraction from the unmasked sum and conditional Jensen its $L^2$ norm is at most $C_{s,k}\sqrt\zeta$.

We must still control the energy of $H$: selected entries under a source-dependent archive are **not** automatically independent centered Gaussians. Visit each fresh address once, and denote the accumulated sum before a new visit by $H^-$. The diagonal terms in $E|H|^2$ are sums of $E 1_{\{j\in S\}} |U_{jJ}|^2 |C_j^t|^2$. The event of visiting $j$ does not depend on its own measurement noise, conditionally on the hidden word, other noises and initial randomness. Hence inside these expectations $|C_j^t|^2$ may be replaced, in real part, by $\bar C_j^t V_j+t$ by averaging that noise. Conditioning on the whole record then replaces $V_j$ by $C_j^t/(1+t)+d_j$. Solving for the diagonal sum gives
$$
(1+t)E\sum_{j\in S}|U_{jJ}|^2+
\frac{1+t}{t} E\operatorname{Re}\sum_{j\in S}|U_{jJ}|^2\bar C_j^t d_j .
$$
The last expectation is $O_s(\sqrt\zeta)$ by Cauchy–Schwarz after summing absolute values over **all** rows and addresses and using $\sum_i|U_{ji}|^2=1$.

In each cross term $E\overline{H^-}\bar U_{jJ} C_j^t$ at a specified fresh visit (including its indicator), the prefactor is determined before that measurement noise. Replace $C_j^t$ by $V_j$, then by $C_j^t/(1+t)+d_j$ exactly as above. The term is therefore $(1+t)/t$ times the corresponding one with $d_j$. For any visit number,
$E|H^-|^2\le k(1+t)$
by (13q) applied to $C^t$ and the earlier visits; the new selected product $\bar U_{jJ}d_j$ with its indicator has squared norm in expectation at most $\zeta$ by (13q) at size one. Thus all cross terms together are $O_{s,k}(\sqrt\zeta)$, padded by zero for stopped paths. We have proved
$$
E|H|^2\le(1+t)\bar w_n(k)+O_{s,k}(\sqrt\zeta).
$$
Projection now bounds the risk below by $1-\bar w_n(k)/(1+t)-O_{s,k}(\sqrt\zeta)$.

Finally transfer the original rule by truncation and clipping as in W3. Conditional on the source and initial variables the raw noises are independent and every fresh sample changes variance by $\delta$. The transcript KL is at most $k(\delta/s)^2/2$ by summing the Gaussian comparison in W2, regardless of the means. For fixed $k$ the bounded-loss error vanishes as $\varepsilon\to0$. Send the clipping and truncation errors to zero, then $\zeta\downarrow0$. This proves (13p). $\square$

For a flat unitary DFT on the **entire** record, $w_i(k)=\min(1,k/n)$. Thus every fixed depth tends to risk one as the full slack vanishes, and (13o) can force a positive fraction of the entire observation even at fixed local tolerance. This is not an infinite cost caused by counting the real values in each read.
