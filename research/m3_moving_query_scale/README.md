# M3: the exponent survives subpower shifts of the middle query
 
中文摘要：三题单读模型中，编码器知道候选集合 {0,τ,1}，但编码时不知道最终是哪一道。只要 log τ / log σ → 1，最优记忆首项仍为 11/12，包括比任何固定常数倍偏移更大的亚幂级漂移。不同 τ 可采用不同编码器；这与[同一编码器回答连续题窗](https://github.com/20171806011/EM-FloatFormer/blob/d709ba8abcfcd1bc79992ecb5ef4c284a0170088/research/m3_query_windows/README.md)是两个独立结论。同一指数不表示最佳对数修正已知。

The [fixed-ratio baseline](https://github.com/20171806011/EM-FloatFormer/blob/445ce66016eee74120704d367249baee665eceb3/research/dec08_m3_triple/README.md) obtained the exponent \(11/12\) at exactly \(t=\sigma\). The exponent is unchanged if the middle query moves to
\[
\tau=\sigma^{1+o(1)}.
\]
For example, this includes \(\tau=\sigma\exp(\pm\sqrt{\ln(1/\sigma)})\), not just constant multiples or logarithmic changes. This is a theorem about **one code for each known candidate set** \(\{0,\tau,1\}\): the encoder knows \(\tau\), but not which of the three queries will be revealed. It does not give one code that is independent of \(\tau\) and serves an interval of middle queries.

## Model and quantitative statement

Fix \(F(s)=s+e^s\). The source \((s,v,z)\) has a probability density bounded by \(M\) on \([0,\ln 2]^2\times[0,1]\) and is supported there. Write \(0<\sigma<1\), \(r=\sigma^2\), \(\varepsilon=r^2\). Before the query, an encoder knowing the source sends one of \(N\) messages; then for the queried \(t\in\{0,\tau,1\}\) the decoder uses that message and any protocol randomness to choose \(a\in[0,1]\). It receives one reading \(v-as+\sigma G\) with fresh independent \(G\sim N(0,1)\), and estimates \(T_t=z-tF(s)\). Maps are Borel; arbitrary protocol randomness is allowed provided it is independent of source and Gaussian noise. Each query separately must have expected square error at most \(r^2\). The alphabet size is a worst-case bound independent of the randomness. Let \(N_*(\sigma,\tau)\) be the smallest such size.

There are \(c_M>0\), \(C>0\) and an absolute \(\sigma_0>0\) such that for \(0<\sigma<\sigma_0\), \(0<\tau\le 1/400\), and
\[
L=\max(1,\sigma/\tau),\quad U=\max(1,\tau/\sigma),\quad
B=\sigma\sqrt{8\ln(1/r)},
\]
we have
\[
\frac{c_Mr^{-2}\sigma^{1/3}}{U L^{4/3}[\ln(2/\sigma)]^{1/3}}
\ \le N_*(\sigma,\tau)\ \le\
C r^{-2}\max(B^{1/3},\tau). \tag{1}
\]
The upper bound is deterministic and actually bounds noise risk for every individual state, not just for sources with bounded density. The lower bound constants are uniform in \(\tau\), the action gaps, the source within the density cap, and the protocol.

If \(\ln\tau/\ln\sigma\to1\), both \(L\) and \(U\) have logarithms \(o(\ln(1/\sigma))\). Also \(B^{1/3}=\sigma^{1/3+o(1)}\) dominates \(\tau\) eventually. Since \(\ln(1/\varepsilon)=4\ln(1/\sigma)\), (1) gives
\[
\lim_{\sigma\downarrow0}\frac{\ln N_*}{\ln(1/\varepsilon)}
=\frac{4-1/3}{4}=\frac{11}{12}.
\]
Under the stronger condition \(\tau/\sigma\in[c_0,C_0]\) with fixed \(0<c_0\le C_0<\infty\), (1) gives the same finite-scale logarithmic powers as the baseline, with constants allowed to depend on \(c_0,C_0\). Neither (1) nor the baseline identifies the optimal logarithmic correction.

## Lower bound

All implicit constants in this section are absolute except for the use of the density cap to convert volume into probability. Write \(n=1/\sigma\).

### Gaussian comparison and bin masses

Clip the output to \([-3,1]\), which contains each target. Treat all independent protocol randomness, including possible randomized readouts, as an independent seed. By Markov's inequality and a union bound, at least \(7/8\) of the joint seed–source mass has conditional MSE (over the Gaussian noise) at most \(24r^2\) at all three queries. Fix a seed and a message and retain only these good states within it. Then the action \(a_t\) and the bounded reader \(f_t\) are fixed for each query. Put \(w_t=v-a_ts\) and \(g_t(y)=\mathbb E[f_t(y+\sigma G)]\). Comparing \(N(y,\sigma^2)\) to \(N(w_t,\sigma^2)\), the squared likelihood ratio integrates to \(\exp((y-w_t)^2/\sigma^2)\) under the latter. Cauchy–Schwarz therefore gives
\[
|g_t(y)-T_t|\le\sqrt{24}\,r\,\exp((y-w_t)^2/(2\sigma^2)).
\]
In particular any two good states with \(O(\sigma)\)-close means at that query have \(O(r)\)-close targets by taking the midpoint as \(y\). All uses below take the constant in \(O(\sigma)\) absolute.

Partition each sensor mean into half-open bins of length \(\sigma\); write \(i,j,k\) for indices at \(0,\tau,1\), respectively. All means lie between \(-\ln 2\) and \(\ln 2\), so each query has at most \(Cn\) possible bins. The same near pair \((i,j)\) forces a \(C r\) diameter for both \(z\) and \(z-\tau F(s)\), hence diameter \(C r/\tau\le C\sigma L\) in \(F(s)\) and in \(s\), as \(F'\ge2\). Then \(w_1=w_0+(a_0-a_1)s\) has diameter \(C\sigma L\) and at most \(CL\) possible far bins. Within each far bin, the targets \(z\) and \(z-F(s)\) both have diameter \(Cr\), which improves the diameter in \(s\) to \(Cr\). In coordinates \((s,w_0,z)\) the source density is still at most \(M\) because the shear has determinant one. These coordinates have diameters \(Cr,\sigma,Cr\), respectively, inside each triple of bins. Thus each near pair has mass at most \(C_M L\sigma r^2\).

If \(d=|a_\tau-a_0|\le \sigma\), fixing \(i\) alone already bounds the diameter in \(w_\tau=w_0-(a_\tau-a_0)s\) by \((1+\ln2)\sigma\). The same near comparison, split into at most \(CL\) far bins and shear give mass at most \(C_M L\sigma r^2\) per \(i\). Summing gives \(C_M Lr^2\) for the entire good part of this message. This is no larger, up to a constant, than the bound from the other case below.

### Graph inputs when the action gap exceeds the noise

For \(d>\sigma\), divide the source into height bands \(q=\lfloor z/\sigma\rfloor\). The finite simple bipartite graph in band \(q\) has an edge \((i,j)\) when a good state realizes that near pair and band. \(A_q\) counts incident vertices on both sides and \(E_q\) its edges. There is an absolute \(K_0\ge1\) such that:

1. \(\sum_q A_q\le K_0 n U\). At fixed \(i\), its midpoint gives \(z\) to \(O(r)\), so \(i\) occurs in \(O(1)\) bands. At fixed \(j\), the midpoint gives \(z-\tau F(s)\) to \(O(r)\). With the bounded range of \(F\) this confines \(z\) to an interval of length \(C(r+\tau)\), hence to \(O(U)\) bands.
2. \(E_q\le K_0 n\); every square of \(b\ge1\) consecutive labels in each axis has at most \(K_0 b/d\) edges in the band. For each fixed \((q,k)\), the \(z\) diameter is at most \(\sigma\), the \(z-F(s)\) diameter is \(O(r)\), and thus the \(s\) diameter is \(O(\sigma)\). Both near mean diameters are now \(O(\sigma)\) since \(w_1\) spans only \(\sigma\). So \(O(1)\) edges occur per \((q,k)\). Within a square of side \(b\), \(w_0,w_\tau\) each have diameter at most \(b\sigma\), and their difference equals \((a_\tau-a_0)s\). The \(s\) diameter is at most \(2b\sigma/d\) and \(w_1\) has diameter at most \(3b\sigma/d\). Therefore only \(O(b/d)\) far bins are possible, giving the square bound.
3. Every rectangle of four edges has side product at most \(K_0 n d L\). To verify this, put \(d_0=a_\tau-a_0\) and nominal argument \(s_{ij}=(y_i-y_j)/d_0\) at the near-bin midpoints. It is within \(\sigma/d<1\) of any witness \(s\), and \(F'\) is bounded on \([-1,1+\ln2]\). The two near-target estimates imply
   \[
   \left|F(s_{ij})-\frac{g_0(y_i)-g_\tau(y_j)}{\tau}\right|
   \le C(r/\tau+\sigma/d)\le C'\sigma L/d.
   \]
   The final inequality uses \(r=\sigma^2\), \(\sigma/\tau\le L\), \(L\ge1\) and \(d\le1\). Over four edges the alternating sum of the two readout terms is zero. Orient the independent increments from the smallest nominal argument \(s_*\); their lengths are \(X=|i-i'|\sigma/d\) and \(Y=|j-j'|\sigma/d\). The absolute alternating sum of \(F\) is exactly \(e^{s_*}(e^X-1)(e^Y-1)\ge e^{-1}XY\). The four approximation errors bound this by \(4C'\sigma L/d\), giving the asserted rectangle inequality after multiplication by \(d^2/\sigma^2\).

The symbol \(K_0\) can be chosen to dominate all the absolute constants. No regularity of the message cells is used.

### Cubic density bound with the extra scale \(L\)

We show each graph with the square, rectangle and edge-count bounds above has \(E/A\le C(n L\ln(2n))^{1/3}\). These three graph bounds persist under edge deletion. At the start of each iteration choose a maximum-density nonempty subgraph of the current graph; denote its edge and active vertex counts by \(E,A\), and put \(D=E/A\). Every active vertex has degree at least \(D\): deleting a vertex of smaller degree would increase density, even before deleting any new isolated vertices.

On one integer axis partition labels into consecutive blocks of size \(b\), with an offset uniformly chosen modulo \(b\). Distinct endpoints of label separation \(w\) have \(c\) common neighbors. If \(c>0\), the two extreme neighbors give \((c-1)w\le R=K_0ndL\), also true trivially for \(c=1\). The endpoints are cut apart at exactly \(\min(b,w)\) offsets, so their charge over offsets is at most \(c\min(b,w)\le b+R\). Pairs with \(c=0\) or repeated endpoints contribute no cuts. Summing ordered pairs and averaging gives an offset with at most \(A^2(1+R/b)\) cut ordered wedges. Choose such an offset separately on each axis. At each vertex, selecting one uniformly random representative neighbor discards in expectation its cut wedge count divided by its degree; so choose a deterministic representative attaining at most that value. Discard edges failing the same-opposite-block requirement at either endpoint. At most \(2A^2(1+R/b)/D\) edges are discarded. Each nonisolated vertex now belongs to only one tile (its own block and its opposite block). Provided some edges survive, some tile has density at least
\[
D'=D-2E(1+R/b)/D^2
\]
(where the actual density can be greater than the right side).

Take \(b=\max(1,\lfloor Ed/(2K_0)\rfloor)\), so \(b\ge Ed/(4K_0)\). We have \(2E(1+R/b)\le H_0:=2(K_0+4K_0^2)nL\), using \(E\le K_0 n\) and \(L\ge1\). If \(D^3\le2H_0\), stop. Otherwise fewer than half the edges were discarded and take a nonempty tile. If \(b>1\) that tile has at most \(K_0 b/d\le E/2\) edges by the square bound; if \(b=1\) it has at most one edge by simplicity, also at most \(E/2\) since this continuing case has \(D>1\). The density of the next maximum-density subgraph satisfies \(D_{\rm next}^3\ge D^3-3H_0\): if density fell, factor the cube difference and use \(D-D_{\rm next}\le H_0/D^2\). There are at most \(1+\lceil\log_2(K_0 n+1)\rceil\) steps because edge counts halve. Telescoping proves the bound.

### Sum over heights and messages

Multiplying the edge mass cap by the edge count per band and summing (which can overcount but cannot omit) gives mass at most
\[
C_M L\sigma r^2 (nL\ln(2n))^{1/3}\sum_q A_q
\le C_M r^2 U L^{4/3}(n\ln(2n))^{1/3}
\]
for each fixed seed and message. This bound covers the small-gap case as well. Sum over the \(N\) messages, then integrate over the independent seed. The joint good mass is at least \(7/8\), proving the lower side of (1).

## Upper bound

In this part use the absolute constants and scales
\[
 K=\left\lfloor\min(B^{-1/3}/2048,1/(200\tau))\right\rfloor,\quad
 d=1/(100K),\quad \Delta=96B/d,\quad H=4K\Delta,\quad P_0=16H.
\]
For small enough \(\sigma\) and \(\tau\le 1/400\), \(K\ge2\), \(\tau\le d/2\), \(H^2/\Delta=153600K^3B<1/128\), and \(H\to0\) uniformly. The three respective actions are \(0,d,1\). Let \(f=r/64\) and \(b=B/16\) be the fine and coarse meshes.

**Encoder.** Set \(u=F(s)\). Store the anchor indices \(I=\lfloor(u-1)/H\rfloor\), \(J=\lfloor z/H\rfloor\); put \(u_A=1+IH,z_A=JH,s_A=F^{-1}(u_A)\) and \(D_A=F'(s_A)\in[2,3]\). Boundary points are included using the same floor convention. Define \(u'=u-u_A,\ z'=z-z_A,\ v'=(D_Av)\bmod P_0\) with nonnegative remainder, and local coordinates \(X=u'-z',\,Y=v'-z',\,Z=z'\). Let
\[
g=\Delta(1-\tau),\quad b_1=\Delta(d-\tau),\quad
m_X=\lfloor X/g\rfloor,\quad m_Y=\lfloor Y/b_1\rfloor.
\]
Take the digits \(\ell=m_X\bmod K,\ p=m_Y\bmod K\) and \(m_Z=\lfloor Z/\Delta-\tau p\rfloor,\ w=m_Z\bmod K\), each digit in \(\{0,\ldots,K-1\}\). In addition to the anchors, store the three signed Euclidean quotients \(Q_i=m_i\mathbin{//}K\) and the three nonnegative integer remainder indices
\[
R_X=\left\lfloor (X-gm_X)/f\right\rfloor,\quad
R_Y=\left\lfloor (Y-b_1m_Y)/b\right\rfloor,\quad
R_Z=\left\lfloor (Z-\Delta(m_Z+\tau p))/f\right\rfloor.
\]
This uses only the source and the known triple.

**Decoder.** Construct \(x_0=gKQ_X+fR_X,\ y_0=b_1KQ_Y+bR_Y,\ z_0=\Delta KQ_Z+fR_Z,\ u_0=x_0+z_0,\ v_0=y_0+z_0\). The digit contributions to \((u',v',z')\) are
\[
\mathcal U=\Delta[(1-\tau)\ell+\tau p+w],\quad
\mathcal V=\Delta[w+dp],\quad
\mathcal Z=\Delta[w+\tau p].
\]
More precisely \((u',v',z')=(u_0+\mathcal U,v_0+\mathcal V,z_0+\mathcal Z)+(e_x+e_z,e_y+e_z,e_z)\) with \(0\le e_x,e_z<f,\ 0\le e_y<b\), by Euclidean division. Given a read \(Y_a=v-as+\sigma G\), form \(D_A(Y_a+as_A)+au_0-v_0\) reduced modulo \(P_0\). Before circular reduction it equals
\[
 kP_0+\mathcal V-a\mathcal U+
 D_A\sigma G+(e_y+e_z)-a(e_x+e_z)+a[u'-D_A(s-s_A)]
\]
with \(k=\lfloor D_Av/P_0\rfloor\). Taylor's theorem on the source interval gives \(|u'-D_A(s-s_A)|\le H^2\), since \(F'\ge2,F''\le2\). Thus on the event \(|\sigma G|\le B\), the circular reading differs from the nominal center \(\mathcal V-a\mathcal U\) by at most \(3B+b+3f+aH^2\).

For \(a=0\) the book is \(\Delta(w+dp)\), and for \(a=d\) it is \(\Delta[(1-d)w+d(1-\tau)m]\), \(m=p-\ell\in\{1-K,\ldots,K-1\}\). For a fixed \(w\), distinct centers differ by at least \(d(1-\tau)\Delta>48B\) in both books. Across different \(w\), both books have gap at least \(\Delta(1-d-2Kd)>\Delta/2\). The full span of each book is at most \(\Delta[(K-1)+2d(K-1)]<H/2\); circular distances are therefore identical to real center distances despite possible wraps. As \(dH^2<d\Delta/128=(96/128)B\), the guarded error is smaller than half the gaps for small \(\sigma\). Nearest center recovers \((w,p)\) or \((w,m)\).

For \(a=1\) decode only \(\ell\) with the circular book \(-\Delta(1-\tau)\ell\). Its span is less than \(H/2\) and its gap is \(\Delta(1-\tau)>\Delta/2\). The omitted nuisance in \(\mathcal V-\mathcal U\) is \(\Delta(d-\tau)p\), between zero and \(\Delta/100\). With \(H^2<\Delta/128\) and \(3B+b+3f<4B\) for small \(\sigma\), the total guarded error including nuisance is below \(\Delta/4\). Thus nearest center recovers \(\ell\).

Output \(z_A+z_0-t(u_A+u_0)\) plus the target digit projection, respectively \(\Delta(w+\tau p)\), \(\Delta(1-\tau)(w+\tau m)\), and \(-\Delta(1-\tau)\ell\). These are exactly \(\mathcal Z-t\mathcal U\) at the three queries. Clip to \([-3,1]\). On the guard the absolute error is at most \(|(1-t)e_z-te_x|\le f\). Off guard the error is at most 4; the Gaussian tail gives probability at most \(2r^4\), so the conditional MSE is bounded by \(r^2/4096+32r^4\le r^2\) for small \(\sigma\). All maps are Borel: floor and arithmetic are Borel, the inverse map is continuous on its domain, and a nearest center in a finite book with fixed tie order is Borel. Definitions apply to every reading and source endpoint.

**Count.** There are \(O(H^{-2})\) anchor pairs. Since \(|X|<H\) and \(g\ge\Delta/2\), there are \(O(1)\) possible \(Q_X\). Since \(-H<Y<P_0,\ b_1\ge\Delta d/2\), there are \(O(1/d)=O(K)\) possible \(Q_Y\). Since \(0\le Z<H,\ \tau p<1/200\), there are \(O(1)\) possible \(Q_Z\). The three remainders lie in \([0,g),[0,b_1),[0,\Delta)\), so their indices have respectively \(O(\Delta/r),O(1),O(\Delta/r)\) possibilities, as \(b_1\le96B\) and \(\Delta\ge r\) for small \(\sigma\). Consequently \(N\le CH^{-2}K(\Delta/r)^2=C'r^{-2}/K\), bounded by the right side of (1), since the unfloored minimum defining \(K\) is at least two. This extends the baseline eight-field code; the digit spacing is controlled by the actual observation noise and the chosen \(\tau\) is used in the quotient and remainder algebra.

## Lean coverage and limitations

[MovingScale.lean](MovingScale.lean) verifies the variable-query projection identities, common-denominator checks of the moving guard, across-row separation and far nuisance, the extra scale in the rectangle estimate, the integer cut-wedge charge, and the cubic drop and telescoping arithmetic. These exact algebraic statements are independent of the numerical examples and hold for all parameters in their stated domains. The Gaussian likelihood and risk comparison, continuous-state volume and geometry, graph construction, Borel properties, and continuous theorem (1) remain the written proof above; they are **not** claimed to have been checked end-to-end by Lean. See [LEAN_CHECK.txt](LEAN_CHECK.txt) for the actual build command and complete axiom audit.
