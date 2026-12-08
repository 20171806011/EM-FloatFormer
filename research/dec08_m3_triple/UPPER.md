# An encoder that covers every state with eight integer fields

This deterministic version of the three-readout construction uses the quotient and remainder of three local coordinates. It applies to the three queries $0,\sigma,1$. Each call uses a single observation. Put $r=\sigma^2$, $B=\sigma\sqrt{8\log(1/r)}$, $K=\lfloor B^{-1/3}/2048\rfloor$, $d=1/(100K)$, $\delta=96B/d$, $H=4K\delta$, $T=16H$ and consider sufficiently small $r$ so that $K\ge2$. Since $100K\sigma\le(100/2048)\sigma B^{-1/3}\to0$, we have $\sigma<d/2$. Also $H^2/\delta=16K^2\delta=153600K^3B\le153600/2048^3<1/128$, and $H\to0$. The period $T$ is in units of $Dv$, where $D$ is the anchor slope. Use fine mesh $f=r/64$, coarse mesh $b=B/16$.

1. For $u=F(s)$ and $z$ set $I=\lfloor (u-1)/H\rfloor$, $J=\lfloor z/H\rfloor$, $u_A=1+IH$, $z_A=JH$. This convention includes $s=0,\log2$ and $z=0,1$. If a physical upper endpoint lies on a cut, its anchor starts there. In every case $0\le u-u_A,z-z_A<H$. Let $s_A=F^{-1}(u_A)$, $D=F'(s_A)\in[2,3]$. Write $u'=u-u_A$, $z'=z-z_A$, $v'=(Dv)\bmod T$ in $[0,T)$. Define $X=u'-z'$, $Y=v'-z'$, and $Z=z'$. Let $g=\delta(1-\sigma)$, $b_1=\delta(d-\sigma)>0$.
2. Form $L=\lfloor X/g\rfloor$, $P=\lfloor Y/b_1\rfloor$, with Euclidean digits $\ell=L\bmod K$, $p=P\bmod K$. Form $W=\lfloor Z/\delta-\sigma p\rfloor$, $w=W\bmod K$. Store the three signed quotients $L\mathbin{//}K,P\mathbin{//}K,W\mathbin{//}K$. Also store the integer quantizations by floor of $X-gL$, $Y-b_1P$, $Z-\delta(W+\sigma p)$ using steps $f,b,f$, respectively. The two anchors, three quotients and three remainder indices comprise the entire message.
3. From quotient and remainder fields form $x_0=gK(L\mathbin{//}K)+fR_X$, $y_0=b_1K(P\mathbin{//}K)+bR_Y$, $z_0=\delta K(W\mathbin{//}K)+fR_Z$. Write $u_0=x_0+z_0$, $v_0=y_0+z_0$. These shifts use only the message. There are numbers $0\le e_x,e_z<f$, $0\le e_y<b$ such that $(X,Y,Z)=(x_0+g\ell+e_x,\ y_0+b_1p+e_y,\ z_0+\delta(w+\sigma p)+e_z)$. This holds at boundaries by Euclidean floor.

It follows that actual $(u',v',z')$ differ from $(u_0+U,v_0+V,z_0+C)$ by $(e_x+e_z,e_y+e_z,e_z)$, where $U=\delta[(1-\sigma)\ell+\sigma p+w]$, $V=\delta(w+dp)$, $C=\delta(w+\sigma p)$. For action $a$ reduce $D(\mathrm{read}+a s_A)+a u_0-v_0$ modulo $T$. The nominal center is $V-aU$. Write $Dv=kT+v'$ with $k=\lfloor Dv/T\rfloor$. Before the final circular reduction the observed quantity is exactly
$$
 kT+(V-aU)+D\sigma G+(e_y+e_z)-a(e_x+e_z)+a[\,u'-D(s-s_A)\,].
$$
On $|\sigma G|\le B$ the error from $kT+V-aU$ is at most $3B+b+3f+aH^2$. The signed choice of lift in a decoder or program has no effect after circular reduction. Taylor's theorem applied to $F$ gives $|u'-D(s-s_A)|\le H^2$, since $F'\ge2$ and $F''\le2$.

For $a=0,d$ the two circular codebooks are $\delta(w+dp)$ and $\delta[(1-d)w+d(1-\sigma)m]$ respectively, where $m=p-\ell$ can take values $1-K,\ldots,K-1$. Different $w$ give gaps at least $\delta(1-d-2Kd)>\delta/2$; within one $w$ the gap is at least $d(1-\sigma)\delta>48B$. A pair of centers differs in the first book by at most $\delta[(K-1)+d(K-1)]$, and in the second book by at most $\delta[(K-1)+2d(K-1)]$. Each upper bound is less than $H/2$. Likewise the far-query book has span at most $\delta K<H/2$. Since $T=16H$, the circular distance between any two centers of a given book equals their absolute real distance, including pairs whose reduced representatives straddle zero. The guarded error is below half the minimal gap since $d H^2<d\delta/128$. For $a=1$ use circular centers $-\delta(1-\sigma)\ell$; the additional nuisance $\delta(d-\sigma)p$ has absolute value at most $\delta/100$. Guard, coarse and Taylor errors bring the total to less than $\delta/4$. Recovery gives $(w,p)$, $(w,m)$ or simply $\ell$ respectively. Output $z_A+z_0-t(u_A+u_0)$ plus the corresponding projected center $\delta(w+\sigma p)$, $\delta(1-\sigma)(w+\sigma m)$ or $-\delta(1-\sigma)\ell$. Clip to the physical range $[-3,1]$. On the guard event the absolute error is at most $|e_z-t(e_x+e_z)|\le f$ since $t\in[0,1]$. The complement has probability at most $2r^4$, so each query meets the MSE budget uniformly in the source for small $r$.

Each map in the encoder is Borel: $F$, its inverse on the physical interval, and the anchor slope are continuous at their point of evaluation; integer floor, integer and real arithmetic and the modular reduction $x-T\lfloor x/T\rfloor$ are Borel. For each message and query, choose the circular nearest center in the finite list, breaking ties by a fixed index order. The estimator is consequently Borel. The large-probability guard is used only in the risk proof; the maps are defined for every real read and at every source boundary. Since $|\widehat T_t-T_t|\le 4$ after clipping on the bad event, for every fixed physical state the conditional risk over fresh noise is at most $r^2/4096+32r^4$. This also gives the required unconditional bound for each of the three queries with the same message.

The $u$ range has length $1+\log2$, and the $z$ range has length one. Thus the anchor pair has at most $6/H^2$ possibilities for $H\le1$. For signed Euclidean quotients $a\mathbin{//}K=\lfloor a/K\rfloor$, the following enclosing ranges follow from $-H<X<H$, $-H<Y<T$, $0\le Z<H$, $g\ge\delta/2$, $b_1\ge d\delta/2$ and $\sigma p <1$.

| Stored quotient | Range of the integer before division by $K$ | Range of stored quotient | Count |
|---|---|---|---|
| $L\mathbin{//}K$ | $-8K\le L\le8K-1$ | $-8,\ldots,7$ | $16$ |
| $P\mathbin{//}K$ | $-800K^2\le P\le12800K^2-1$ | $-800K,\ldots,12800K-1$ | $13600K$ |
| $W\mathbin{//}K$ | $-1\le W\le4K-1$ | $-1,\ldots,3$ | $5$ |

The three real remainders lie in $[0,g),[0,b_1),[0,\delta)$ respectively. The first and last indices each have at most $\lceil\delta/f\rceil$ values, and the middle index is in $\{0,\ldots,1535\}$ since $b_1\le d\delta=96B$ and $b=B/16$. Thus the six non-anchor fields give $O(K(\delta/r)^2)$ possibilities with an absolute constant. In particular the message alphabet satisfies
$$
 N\le C H^{-2}K(\delta/r)^2\le C'r^{-2}/K
       =O\big(r^{-2} B^{1/3}\big).
$$
This yields $\limsup \log N/\log(1/\varepsilon)\le11/12$. The logarithm in the Gaussian guard remains. No random translation list or uncovered states are used.
