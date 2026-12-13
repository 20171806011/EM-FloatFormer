# Matching the scales and solving for memory

Use $b_p=p/(p+2)$, $S=\delta^{-2b_p}$ and

$$
A_p=64(256p)^p,\qquad C_p=69+512p.
$$

These constants are explicit and loose. They are not hidden functions of the horizon or reliability.

## Same exponential scale on both sides

Choose any real gain $1\le G\le\delta^{-p}$, put $\tau=\delta/\sqrt G$, $a=\tau^{2/(p+2)}$ and $N=a^{-p}=S G^{b_p}$. Then $\tau\le\delta\le a$ and $G=N(\delta/a)^2$. Assume $N\ge8$.

* **Upper.** A single writer with at most $C_p N$ names has
  $F_C(w)\le2|w|\exp(-G/8)/(N-4)$ at every fixed word. See [the construction](ENCODER.md).
* **Lower.** For any integer $m\ge1$ with $A_p m\le N$, there is one deterministic block $B_1 A^U$ of length at most $128m$ such that every writer with at most $m$ names has survival on $n$ repetitions at most
  $[1-\exp(-G/8)/16]^n$. This holds for every integer $n\ge0$, and the block does not depend on the transition matrix or the realized outcomes. If the prescribed horizon is $H$, use $n=\lfloor H/(128m)\rfloor$ repetitions; a shorter word is allowed.

Both statements, including the physical tests and calibrated integer widths, are in [ScaleLaw.lean](ScaleLaw.lean). The Lean parameterization starts with $\tau$ and computes $N,G$, rather than treating them as independently specifiable.

For clarity, here is the lower calibration. The [window argument](FIRST-HIT.md) takes $D=64m$. The size constraint yields $256p\,a\le D^{-1/p}$, hence $q=p\delta D^{1/p}\le\delta/(256a)\le1/256$. Its deletion parameter satisfies

$$
e=64q+\frac8D\le\frac{\delta}{4a}+\frac1{8m}\le\frac12,\qquad
2me^2\le\frac{m\delta^2}{4a^2}+\frac1{16m}
\le\frac G{256}+\frac1{16}\le\frac G8 .
$$

Use $1-e^2\ge\exp(-2e^2)$ on this range to obtain $(1-e^2)^m\ge\exp(-G/8)$. The two sides share an exponential parameter **at different constant multiples of the name scale**. This is not a matching risk constant for the same exact integer width.

## Inversion (written)

Let $H\ge\delta^{-1}$ be integral and $0<\alpha\le1/2$. Write

$$
\Lambda=\ln((2+H/S)/\alpha),\qquad X=\min(H,\delta^{-p}, S\Lambda^{b_p}).
$$

Then $\Lambda\ge\ln 4>1$ and $X\ge1$. If $S<8$, then $\delta^{-1}\le S<8$ so $\delta^{-p}<8^p$. The result in this bounded regime follows from one necessary name and the deterministic upper bound. Hence suppose $S\ge8$.

**Upper.** [Deterministic truncation](ENCODER.md#5-deterministic-endpoints-written) gives $O_p(\min(H,\delta^{-p}))$ names. This is where $H\ge\delta^{-1}$ absorbs a geometric term of order $\delta^{-1}$; no assertion of this form is made at shorter horizons. To obtain the third term try $G=16\Lambda$. When $G\le\delta^{-p}$ the upper scale has $N=16^{b_p}S\Lambda^{b_p}\ge8$ and gives

$$
F_C(H)\le4(H/S)e^{-2\Lambda}
=\frac{4(H/S)\alpha^2}{(2+H/S)^2}\le\alpha .
$$

When $G>\delta^{-p}$, the deterministic endpoint $\delta^{-p}$ is smaller than $16^{b_p} S\Lambda^{b_p}$ since $S(\delta^{-p})^{b_p}=\delta^{-p}$. Taking the cheaper valid design proves $m^*\le O_p(X)$. The alphabet estimates already include integer ceilings.

**Lower.** Choose $G=\min(\Lambda,\delta^{-p})$, so $X=\min(H,N)$. Suppose an integer $1\le m\le X/A_p$ were feasible. If no such integer exists the lower bound is automatic. Since $A_p\ge262144$,

$$
n=\left\lfloor\frac H{128m}\right\rfloor\ge1024\,\frac H X .
$$

The ceiling in the physical block length was already included in $128m$. Since $H/X\ge1$ and $X/S\le\Lambda^{b_p}\le\Lambda$, one has $2+H/S\le3\Lambda H/X$. Thus

$$
\frac{n e^{-G/8}}{16}\ge
\frac{1024}{48}\,\alpha\,\frac{e^{7\Lambda/8}}{\Lambda}>2\alpha .
$$

The final inequality follows already from $e^{7\Lambda/8}\ge7\Lambda/8$. The repeated word therefore fails with probability at least $1-\exp(-n e^{-G/8}/16)>\alpha$. Here $1-e^{-2\alpha}>\alpha$ for $0<\alpha\le1/2$, since $e^{2\alpha}>1+2\alpha\ge1/(1-\alpha)$. This is the second use of the reliability range. We conclude $m^*>X/A_p$. No derivative of a continuous optimizer or relaxation of the integer horizon was used.

The short-horizon and deterministic endpoints are thus part of the same order law. The upper proof permits a separate design for each choice of design parameters, but not a different writer for different words. Nothing in this inversion asserts success on one tape shared by counterfactual inputs.
