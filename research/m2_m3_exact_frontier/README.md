# A2 single-read cache bounds for curved grids and critical noise rays

The encoder observes $(s,v,z)$, caches at most $b$ bits, and learns the query $t$ only after encoding. The reader selects $a(M,t)\in[0,1]$ and takes one observation $v-a(M,t)s+\sigma G$, where $G$ is an independent standard normal. Its target is $z-tF_\delta(s)$ with $F_\delta(s)=s+\delta e^s$. The risk is $\sup_t \mathbb E[(\widehat T_t-T_t)^2]\le r^2=\varepsilon$. All exponents below use $\log_2(1/\varepsilon)$ as denominator.

## M3. Growing grids at $\sigma=\sqrt r$

For $\delta=1$, the uniform grid with denominator $P=\lceil\varepsilon^{-\kappa}\rceil$ satisfies

$$
2^b \ge c\,r^{-2}\sqrt{\sigma P}
$$

whenever $P\ge256$, $\sigma P\le2$, and $r$ is sufficiently small. Combining this bound with the pinned upper construction gives, for $0<\kappa<1/4$,

$$
\tfrac78+\tfrac{\kappa}{2}\le\liminf\frac{b_*}{\log_2(1/\varepsilon)}
\le\limsup\frac{b_*}{\log_2(1/\varepsilon)}
\le\min(1,\tfrac78+\kappa).
$$

At $\kappa=1/8$ the interval is $[15/16,1]$. The intermediate grid limit and the worst-point-set exponent remain open. The best point set of the prescribed size containing both endpoints has exponent $7/8$ because the other queries may cluster within $O(r)$ of zero. The direct Fourier proof gives an additive $O(1)$ loss in bits. A second proof uses straight-line incidences and loses $O(\log\log(1/r))$ bits. [Full no-log proof](NO_LOG_PROOF.md) · [Incidence proof and point-set comparisons](GRID_INCIDENCE.md)

## M2. Continuum queries at $\sigma=\kappa r$

Write $D_\delta^2=\mathbb E[F_\delta'(S)^2]$. In the pinned prior $S$ has density $e^s$ on $[0,\ln 2]$, so $D_1^2=19/3$ and $D_0=1$. The proofs apply to the uniform $V$ in the question and the independent $V$ with density $e^v$ in the pinned manuscript.

| Noise range | Curved, $\delta=1$ | Affine, $\delta=0$ |
|---|---|---|
| $\kappa D_\delta<1$ | Slope $3/4$ | Slope $1/2$ |
| $\kappa D_\delta=1$ | Upper slope $\le6/7$ | Upper slope $\le2/3$ |
| $\kappa D_\delta\ge5.01$ | Slope $1$ | Slope $1$ |

For the first line, let $s_i$ be the left endpoint of a source bin of width at most $h$, $d_i=F_\delta'(s_i)$ and $c_i=F_\delta(s_i)-d_i s_i$. Cache the bin and a midpoint quantization $q$ of $z-d_i v$ at step $\Delta$. Read at $a=t$ and output $q+d_iY-tc_i$. Its error is the sum of $d_i\sigma G$ and a source-dependent bias of absolute value at most $\Delta/2+\|F_\delta''\|_\infty h^2/2$. Independence and $d_i\le F_\delta'(s)$ bound its risk by $\kappa^2 r^2D_\delta^2+(\Delta/2+\|F_\delta''\|_\infty h^2/2)^2$. Choose $\Delta=c r$ and $h=c'\sqrt r$ with sufficiently small fixed constants. There are $O(r^{-3/2})$ messages with curvature. The affine case omits the $s$ bin and uses $O(r^{-1})$. The pinned endpoint converse gives the matching lower slopes under the pinned prior; the same bounded-density mass argument works for uniform $V$.

At equality, encode the strip $0\le z\le p$ directly at step $c r$ in $z,s$. For $p\gg r$ this uses $O(p/r^2)$ messages and achieves conditional risk at most $r^2/4$. Outside the strip, independence of $S$ and $z$ bounds the contribution of the noise to the total risk by $(1-p)r^2$. Choose $\Delta\asymp r\sqrt p$ and, with curvature, $h\asymp(r\sqrt p)^{1/2}$ with constants small enough that the squared bias is at most $p r^2/4$. The two message counts add. With curvature take $p=r^{2/7}$, yielding $O(r^{-12/7})$ messages. In the affine case take $p=r^{2/3}$, yielding $O(r^{-4/3})$.

The high-noise converse holds for measurable encoders, nonlinear readouts, and independent shared seeds. It uses Gaussian two-state overlap and the minimum variance of a subset of equally spaced queries. The value $5.01$ is a certified sufficient constant. The exact transition and its shape remain open. [High-noise proof](RAY_LOWER.md) · [Integer certificate](ray_overlap_certificate.py)

## Reproduction

Start in this directory. The Lake manifest locks mathlib to commit **fc4f59e577feb1a4956671bc04ac18aaaf8cd842** and fixes its transitive dependencies. The Lean toolchain is **4.36.0**.

~~~sh
lake exe cache get
lake build M2M3Exact
lake env lean M2M3Exact.lean
~~~

The last command prints the axiom dependencies even when the build is already current. The 12 declarations cover the endpoint risk transfer, tangent readout, centered-risk algebra, close-query spatial diameter, exponential change of coordinates, incidence inequalities, a scalar step of the ray converse and the sharp discrete grid variance bound. The Fourier integral, culling arguments and assembly of the continuous theorems are supplied as written proofs. [Lean source](M2M3Exact.lean) · [Compiler output](lean_verify.log)

The CPU run used Python 3.12.7, NumPy 1.26.4 and SciPy 1.13.1. The certificate only needs the Python standard library.

~~~sh
python -m pip install numpy==1.26.4 scipy==1.13.1
python finite_falsifier.py --output replay.json
python ray_overlap_certificate.py
~~~

The LP enumerates 128 distinct one-bit partitions of eight product atoms and optimizes the action per cell and query. Its primal and dual use independent solves. The 61 recorded configurations and the dyadic checks test the finite model; they do not estimate a continuous-source critical constant. [Methods and selected results](FINITE_CHECKS.md) · [Recorded JSON](finite_results.json) · [Python LP source](finite_falsifier.py)

[Pinned open questions](https://github.com/20171806011/EM-FloatFormer/blob/7c3cf9f47e5aba3cfc2d1ca979077a278547e663/docs/OPEN_QUESTIONS.md) · [Pinned M2 and M3 theorems](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md)
