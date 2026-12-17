# From Gaussian samples to integer lower heights

Let \(U=10^{18}\), \(m=384\), \(n=8m=3072\) and \(x_k=k/m\). The Gaussian half-line reduction, positivity of the omitted tail, and the inner composite trapezoid remainder give the lower bound

\[
 H(y)\ \ge\ e^{-y^2/8}(2\pi)^{-1/2}
 \left(T_n(y)-\frac{8(1+y+y^2/4)}{12m^2}\right),\qquad
 T_n(y)=\operatorname{Trap}_{[0,8]}\big[e^{-x^2/2}\operatorname{sech}(xy/2)\big].
\]

The integer procedure below uses only lower bounds. It never needs a positive lower bound for the Gaussian tail.

1. For \(0\le a\le256\), evaluate the degree-nine alternating exponential polynomial at \(z=a/256\). Multiply by \(U\), floor to a natural number, and square eight times, flooring after every division by \(U\). Call the result \(e_-(a)\). If the polynomial is negative, natural flooring returns zero, which also bounds the exponential from below. The degree-nine lower Taylor inequality and monotonicity of squaring on nonnegative numbers give \(e_-(a)/U\le e^{-a}\).
2. Form \(g_k=e_-(x_k^2/2)\) for \(1\le k\le3072\). For each radius \(y\), put \(\rho=e_-(y/(2m))\), \(u_0=U\), and \(u_k=\lfloor u_{k-1}\rho/U\rfloor\). Induction gives \(u_k/U\le e^{-yx_k/2}\le1\). The monotonicity of \(2u/(1+u^2)\) on \([0,1]\) gives an integer lower sample
   \[
   t_k=\left\lfloor \frac{2g_k u_k U}{U^2+u_k^2}\right\rfloor,\qquad
   t_k/U\le e^{-x_k^2/2}\operatorname{sech}(yx_k/2).
   \]
3. The lower trapezoid numerator is \(U+2\sum_{k=1}^{3071}t_k+t_{3072}\). Divide by \(2mU\), and subtract the displayed remainder to obtain the rational \(C(y)\). Let \(p=e_-(y^2/8)\) and \(b=398942280401432677\). The inequality \(b/U\le(2\pi)^{-1/2}\) follows from the explicit twenty-decimal upper bound for \(\pi\). Natural flooring of \(C(y)\,p b/U\) gives the integer lower height \(h_-(y)\). If \(C(y)<0\), its natural floor in this expression is zero. If \(C(y)\ge0\), multiplication by the nonnegative prefactor bounds preserves the inequality.

[InnerArithmetic.lean](InnerArithmetic.lean) defines these numerical operations. [InnerBounds.lean](InnerBounds.lean) relates each operation to real inequalities. [InnerSum.lean](InnerSum.lean) identifies the weighted recursion with Mathlib's finite trapezoid up to a one-sided inequality. [InnerNode.lean](InnerNode.lean) composes the analytic error, the normalization and the rounded integer into the statement \(h_-(y)/U\le H(y)\), for rational \(0\le y\le6\).

The verifier can generate finite audit modules using \(\texttt{python -B inner_certificate.py --emit-dir DIR}\). The shared base has 3072 positive-index samples. The audited radii are the historical shell's 257 nodes, the historical tent's 1025 nodes, the refined shell's 1025 nodes, and the asymmetric test's 1024 right endpoints. On the two new meshes a unit of table height is \(10^{-12}\), so the comparison multiplies each table integer by \(10^6\). Reading the tables by importing their original Lean declarations ties these checks directly to the outer sums. The audit also checks each block length.

The historical chunks share boundary nodes. Each repeated boundary is checked in both chunks. Splitting each family into pages limits the size of individual kernel reductions and exposes the affected block if a comparison fails. The optional \(\texttt{--pilot}\) generates the common base and only the first radius in each family. A pilot is insufficient evidence for the four full mesh checks. The execution record and [coverage inventory](COVERAGE.md) identify the actual replay scope.
