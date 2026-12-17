# Gaussian overlap and numerical integration

Use the centered unit-variance Gaussian probability measure $\gamma$ on $\mathbb R$. Define $s(t)=1/\cosh t$, $A(y)=e^{-y^2/8}$, and
\[
I(y)=\int_{\mathbb R}s(yg/2)\,d\gamma(g),\qquad H(y)=A(y)I(y)/2.
\]
The two-source risk inequality follows by completing the square against the actual shifted densities. `harmonic_gaussian` identifies their harmonic overlap pointwise, and `gaussian_risk_floor` integrates it for any reader with finite density-weighted squared losses. Centering and scaling the sensor account for a general Gaussian noise standard deviation. [Binary risk proof](BinaryRisk.lean) · [Protocol application](../m2_stein_closure/THEORY.md)

## A positive lower bound

For every real $t$, $\cosh t\le e^{t^2/2}$ gives $s(t)\ge e^{-t^2/2}$. With $a=y^2/8$, the exponential tangent inequality gives
\[
s(yg/2)\ \ge\ e^{-ag^2}
= e^{-a}e^{a-ag^2}\ \ge\ e^{-a}(1+a-ag^2).
\]
Integration uses $\int g^2\,d\gamma(g)=1$. Since $s\le1$, the lower and upper bounds valid for every $y$ are
\[
\tfrac12e^{-y^2/4}\le H(y)\le\tfrac12e^{-y^2/8}.
\]
The lower bound establishes strict positivity even for the large fixed radii in the coarse density argument. The sharper node-specific bounds in the numerical certificates use the integral itself.

## Differentiation under the Gaussian integral

The two scalar derivatives are $s'(t)=-\sinh(t)/\cosh^2(t)$ and $s''(t)=s(t)(1-2s(t)^2)$. Both have absolute value at most one. The two derivatives of $s(yg/2)$ with respect to $y$ therefore have integrable majorants $|g|/2$ and $g^2/4$ that work for every $y$. The first absolute Gaussian moment is at most one by $2|g|\le1+g^2$. Dominated differentiation gives $|I'|\le1/2$ and $|I''|\le1/4$. Substitution in the product rule gives
\[
|H'(y)|\le (|y|/4+1/2)/2,\qquad
|H''(y)|\le (y^2/16+|y|/4+1/2)/2.
\]
The second bound is strictly below two on $|y|\le 550001/100000$, which includes every outer integration node. At the origin $s(0)=1$, $s'(0)=0$ and $s''(0)=-1$. The product rule gives $H''(0)=-1/4$, so global convexity of $H$ would be false.

## The two outer meshes

On a cell $[a,b]$ in the numerical range the function $y\mapsto H(y)-y^2$ is concave. If $L\le H(a)$, $U\le H(b)$, and $0\le t\le1$, its chord inequality gives
\[
H((1-t)a+tb)\ge(1-t)L+tU-t(1-t)(b-a)^2
\ge(1-t)L+tU-(b-a)^2/4 .
\]
For positive corrected heights $l,u$ this affine lower bound also gives
$1/H\le (1-t)/l+t/u$. Multiplying by positive denominators reduces the latter inequality to $t(1-t)(l-u)^2\ge0$. The shell integral uses this reciprocal bound. The tent integral instead multiplies the affine lower bound by the nonnegative factor $(d-x)x^2$.

## The inner trapezoidal rule

For $h_y(x)=e^{-x^2/2}s(xy/2)$ and $y\ge0$, the product rule gives $|h_y''(x)|\le 1+y+y^2/4$. The Gaussian factor $E(x)=e^{-x^2/2}$ satisfies $|E|,|E'|,|E''|\le1$ on the entire real line. Indeed $|x|\le e^{x^2/2}$ and $|x^2-1|\le e^{x^2/2}$ follow from the nonnegative quadratic Taylor lower bound for the exponential. The $3,072$-cell composite trapezoidal rule on $[0,8]$ therefore has error at most $8(1+y+y^2/4)/(12\cdot384^2)$. The integrand is even and nonnegative. Discarding $x>8$ from the positive half-line and multiplying by $e^{-y^2/8}/\sqrt{2\pi}$ gives a lower bound on the full $H(y)$. This stage uses no Gaussian tail approximation. [Inner integrand derivatives and quadrature](GaussianTrapezoid.lean) · [Conversion to the full overlap](GaussianNodeBound.lean)

A two-sided enclosure uses the same inner mesh. On the half-line $x>8$ the inequality $(x-8)^2\ge0$ gives $h_y(x)\le e^{32-8x}$. Its integral on that half-line is $e^{-32}/8$. The theorem `overlap_trapezoid_upper` adds precisely this tail and the trapezoidal error to the mesh sum before normalization.

[Sech bounds](GaussianSech.lean) · [Gaussian moments and dominated differentiation](GaussianMoments.lean) · [Overlap bounds](GaussianOverlap.lean) · [Chord inequalities](GaussianChord.lean) · [Real exponential and rational sech enclosures](GaussianNumerics.lean) · [Kernel replay and scope](COVERAGE.md)
