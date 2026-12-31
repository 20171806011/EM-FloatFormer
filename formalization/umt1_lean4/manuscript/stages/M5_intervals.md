## Finite certificates for the circular experiment

### IV1. Harmonic power and frame loss from one positive series

This appendix tightens the finite bounds in EQ9 and GX4b by a different integration method. In the scalar pilot experiment of GX1 with total energy $s$, write $v_k(s)$ for the expected squared modulus of the conditional $k$-th harmonic, so $v_k(\gamma)$ is EQ9's $v_k$. The angular expansion at the end of GX4b gives the magnitude $(s x)^{k/2}b_k(sx)/b_0(sx)$ at $x=|U|^2$: to integrate a mode of order $k$, keep precisely the powers whose indices differ by $k$. Multiply the squared magnitude by the density of $x$ to obtain the following integrand. The finite certificate is `repro/check_review_circle.py`.

For $s>0$, $b_j(u)=\sum_{l\ge0}u^l/[l!(l+j)!]$, put
$$
 f_{k,s}(x)=e^{-s-x}(s x)^k b_k(sx)^2/b_0(sx).
$$
Integrating over $x\ge0$ gives $v_k(s)$, and $1-v_1(32)$ is the circle frame MMSE at effective pilot SNR 32. The checks use $s=1$, $k=4,8,16$ and $s=32$, $k=1$. Beyond $x=144$ the integral is bounded by the tail of $|\sqrt{s}+W|$, at most $(3/8)^{121}$ and $(3/8)^{40}$ respectively, by $e>8/3$.

Use panels $x=c+h t=(n+b t)/(8s)$, $-1\le t\le1$. Choose dyadic $b$ so $H=4h$ satisfies $H\min(s,\sqrt{s/c})\le1/2$. This follows from $b=1$ or $n\ge8b^2$; exact coverage is checked as the subintervals are produced. For $B(x)=b_0(sx)$,
$$
  B'(x)/B(x)=s b_1(sx)/b_0(sx)\le\min(s,\sqrt{s/x})
$$
by the series and $I_1/I_0\le1$. Hence $B(c+H)/B(c)\le e^{1/2}<5/3$ (for the last strict inequality sum the exponential series through degree two and bound the tail by a geometric series). To bound the sum of absolute Taylor coefficients weighted by $4^i$, expand $1/B(c+h t)$ using the geometric series in $[B(c+h t)-B(c)]/B(c)$. The absolute coefficient sum for this argument is at most $2/3$. Other than the exponential $e^{-ht}$, all remaining numerator factors have nonnegative coefficients. Using $(s x)^k b_k(sx)^2\le B(x)^2$ and $e^{-s-c}B(c)\le1$, the weighted absolute sum for the whole integrand is at most
$$
 e^{-s-c+H}\frac{B(c+H)^2}{2B(c)-B(c+H)}
 \le(25/3)\,3^{\lceil H\rceil}.
$$
Thus discarding degrees $>D$ costs at most $2h(25/3)3^{\lceil H\rceil}4^{-(D+1)}$ per panel, including its width. This bound uses a convergent majorant for the reciprocal, not a heuristic derivative estimate.

For implementation set $q=8s$. Use $b_j'=b_{j+1}$, first evaluating the two largest needed orders at $n/8$ by positive series with subsequent ratios at most $1/2$; then recurse down using $b_j=(j+1)b_{j+1}+(n/8)b_{j+2}$. The coefficient for order $k$, degree $i$ is $b_{k+i}(n/8)(b/8)^i/i!$. The coefficients of the square divided by $b_0$ are enclosed by signed triangular division with strictly positive constant denominator. For the remaining polynomial-times-exponential factor write
$$
 T_i=q^{k+i}i!\,[t^i]\,x^k e^{-ht},\qquad
 T_0=n^k,\quad T_{-1}=0.
$$
Differentiating gives $n T_{i+1}=b[((k-i)q-n)T_i-b q i T_{i-1}]$. The integers are exact by direct binomial expansion. The program verifies the exact divisions in this recurrence, uses a common denominator containing the least common multiple of $1,\ldots,D+1$, integrates even powers via $2/(i+1)$, and encloses $e^{-s-c}$ by outward powering of alternating bounds for $e^{-1/q}$. All signed grid divisions are directed. The two runs use $(D,\text{decimal grid digits})=(74,226),(38,176)$.

The following are strict bounds: if the middle column is $B$, then $B<10^{38}v_k(1)<B+1$. The last column, for these fixed energies, is the **first integer $m$ with $m v_k/k^2\ge1$**, not an operational gain threshold.

| $k$ | $B$ | first such $m$ |
|---:|---:|---:|
| 4 | 617520252837844074326974543670794724 | 2592 |
| 8 | 102112152180636859183272319341373 | 62676184 |
| 16 | 27024553679337374560624 | 947286689865795270 |

At total pilot energy 32 we get
$$
     0.015752203963310<\Delta_g(32)<0.015752203963311. \tag{IV1}
$$
The enclosing interval has width $10^{-15}$. It is inside the earlier Poisson-mixture enclosure. These are finite inequalities, not substitutes for GX2 or EQ10.
