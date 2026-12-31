### W4. A local spherical code with a global repair index

The distinction between two rates is essential. Demanding that a short inner decoder itself have error $O(\varepsilon)$ would insert a spurious $\log(1/\varepsilon)$ at fixed $\tau$. The full reader can instead repair the undecoded inner indices with a **single additional part of the same archive**.

**Coding lemma.** Suppose $(X,A,B)$ are iid across coordinates. $A$ is available at encoding, $B$ at decoding; $X$ is the target. Regard vectors as real $2m$-vectors with inner product $\operatorname{Re} z^*w$ and use real linear prediction. Use moments
$$
x=E|X|^2,\quad a=E|A|^2,\quad d=E|B|^2,\quad
e=E\langle X,A\rangle,\quad f=E\langle X,B\rangle,\quad c=E\langle A,B\rangle.
$$
Assume a uniform bound on $E\exp(\eta(|X|^2+|A|^2+|B|^2))$ for some $\eta>0$, and parameters in a compact neighborhood of $A=X,B=Y_s$ where $a,d>0$ and $\rho=c/\sqrt{ad}\in(0,1)$. For target inner rate $R'$ in a compact positive interval define
$$
D_{\mathrm{lin}}(R')= x-f^2/d-
(1-e^{-R'})\,\frac{(e-fc/d)^2}{a-c^2/d}. \tag{6}
$$
For sufficiently large $m$, $0<z<z_0$, there is a sequence (lengths multiples of $m$) of archives of rate at most $R'+z+C/\sqrt m+o(1)$ with
$$
D_{\mathrm{all}}\le D_{\mathrm{lin}}(R')+C/\sqrt m+o(1),\qquad
D_m\le D_{\mathrm{lin}}(R')+C/\sqrt m+C\exp(-c_0 m z^2)+o(1). \tag{7}
$$
Here $D_m$ counts $m$ side **symbols** $B$, not the cost to acquire one. Constants can be uniform in the indicated neighborhood. No claim of fast codebook search is made.

**Proof.** Choose $l\in(0,1)$ so that
$$
I=-\log(1-l^2),\quad J_0=-\log(1-l^2\rho^2),\qquad I-J_0=R'.
$$
Equivalently $l^2=(1-e^{-R'})/(1-\rho^2e^{-R'})$; both $l,l\rho$ stay in compact subintervals of $(0,1)$. Independently per block draw $L=\lceil e^{mI}\rceil$ independent uniform vectors $U$ on the real sphere of radius $\sqrt m$ in $\mathbb C^m$. Choose the index maximizing the real cosine with $A^m$. Zero vectors use a fixed direction; ties use the first index. The selected $U$ has norm $\sqrt m$. If recovered, use the predictor
$$
\widehat X = (f/d)B + \lambda (U-\theta B),\quad
\theta=\frac{lc}{\sqrt a\,d},\qquad
\lambda=\frac{l(e-fc/d)}{\sqrt a(1-l^2\rho^2)} .
$$
This is the least-squares projection for limiting inner products $m^{-1}\langle A,U\rangle=l\sqrt a,\ m^{-1}\langle B,U\rangle=lc/\sqrt a,\ m^{-1}\langle X,U\rangle=le/\sqrt a$. Subtract the projection onto $B$ and minimize the remaining scalar quadratic: the decrease is $l^2(e-fc/d)^2/[a(1-l^2\rho^2)]$, giving (6).

Here are details of the finite-$m$ bounds used for the selected vector and for decoding. Throughout this proof an exponential tail bound means $C\exp(-c_1 m y^2)$ for $0<y<y_0$ with fixed positive constants, allowed to change between uses.

1. Any empirical inner product or squared norm of $X,A,B$, divided by $m$, has that tail about its expectation. Each summand is bounded in modulus by the sum of squared norms. For a centered such scalar $V$, the inequality $e^t\le1+t+t^2 e^{|t|}/2$ gives $E e^{uV}\le e^{C u^2}$ uniformly for small $|u|$. Apply Markov to both signs with $|u|$ a sufficiently small constant times $y$. Denominators involving norms thus stay away from zero outside an exponentially small event.
2. For a fixed unit direction, the cosine of a uniform sphere vector has density proportional to $(1-t^2)^{(2m-3)/2}$ on $(-1,1)$. This follows by parametrizing by $(t,\sqrt{1-t^2}\,\xi)$ with $\xi$ on the unit $(2m-2)$-sphere: the tangent radius factor is $(1-t^2)^{(2m-2)/2}$ and the meridian speed is $(1-t^2)^{-1/2}$. The normalizer is between a constant and $C\sqrt m$ by integration over $|t|\le1/\sqrt m$ and the full interval. For $t$ in a compact subinterval of $(0,1)$ the cap probability $p_m(t)$ therefore has $\log p_m(t)=m\log(1-t^2)+O(\log m)$ uniformly: integrate over the full cap for the upper bound and its first $1/m$ for the lower. The maximum of $L$ cosines deviates from $l$ with the stated tail, using $L p_m(l+y)$ and $\exp[-L p_m(l-y)]$. Indeed $-\log(1-t^2)$ has derivative bounded below there, so for $my\ge C'\log m$ the polynomial factors are absorbed; otherwise $my^2$ is bounded and a larger prefactor suffices.
3. Conditional on the data and on the selected cosine, the perpendicular direction is uniform in the orthogonal sphere, since selection used only the cosines. Its projection onto a unit vector has the same type of tail down to $y=0$: bound its density by $C\sqrt m\exp(-c_2 mt^2)$ and integrate. Decomposing $U$ along and perpendicular to $A$ proves the three inner product claims with these tails. Large-norm exceptional events have exponentially small effect on expectations by Cauchy–Schwarz and the fourth-moment bound. Integrating the tails gives $O(1/\sqrt m)$ errors for expected inner products and hence for recovered risk. In particular the selected cosine with $B$ is within $y$ of $l\rho$ except with the same tail.
4. Rank **all** the candidate indices by decreasing real cosine with $B$ (deterministic tie rule). Let $D$ be the rank of the chosen one. For $0<y<y_0$,
$$
P\{\log D>m(R'+y)\}\le C e^{-c_3 m y^2}. \tag{8}
$$
Except on the tail event in step 3 the selected cosine exceeds $l\rho-\kappa y$, where $\kappa>0$ is small enough that the cap exponent decreases by at most $y/3$. The expected number of codewords above this threshold is $L p_m(l\rho-\kappa y)$ since the **unselected codebook** is independent of $B$; no independence conditional on winning is assumed. Markov's inequality and step 2 give (8), absorbing the same polynomial factors. Also $\log D\le\log L=O(m)$, so $E(\log D-mR')_+\le C\sqrt m$ by integration and the bound at $y_0/2$.

Assign independent uniform labels from $Q=\lceil e^{m(R'+z)}\rceil$ labels to the candidates. Store the chosen label. The local reader returns the first ranked index with that label. Its probability of using a wrong index is at most $P\{\log D>m(R'+z/2)\}+e^{-mz/2}$ by a union bound on earlier matches. A wrong codeword changes the root mean square prediction by at most $2|\lambda|$ on the block in normalized Euclidean norm. Cauchy–Schwarz and the uniform second moment bound give the last exponential in (7), with a possibly smaller exponent.

The encoder knows neither $B$ nor the within-label rank $D'$ of its chosen index. Nevertheless $E\log D'\le E\log(1+D/Q)\le\log 2+C\sqrt m$ by conditional Jensen on the labels. Over $q$ independent blocks, with probability tending to one $\sum\log D'_j\le q(C'\sqrt m+1)$ for a fixed sufficiently large $C'$: the summands are independent bounded for fixed $m$, so Chebyshev suffices. The number of candidate index tuples with that log-rank budget is at most
$$
e^{2q(C'\sqrt m+1)}\left(\sum_{j\ge1}j^{-2}\right)^q\le e^{2q(C'\sqrt m+1)}2^q
$$
by weighting rank tuples by their inverse squared product and comparing the tail to an integral. Use a further independent public random assignment of *whole index tuples* to that many labels times $e^q$, rounded up. Send just the actual tuple's label. The full reader lists using $B$ and the first labels and takes the unique match, with collision probability at most $e^{-q}$ conditional on list inclusion. Use a bounded codeword default otherwise. By the same norm estimate the loss increase tends to zero. The extra rate is $O(1/\sqrt m)$ including rounding. All tables are independent of the realized source; the hard message-cardinality bound holds for every table. This establishes (7). $\square$

**Application to W.** With $A=X,\ B=Y_s$, (6) is exactly $v e^{-R'}$. Choose $R'=R-2z$ with $z=c_4 h_*$ small enough that $v(e^{-R'}-e^{-R})<h_*/4$. Choose
$$
m=\left\lceil C_4 h_*^{-2}\log(e/\tau)\right\rceil
$$
with fixed $C_4$ large enough for the overhead to be $\le z$, the linear-risk remainder $<h_*/4$, and the local exponential $<\tau/4$. Acquire $B$ by reading all $P$ original chips in each of the $m$ rows. The full and local caps follow with room to spare. This proves the upper bound and, by arbitrarily small positive caps, existence of full-read archives approaching $b$. In particular taking $k\to\infty$ first at fixed $\varepsilon$ gives $b$, without moving the full budget when optimizing a row. $\square$

### W5. The entire fixed-depth limit

For fixed $P$ and the same known unit direction $u$ in each group let $w_k$ be the sum of the largest $\min(k,P)$ values of $|u_p|^2$, with $w_0=0$. Then
$$
\lim_{\varepsilon\downarrow0}F_{k,0}(\varepsilon)=\frac{s}{s+w_k}. 
$$
This is not a Gaussian approximation to an adaptive tree. For flat chips the curve is $s/(s+\min(k/P,1))$.

**Proof.** The upper bound ignores the index, uses the strongest chips and completes the Gaussian square. The case $w_k=0$ follows from W1. Otherwise increase the noise as in W1 using only the full cap $\varepsilon$. Give the decoder $H=(W,Y^t_{-J},J)$, enough to simulate all other groups with independent transverse noise. In the target row write the shared signal as $L=X_J+\sqrt\delta\,G$ with independent standard $G$, so the row is $uL+$ iid variance-$s$ noise. Multiplying a chip by $\overline u_p$ gives a Gaussian increment of mean $|u_p|^2 L$ and variance $s|u_p|^2$. Zero chips can be simulated independently. The sum of widths requested along any path is $\le w_k$. Give a still stronger observer the endpoint divided by its width,
$$
U=L+\sqrt{s/w_k}\,G_1 .
$$
It can simulate all adaptively chosen increments: split a remaining increment $V$ of width $w$ into one of width $z\le w$ and the remainder by taking $(z/w)V$ plus independent variance-$sz(1-z/w)$ Gaussian noise, then subtracting from $V$. Conditional on $L$ these two increments have the right means and variances and zero cross covariance, hence are independent. At every step condition on the exposed history only; the unused increment still has the required conditional law given $L$ and the remaining width. This proves the simulation, including decisions based on other rows.

Couple the scalar side as $U=Y^t_J+\sqrt\alpha G_2$, $\alpha=s(1/w_k-1)$, with $G_2$ independent of the whole matched observation and archive. The law of $(H,X_J,U)$ is unchanged. Regression conditional on $X_J,H$ gives
$$
E[Y^t_J|X_J,H,U]=(\alpha X_J+t U)/(t+\alpha).
$$
It follows that
$$
E[X_J-Y^t_J/(1+t)|H,U]=
\frac{t(1+t+\alpha)}{(t+\alpha)(1+t)}
\left(E[X_J|H,U]-\frac{U}{1+t+\alpha}\right).
$$
By conditional Jensen the left side has squared $L^2$ norm at most $v_t-d(t)\le\zeta$ since $U$ is a degradation of the whole side record given $H$. The multiplier is at least $s/(1+s)$. Therefore the best enhanced decision has risk at least $v_{t+\alpha}-\zeta(1+s)^2/s^2$ by projection. Transfer the **original** depth-$k$ decision between $s$ and $t$ by clipping as in W3 and (3); for fixed clipping levels the loss difference vanishes as $\varepsilon\to0$ since $\delta\le C_\zeta\varepsilon$. Send both truncation errors to zero, then $\zeta\downarrow0$. This gives $v_{s+\alpha}=s/(s+w_k)$. $\square$
