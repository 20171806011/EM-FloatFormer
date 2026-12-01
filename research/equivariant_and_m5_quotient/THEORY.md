# Multi-window electromagnetic coordinates and one-read risk on branched channels

At the base revision of this worktree, Question 2 and M5 ask what the receiver can retain and what it can distinguish. The first theorem gives the quotient and the reconstruction map. The second uses the distribution of the **observable message** to characterize the risk. The nonzero-window domain and the direction of the angle readout determine the first answer. The order of compression and measurement determines the second. [Open questions](../../docs/OPEN_QUESTIONS.md) · [Previous M5 results, §3](../stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md)

## Theorem 1. Gauge orbits, angle lifts, and physical units

Let $m\ge1,\ z_j=r_j u_j$ with $r_j>0,\ u_j\in S^1$, and $t=\Delta t_{\rm samp}>0$. The displayed action in the question leaves the carrier unspecified. Initially work on a slice of fixed, known $f_c$. The state space is $D=(\mathbb C^\times)^m\times\mathbb R_+$. For $s=(g,\lambda,v,w_1,\ldots,w_m)$ the action is
$$
       (r_j,u_j,t)\longmapsto(gr_j,vw_j u_j,\lambda t).
$$
Componentwise multiplication gives the identity and composition laws. The kernel is $g=\lambda=1,\ (v,w_1,\ldots,w_m)=(v,v^{-1},\ldots,v^{-1})$. Consequently the global phase and all $m$ local phases together have effective rank $m$.

### 1a. Maximal invariants and minimum continuous dimension

A maximal invariant is constant on orbits and separates every two different orbits. For the physically specified generators, choose a set $S$ of windows free to rotate independently, and independently turn each of common gain, global rotation and clock dilation on or off. Write $k=m-|S|$. Form the following coordinates.

| Coordinates | Choice of symmetry | Retained coordinates |
|---|---|---|
| Magnitudes | fixed gain / free common gain | all $r_j$ / the ratios $r_j/r_1,\ 2\le j\le m$ |
| Phases | local rotations on $S$ only | all $u_j$ for $j\notin S$ |
| Phases | local rotations on $S$ and global rotation | if $k>0$, choose $i\notin S$ and retain $u_j\bar u_i$ for $j\notin S,\ j\ne i$. The list is empty if $k=0$ |
| Sample period | fixed clock / free dilation | $t$ / empty |

The local-phase row first removes precisely the selected phases, including the cases $S=\varnothing$ and $S=\{1,\ldots,m\}$. Let $G,C,P\in\{0,1\}$ indicate gain, clock and global rotation respectively. The quotient, with its quotient topology, is diffeomorphic to
$$
 \mathbb R^{a}\times (S^1)^b,\qquad
 a=m-G+1-C,\quad b=k-P\,\mathbf 1_{\{k>0\}}.                         \tag{G}
$$
Positive coordinates in the table are identified with real coordinates by logarithms. To prove (G), choose a representative by setting $r_1=1$ when gain is free, $t=1$ when the clock is free, and the reference phase to 1 when global rotation acts on the surviving phases. Set the freely rotating phases to 1 using the respective local rotations after fixing the global rotation. These operations yield a smooth section of the invariant map. Equal coordinates give the same representative. Each normalization is a group element, so two states with that representative lie on one orbit. The section and the invariant map descend to mutually inverse continuous maps, smooth in the displayed coordinates. The full action leaves just $m-1$ amplitude ratios. Removing global rotation alone leaves all relative phases, whereas an independent rotation of a single window changes every phase difference involving that window.

More generally, this description extends to combined subgroups if the symmetry of interest is a constraint on the generators themselves. In log-polar coordinates $D$ is the abelian Lie group $A=\mathbb R^{m+1}\times(S^1)^m$, and the action of a subgroup $H$ is translation by its effective image $I\subset A$. Under the exponential cover $\pi:\mathbb R^{2m+1}\to A$ (imaginary angles periodic modulo $2\pi$), its exact topological quotient is $\mathbb R^{2m+1}/\pi^{-1}(I)$. Indeed both projections are open, onto, and identify exactly the same pairs. For a closed image, the closed subgroup of the covering vector space is a vector subspace $V$ plus a lattice of rank $l$ in $V^\perp$. One way to see this is to take $V$ as the largest vector subspace in the subgroup. The orthogonal projection equals its intersection with $V^\perp$ and is closed. If this intersection had nonzero elements converging to zero, a subsequence of their unit directions would converge. Integer multiples approaching each real multiple of the limiting direction would put a new line in the intersection. It is therefore discrete. Independent subgroup elements spanning its real span generate a lattice of finite index, since representatives lie in a compact fundamental parallelepiped and a closed discrete subgroup meets it in finitely many points. The group is thus a finitely generated torsion-free abelian group of the same rank as the lattice. Taking linear coordinates in that span proves the product form with $a=2m+1-\dim V-l,\ b=l$. For nonclosed $I$ an orbit is nonclosed. A continuous real-valued vector invariant has closed level sets, so it cannot separate all such orbits.

**Minimum dimension.** For a product $\mathbb R^a\times(S^1)^b$, the intrinsic dimension is $d=a+b$. If the individual slots must be ordinary real numbers and the encoding continuous and injective, the minimum is $d$ for $a>0$, $b+1$ for $a=0,\ b>0$, and zero for a point. For the lower bound, a chart contains an open set in $\mathbb R^d$. An injection of that set into fewer real coordinates, composed with the coordinate inclusion in $\mathbb R^d$, contradicts invariance of domain. A compact positive-dimensional torus cannot inject into $\mathbb R^d$ either, since its compact image would be open by invariance of domain. For the upper bound start with $\mathbb R^a,\ a>0$. Each time a circle is appended, replace any one ordinary real coordinate $s$ by the two Cartesian coordinates of $e^s u$; the image is open and the inverse continuous. With only circle factors, restrict the embedding of $\mathbb R\times(S^1)^b$ to the slice $s=0$. These bounds assume continuous encodings. A measurable scalar angle has different regularity.

**The projective quotient and reconstruction.** Suppress $t$ temporarily. For common gain and global rotation write
$$
 h_1=1,\qquad h_j=\frac{z_j}{z_1}
             =\frac{z_j\overline{z_1}}{|z_1|^2},\qquad
 P=\frac{zz^*}{\sum_\ell |z_\ell|^2}.
$$
The map $z\mapsto (h_2,\ldots,h_m)$ induces a diffeomorphism
$$
 (\mathbb C^\times)^m/\mathbb C^\times
   \ \cong\ (\mathbb C^\times)^{m-1}
   \ \cong\ \{[z]\in\mathbb{CP}^{m-1}: z_j\ne0\text{ for every }j\}.
$$
The inverse sends $h$ to the orbit of $(1,h_2,\ldots,h_m)$. Also $P_{j1}/P_{11}=h_j$ and $P=hh^*/\|h\|_2^2$, so the normalized Hermitian matrix gives the same complete invariant, with redundant entries. For $m\ge2$ this open projective subset is noncompact and excludes the coordinate hyperplanes. The whole projective space arises from $\mathbb C^m\setminus\{0\}$. For $m=1$ both quotients are a point.

There are exactly $2m-2$ ordinary real coordinates in the complex ratios. Adjoining the complex anchor $z_1=r_1u_1$ and $t$ reconstructs $z_j=z_1h_j$ and uses exactly $2m+1$ ordinary real coordinates in total. The original domain is open in $\mathbb R^{2m+1}$, so the lower bound above applies. The pair $r_1,u_1$ has two **intrinsic** degrees of freedom. Storing $r_1,\Re u_1,\Im u_1$ separately uses three real slots with one constraint. The observed anchor is relative to the receiver oscillator. Identifying an external absolute phase requires calibration to that reference. Power data $r_j^2$ leave an entire $(S^1)^m$ fiber, or $m-1$ relative phases after quotienting by global phase. Keeping $u_j=z_j/|z_j|$ retains the reference phase and loses the magnitudes. Keeping only $u_j\bar u_1$ loses the common phase as well as the magnitudes.

**Equivariance of individual outputs.** The ratio $h_j$ transforms by $w_j\bar w_1$, the lag $u_j\bar u_i$ by $w_j\bar w_i$, and the anchor $z_1$ by $g v w_1$. For a scalar complex readout with prescribed character $g^\eta\lambda^d v^{n_0}\prod_j w_j^{n_j}$, $n_j,n_0\in\mathbb Z$, a nonzero readout exists only if $n_0=\sum_j n_j$, by applying the action kernel. In that case all such readouts have precisely the form
$$
       r_1^\eta t^d\Big(\prod_j u_j^{n_j}\Big)
       F(r_2/r_1,\ldots,r_m/r_1).
$$
Dividing out the displayed nowhere-zero factor makes the readout invariant, so (G) supplies $F$. Conversely substitution gives the specified character. This classification makes explicit which answers require an equivariant phase or gain reference.

### 1b. The circle obstruction and the loss that detects it

For continuous $f:S^1\to\mathbb R$, the function $F(s)=f(e^{is})-f(-e^{is})$ is continuous, and $F(\pi)=-F(0)$. The intermediate value theorem yields $s\in[0,\pi]$ with $F(s)=0$. The two antipodes are distinct, so $f$ is never injective. A continuous real lift of the identity on $S^1$ would be injective and is therefore impossible. If a continuous scalar encoder gives both antipodes the same code, any decoder returning $d\in\mathbb C$ has average squared error $(|d-u|^2+|d+u|^2)/2=1+|d|^2$ on this pair.

The principal chart $A(u)=\operatorname{Arg}(u)\in[-\pi,\pi)$ is measurable. Take $h(s)=e^{is}$ on the whole real line. Then $h(A(u))=u$, and the **exact modulus of continuity** of $h$ for a real displacement bounded by $\delta\ge0$ is
$$
 \sup_{|s-t|\le\delta}|h(s)-h(t)|=2\sin(\min\{\delta,\pi\}/2)\le\delta .
$$
This follows from the chord formula, with equality in the supremum at separation $\min\{\delta,\pi\}$. The phasor embedding $u\mapsto(\Re u,\Im u)$ is isometric for chordal distance and 1-Lipschitz for geodesic distance. Rotation acts by an orthogonal matrix. Both representations reconstruct the phasor with zero excess loss at the cut.

For a noise calculation let $U=e^{i\Theta}$ be uniform, let $\eta$ be **independent** additive phase noise, $V=Ue^{i\eta}$, and $\rho=\mathbb E e^{-i\eta}$. Conditional on each $\eta$, $V$ is uniform, hence independent of $\eta$. Thus $\mathbb E[U\mid V]=\rho V$, and squared complex loss has Bayes risk $1-|\rho|^2$. The decoder $h(s)=\rho e^{is}$ of $A(V)$ attains it, with Lipschitz constant $|\rho|\le1$. Its risk at each fixed phase is the same by rotation, so it also attains minimax risk over the unknown phase. For $\eta\sim N(0,s^2)$ the risk is $1-e^{-s^2}$. The unshrunk decoder $h(s)=e^{is}$ has risk $2(1-\Re\rho)$, identically for chart and phasor inputs. Taking $s\downarrow0$ already contradicts a positive noise-independent $c/L$ for $L=1$.

Two precise cut penalties concern **real principal-angle loss**.

1. For a fixed rotation $0\le d\le2\pi$ under the uniform prior, $A(e^{id}U)-A(U)=d$ off a cut-crossing set of probability $d/(2\pi)$, and equals $d-2\pi$ on that set (up to endpoints). The mean squared raw difference is $d(2\pi-d)$. The squared chord distance is $4\sin^2(d/2)$. Conditioning gives the corresponding expectations for independent random $d$ reduced modulo $2\pi$.
2. Suppose $H:S^1\to\mathbb R$ is $L$-Lipschitz for geodesic distance and **the target is $A$**. At inputs with angles $\pm(\pi-s)$, $0<s<\pi$, their target values differ by $2\pi-2s$ and their estimates differ by at most $2Ls$. The sum of the two absolute errors is at least $[2\pi-2(1+L)s]_+$. The sum of their squares is at least half the square of this quantity. Integrating over $0<s<\pi/(1+L)$ with uniform density $1/(2\pi)$ gives
   $$
      \mathbb E\bigl(H(U)-A(U)\bigr)^2\ \ge\ \frac{\pi^2}{3(1+L)} .
   $$
   For $L\ge1$ equality holds. Put $s_0=\pi/(1+L)$. On $|\theta|\le\pi-s_0$ set $H(e^{i\theta})=\theta$. On the two remaining arcs set it to $\operatorname{sign}(\theta)L(\pi-|\theta|)$. The endpoint values agree, the slopes on every arc have absolute value at most $L$, and shortest-arc integration proves the global Lipschitz bound. The paired inequalities above are equalities throughout the contributing arcs. Reversing the direction of the Lipschitz map or changing the loss changes this conclusion.

### 1c. Clock weights and identifiability in Hz, radians, and seconds

An output with units $\mathrm{Hz}^\alpha\mathrm{s}^\beta\mathrm{rad}^\gamma$ has clock weight $d=\beta-\alpha$, because Hz is inverse seconds and angles have dimension one. Unit labels can still distinguish a cycle from a radian. There is no constraint $\alpha=-\beta$ on the two powers. Hz alone has $(\alpha,\beta)=(1,0)$, seconds alone $(0,1)$. The time and frequency **transformation weights** are opposite. [BIPM, SI Brochure §2.3.4](https://www.bipm.org/en/si-brochure-9)

For any scalar readout on $D$, with no regularity requirement, the following statements are equivalent.
$$
 \bigl[\ \forall z,\ t,\lambda>0:\ T(z,\lambda t)=\lambda^d T(z,t)\ \bigr]
 \quad\Longleftrightarrow\quad
 \bigl[\ \exists F,\ \forall z,\ t>0:\ T(z,t)=t^d F(z)\ \bigr].
$$
Here $z\in(\mathbb C^\times)^m$ throughout. Set $F(z)=T(z,1)$ in a fixed system of units and apply the law at the unit clock with $\lambda=t$. The reverse implication follows by multiplication. If $T$ is also invariant under gain and global phase, $F$ factors through the Hermitian ratios by 1a. If the independent carrier metadata transforms as $f_c\mapsto f_c/\lambda$, the same normalization gives $T=t^dF(z,t f_c)$. A carrier treated as fixed under dilation is instead an additional argument of $F$. Recording an independently varying carrier adds one real degree of freedom to the raw state.

For sample lag $k>0$, a **lifted** phase advance $\delta$ in radians gives angular CFO $\omega=\delta/(kt)$ in rad/s, cyclic CFO $f=\delta/(2\pi kt)$ in Hz, and lag $kt$ in seconds. The normalized phase advance is clock-invariant in the stated action, while $\omega,f,kt$ have weights $-1,-1,+1$ respectively. If only $u_j\bar u_i$ is known, the possible phase advances are $\delta+2\pi n$ and the possible frequencies differ by $n/(kt)$, $n\in\mathbb Z$. A band restriction or further information must choose a lift before reporting a unique unwrapped CFO. Local rotations multiply this phase-lag phasor by $w_j\bar w_i$. An unrestricted independent phase change at either endpoint precludes an invariant physical CFO from that pair alone. Holding $z$ fixed while omitting the clock forces any clock-blind answer to be identical on all dilations. For $d\ne0$ an everywhere equivariant such answer must vanish. Reusing a nonzero old-clock answer instead of the correct dilated answer produces a ratio $\lambda^{-d}$. Actual resampling of a continuous waveform can also change $z$. The theorem concerns the dilation action specified in the question.

## Theorem 2. Risk on nonlinear preimages under a shared measurement action

Fix a query $q$. The two Gaussian noises are independent standard normals and independent of the state and protocol randomness. Write $T=T_q$, $\tau,\sigma>0$, $N=2^b$, and let $P$ be the given prior. The derivative bound makes $T$ bounded on the compact interval. Translate its range into $[0,D]$, where $D=\sup T-\inf T$. Assume all channel means and encoders are measurable and finite. The action menu is nonempty. A stochastic encoder is a probability vector $e_m(w)$, $1\le m\le N$, depending only on the observed $w=Y_0$. Each message selects one action $a_m=a(m,q)$ for every state giving that message. Write $g_s(t)=(2\pi s^2)^{-1/2}\exp(-t^2/(2s^2))$.

### 2a. Exact Bayes and worst-state formulas

Define the message probabilities, transcript likelihoods and evidence densities by
$$
 h_m(x)=\int e_m(w)g_\tau(w-\psi(x))\,dw,\quad
 L_m(x,y)=h_m(x)g_\sigma(y-\phi_{a_m}(x)),\quad
 s_m(y)=\int L_m(x,y)\,dP(x).
$$
The optimal integrated squared risk for this policy equals
$$
 \mathcal F(P;e,a)=\frac12\sum_{m=1}^N\int_{\mathbb R}
 \frac{\displaystyle\iint (T(x)-T(x'))^2 L_m(x,y)L_m(x',y)\,
                 dP(x)dP(x')}{s_m(y)}\,dy.                 \tag{1}
$$
A term with zero evidence is zero. The optimal Bayes risk is exactly $\inf_{e,a}\mathcal F(P;e,a)$. For a finite post-query family with prescribed query weights independent of $X,Y_0$, take the weighted sum of (1) **inside** this infimum, sharing $e$ across all queries. Their targets, decoders and actions can depend on $q$. For a worst-query criterion, optimize the specified worst risk with a common $e$. A distribution on queries or a worst-query convention is needed to assign a single number to an unspecified collection.

**Proof.** The displayed likelihood is the exact conditional density of $(M,Y_1)$ against counting measure times Lebesgue measure. Conditional on $(m,y)$, the posterior is $L_m(x,y)dP(x)/s_m(y)$. For any scalar $d$, posterior squared loss equals posterior variance plus the squared distance of $d$ from the posterior mean. Choosing that mean attains the lower bound. For independent copies $V,V'$ under any one posterior, $\operatorname{Var}(V)=\frac12\mathbb E(V-V')^2$. Integrating this identity gives (1), including non-atomic priors. Infimizing over admissible policies proves the claim. For known-prior integrated risk, private or public independent randomization cannot improve the unrestricted optimum over deterministic codes. Realize the randomization with independent uniform seeds, fix the decoder, and average the risks with seeds frozen. Some seed or arbitrarily near-optimal seed is at least as good as the average up to an arbitrary tolerance. Reoptimizing that decoder can only help.

There is also an exact **pointwise minimax** form, with a different order of operations. For fixed $e,a$ and unknown $x\in[0,1]$,
$$
 \inf_d\sup_x \mathbb E_x(d(M,Y_1)-T(x))^2
       =\sup_{P_f}\mathcal F(P_f;e,a),                    \tag{2}
$$
where $P_f$ ranges over **finite-support** probability measures on the state interval. Take the outer infimum over the allowed $e,a$ for optimal worst-state risk. If public randomization is part of that policy class, condition the likelihood on its seed and include the observed seed in the transcript in (1) and (2). No interchange with the outer policy infimum is used.

**Proof.** Clip the decoder to $[0,D]$. All transcript laws are dominated by the same probability measure $\rho$, chosen as a uniform positive mass per message times a Cauchy density on the real observation (times the seed law if present). The set $H=\{d\in L^2(\rho):0\le d\le D\}$ is closed, convex, bounded and thus weakly compact. For each $x$, the risk $r_x(d)$ is convex and strongly continuous on $H$. Indeed truncate $dP_{\rm tr}^x/d\rho$ at a large constant, use $L^2(\rho)$ convergence on the truncated part and bounded loss on the integrable tail. Its sublevel sets in $H$ are therefore weakly closed. For a finite list $x_1,\ldots,x_k$ the set of vectors $v_i\ge r_{x_i}(d)$ for some $d\in H$ is convex and closed by compactness and lower semicontinuity. If $(t,\ldots,t)$ lies outside, a strictly separating linear functional has nonnegative coefficients because the set is closed under coordinatewise increases. Normalizing those coefficients gives a finite prior with optimal risk strictly greater than $t$. For every $t>\sup_{P_f}\mathcal F(P_f;e,a)$ the sublevel sets $r_x\le t$ consequently have the finite intersection property. Their intersection in $H$ is nonempty. This proves the upper direction of (2) by letting $t$ decrease. Every finite-prior optimum lower-bounds worst-state risk, which proves the reverse direction.

A third criterion sometimes called minimax is the supremum over densities satisfying the stated bounds. If this class is nonempty it contains the uniform density. If $R_U^*$ is the known uniform-prior optimum, then
$$
 R_U^*\le\inf_{\rm protocol}\sup_{c_0\le p\le C_0}R_p
                   \le C_0 R_U^* .
$$
This follows by testing the uniform density in the lower bound and using a uniform-prior near-optimal protocol with $R_p\le C_0 R_U$ in the upper bound. For a single specified density one likewise has $c_0R_U^*\le R_p^*\le C_0R_U^*$. Neither comparison turns an individual zero-prior-mass collision into a lower bound of that pair's squared diameter for the given prior.

### 2b. What an initial fiber carries

Put $U=\psi(X)$. A regular conditional law $P_u(dx)=P(dx\mid U=u)$ exists because these spaces are standard Borel. Since $h_m(x)=H_m(\psi(x))$, the message is conditionally independent of $X$ given $U$. After fixing $U=u,M=m,Y_1=y$, the conditional branch distribution is proportional to
$$
             g_\sigma(y-\phi_{a_m}(x))P_u(dx).
$$
Let $\mu(U,M,Y_1)=\mathbb E[T\mid U,M,Y_1]$. For a fixed policy the exact split of (1) into uncertainty **within** and **between** initial fibers is
$$
 \mathcal F
 =\mathbb E\operatorname{Var}(T\mid U,M,Y_1)
  +\mathbb E\operatorname{Var}\bigl(\mu(U,M,Y_1)\mid M,Y_1\bigr).  \tag{3}
$$
This is conditional total variance. Thus the first term lower-bounds risk even with the exact initial quotient added to the transcript. If every allowed follow-up mean factors through $U$, it equals $\mathbb E\operatorname{Var}(T\mid U)$ for every policy. On a finite collection of strictly monotone regular branches the conditional weights at a regular value $u$ are proportional to $p(x_i)/|\psi'(x_i)|$ at its preimages, by change of variables, for almost every such $u$. A plateau contributing an atom has the prior restricted and normalized on its entire level set. Formula (3) also covers critical values for which the regular-branch density formula gives no information.

Two states have equal fixed-policy transcript laws **if and only if** their $h_m$'s agree and their $\phi_{a_m}$'s agree at each label of positive common probability. Integrate each likelihood over $y$ to obtain necessity for the message probabilities. At every positive label, two Gaussians of common variance are equal precisely when their means agree. Substitution gives sufficiency. For states on one initial fiber only the latter condition remains. Unequal laws allow statistical discrimination, with the following quantitative error in a single read.

### 2c. Two-point testing and the prior mass needed for a floor

For $x,x'$ let $\Delta=|T(x)-T(x')|$ and $P_x,P_{x'}$ denote their transcript laws with densities $l,l'$. The optimal **equal-prior two-point** risk is
$$
 R_2=\frac{\Delta^2}{2}\int\frac{ll'}{l+l'}
 \ \in\ \left[\frac{\Delta^2}{4}\int\min(l,l'),\
               \frac{\Delta^2}{2}\int\min(l,l')\right].       \tag{4}
$$
This is (1) for two atoms and follows also from
$\min(l,l')/2\le ll'/(l+l')\le\min(l,l')$. Every decoder has worst risk at least its equal-prior average, so $\max(r_x,r_{x'})\ge(r_x+r_{x'})/2\ge R_2$. When $\psi(x)=\psi(x')$, the message weights are common and the overlap in (4) is exactly
$$
 \sum_m h_m(x)\,2\Phi\!\left(-\frac{|\phi_{a_m}(x)-\phi_{a_m}(x')|}{2\sigma}\right).
$$
Here $\Phi$ is the standard normal CDF. Equal-variance Gaussian densities cross at their midpoint, which gives the formula by integrating their lesser density on either half-line. For a general pair the equal-prior posterior mean has maximum risk at most the sum of its two risks, namely $2R_2$. On one initial fiber the binary minimax risk equals $R_2$ exactly. At each message reflect $y$ about the midpoint of the two return means. This swaps the conditional laws and maps the equal-prior posterior mean $d$ to $T(x)+T(x')-d$. The two squared risks therefore agree, since the message weights agree as well. When the returns coincide this gives the midpoint estimator and risk $\Delta^2/4$. Finite separation of order $\sigma$ gives a strictly positive one-shot testing error. In a fixed-action binary problem it tends to zero exactly when the separation in noise standard deviations tends to infinity.

For a **fixed** return action $a$ and uncompressed $Y_0,Y_1$, the quantity $d_{\rm joint}$ in the question is Euclidean distance in whitened observation space (a pseudometric on states). The expectation of the log density ratio under the first state is $d_{\rm joint}^2/2$ by expanding the two independent Gaussian squares. Projecting the whitened observation onto the line of the means gives overlap $2\Phi(-d_{\rm joint}/2)$, and completing the square in the geometric mean of the densities gives affinity $A=\int\sqrt{ll'}=\exp(-d_{\rm joint}^2/8)$. Compression with the same fixed action cannot decrease affinity, by Cauchy–Schwarz on the encoder kernel. For any two densities, Cauchy–Schwarz on $|\sqrt l-\sqrt{l'}|(\sqrt l+\sqrt{l'})$ gives
$$
 \int\min(l,l')=1-\mathrm{TV}(P_x,P_{x'})
             \ge 1-\sqrt{1-A^2}\ge A^2/2.
$$
Hence the two-point risk in the compressed fixed-action experiment is at least $\Delta^2\exp(-d_{\rm joint}^2/4)/8$.

For shared **message-dependent** actions, direct integration gives instead
$$
 \begin{split}
 D_{\rm KL}(P_x\|P_{x'})
  &=D_{\rm KL}(h(x)\|h(x'))+
     \sum_m h_m(x)\frac{|\phi_{a_m}(x)-\phi_{a_m}(x')|^2}{2\sigma^2},\\
 A&=\sum_m\sqrt{h_m(x)h_m(x')}
     \exp\!\left[-\frac{|\phi_{a_m}(x)-\phi_{a_m}(x')|^2}{8\sigma^2}\right].
 \end{split}                                                   \tag{5}
$$
The first identity expands the log of the product likelihood, the second integrates its square root. Zero-probability labels may be dropped. The raw initial KL term bounds the discrete KL from above by the log-sum inequality. Using Cauchy–Schwarz for each message gives $\sum_m\sqrt{h_m(x)h_m(x')}\ge\exp(-|\psi(x)-\psi(x')|^2/(8\tau^2))$. Thus (4) gives a policy-valid lower bound $\Delta^2 A^2/8$, or the coarser $\Delta^2\exp(-\max_m d_{\rm joint}^2(x,x';a_m)/4)/8$. Choosing a different favorable action separately for every pair need not define any allowed policy.

A continuous-prior lower bound follows by **integrating** (4). If a nonnegative measure $\Gamma(dx,dx')$ has both marginals equal to the same subprobability dominated by $P$, then
$$
 R_P(d)\ \ge\ \frac14\iint |T(x)-T(x')|^2
                 [1-\mathrm{TV}(P_x,P_{x'})]\,d\Gamma(x,x').
                                                               \tag{6}
$$
Indeed integrate the bound on $(r_x+r_{x'})/2$ and use marginal domination. This supplies the mass factor missing when a single collision is asserted to lower-bound integrated risk.

### 2d. A constructive approximation with a two-sided bound

For a fixed known prior and finite action menu one can construct a code using only $Y_0$, with a uniform, certified additive error and arbitrarily good multiplicative agreement at positive optimal risk. The construction applies unchanged to injective, folded, wrapped and saturated initial channels. It requires model integrals and may be exponentially expensive.

Partition $[-B,B]$ into finitely many intervals of maximum length $h$ and add two tail cells. Enumerate every assignment of the cells to the $N$ labels and every allowed action tuple, and use the posterior-mean decoder from (1) for each candidate. Let $V_{B,h}$ be the smallest risk so obtained and let $R^*=\inf_{e,a}\mathcal F(P;e,a)$. With exact model integrals,
$$
 V_{B,h}-D^2\left[\frac{h}{\tau\sqrt{2\pi}}+
                         \mathbb P(|Y_0|>B)\right]
       \ \le R^*\le V_{B,h}.                                \tag{7}
$$
For an arbitrary action set the same brackets hold with an infimum over action tuples. Enumerating all actions is constructive for a supplied finite menu. With unspecified, potentially noncomputable channels and action sets the integral/optimization characterization is meaningful, while an effective search over that menu needs further input.

**Proof.** For any code replace $e_m(w)$ on each interior interval $I$ by its Lebesgue average there, retaining a default label on each tail. Fix $x$ and $f(w)=g_\tau(w-\psi(x))$. With $\bar f_I$ the cell mean, the contribution of the interior cells to the total variation change of the message distribution is at most
$$
 \tfrac12\sum_I\int_I |f-\bar f_I|
 \le \tfrac h2\int_{\mathbb R}|f'|
 =h/(\tau\sqrt{2\pi}).
$$
The first inequality for the change uses $\sum_m e_m(w)=1$ and $\int_I f\bar e_{m,I}=\int_I\bar f_I e_m$. The bound on oscillation follows by integrating $|f'|$ over each interval. The tails contribute at most their conditional probability. Composing with the common action and measurement kernel contracts total variation. For a fixed clipped decoder its loss lies in $[0,D^2]$, so the integrated change is at most $D^2$ times the displayed tolerance. The resulting randomized cell-label rule is a mixture of deterministic assignments (sample one label for each cell independently). For this known-prior objective there exists a deterministic assignment with at most its mean risk under the same actions and decoder. Reoptimizing the decoder and taking infima proves (7). For finitely many weighted queries the proof uses their shared assignment and the weighted squared target ranges.

The tolerance in (7) goes to zero by taking $B\to\infty$ and $h\to0$. If $|\psi|\le B_0<B$, a prior-independent tail bound is $2\Phi(-(B-B_0)/\tau)$. For a finite menu with finite means and positive noises, a genie supplying raw $Y_0$ and one independent noisy return from **every** action can simulate every protocol. Its posterior density relative to the nondegenerate prior is strictly positive at every state for every finite observation vector, so its expected target variance is positive for nonconstant $T$. This lower-bounds $R^*$. Refining (7) until its width is at most $V_{B,h}/2$ therefore terminates and certifies a factor-two code, assuming exact model integrals or certified numerical enclosures. The construction does not require access to the hidden branch. It asserts no geometry-free closed-form slope rate. The numerical checks include an exhaustive search on six initial symbols. The continuous bounds use the explicit tolerances in the proof.

**An explicit decoder on a thickened fiber.** Suppose the initial mean lies in a known interval and each selected return mean is bounded. Clip $Y_0$ to that interval, quantize it to one of $N$ centers $c_m$ with maximum rounding error $h/2$, and choose one action per center. Fix tolerances $u,v>0$. For each message form $S_m=\{x:|\psi(x)-c_m|\le h/2+u\}$. Partition the range of $\phi_{a_m}$ on $S_m$ into bins of width at most $\delta>0$ and retain one **possible state** per occupied bin. At the decoder choose the representative whose predicted return is nearest $Y_1$, with a fixed tie rule. If the set is empty, output any target in $[0,D]$. Define
$$
 \Omega_m(s)=\sup\{|T(x)-T(x')|: x,x'\in S_m,\
                      |\phi_{a_m}(x)-\phi_{a_m}(x')|\le s\},
$$
with zero supremum for an empty set. On $|\tau Z_0|\le u$, projection and rounding put the actual state in $S_M$. On $|\sigma Z_1|\le v$ as well, a representative in that state's return bin lies within $v+\delta$ of the readout in return-mean units. The selected representative is at least as close, so its return mean differs from the true state's by at most $2v+\delta$. Hence the risk at **every state** is at most
$$
 \max_m\Omega_m(2v+\delta)^2+D^2[2\Phi(-u/\tau)+2\Phi(-v/\sigma)].
$$
This decoder uses a branch at the receiver only when the follow-up observation identifies it to the required target accuracy. The modulus includes different branches of the same quotient and nearby quotient values rendered confusable by the initial noise. Optimizing a general experiment is handled by (7) and (8).

**A finite certificate for worst-state risk.** Here the objective is (2) with an outer infimum over all measurable encoders (private randomization allowed) and deterministic action tuples for a fixed query. Suppose the supplied menu is finite, $|\psi|\le b_0$, and $|\phi_a|\le b_1$ for every allowed action. The four named channels with the follow-ups used in the experiments satisfy these bounds. The following construction gives actual upper and lower bounds on the continuous worst-state experiment, including at isolated boundary states.

Choose $B_i>b_i$, interior bin lengths at most $h_i>0$, and two tail bins at each stage $i=0,1$. Split each interior initial bin further into $J$ equal slots. A finite code assigns a message to each initial slot or tail and selects $a_m$ for each message. Use one estimate $d_{mj}\in[0,D]$ per message and follow-up bin. Partition the bounded set of attainable vectors $(T(x),\psi(x),(\phi_a(x))_a)$ into boxes of coordinate widths at most $\delta_T,\delta_0,\delta_1$ respectively. Choose one actual state per occupied box. Construction of the certificate requires these representatives or a certified cover supplied by the channel model. With piecewise explicit channels they can also be replaced by any finite set certified to cover in these coordinate distances.

Let $V$ be the least maximum risk **on the representative states** of a finite code. For each assignment and action tuple the state risks are convex quadratics in the finitely many $d_{mj}$, with Gaussian bin probabilities as coefficients, so a minimum exists on the compact cube. Alternatively, enumerating a decoder grid of mesh $l$ gives an explicit feasible value within $2Dl$ of that minimum by rounding. Put $s_0=\tau,\ s_1=\sigma,\ t_i=2\Phi(-(B_i-b_i)/s_i)$ and
$$
 \epsilon=D^2\left(\frac{2h_0}{\tau\sqrt{2\pi}}+\frac{N}{2J}+t_0
                  +\frac{h_1}{\sigma\sqrt{2\pi}}+t_1\right),\qquad
 \zeta=2D\delta_T+D^2\left(\frac{\delta_0}{\tau\sqrt{2\pi}}
                               +\frac{\delta_1}{\sigma\sqrt{2\pi}}\right).
$$
For the true optimal worst-state risk $R_\infty^*$,
$$
                         V-\epsilon\ \le R_\infty^*\ \le V+\zeta.       \tag{8}
$$
The finite code attaining $V$ has worst-state risk at most $V+\zeta$.

*Proof of the lower side.* Start from any policy and clip its decoder. For each initial cell $I$, average its label probabilities uniformly in the cell and approximate them by slot fractions $k_m/J$ with $\sum k_m=J$ and each coordinate error at most $1/J$. To do this round each $J\bar e_m$ down and distribute the remaining slots to the largest fractional parts. Assign those numbers of slots to labels in any order. Write $e'$ for this deterministic encoder and $f(w)=g_\tau(w-\psi(x))$. Splitting $f=(f-\bar f_I)+\bar f_I$ shows the interior contribution to the TV difference of the message laws is at most
$$
 \sum_I\int_I |f-\bar f_I|+\frac{N}{2J}\sum_I\int_I f
          \ \le\ h_0\int|f'|+\frac{N}{2J}.
$$
Here $\sum_m|e_m-e'_m|\le2$. The term with the cell mean uses the slot fractions. A fixed label on each tail costs at most $t_0$. For the return, reconstruct a uniform real observation within each interior return bin and a fixed value on each tail. The TV distance from its original Gaussian law is bounded by $\frac12 h_1\int |g'_\sigma|+t_1$, uniformly in $x,m$. Apply the original decoder to this reconstructed observation, then average its estimate over the reconstruction given $m,j$. Jensen's inequality can only reduce squared error at every state. TV contracts under the common return and reconstruction kernels and bounded loss costs at most $D^2$ times TV. These two replacements increase the risk by at most $\epsilon$ at every state. Restricting to representatives and infimizing gives $V\le R_\infty^*+\epsilon$.

*Proof of the upper side.* Two scalar Gaussians with equal variance $s^2$ and mean gap $u$ have TV $2\Phi(|u|/(2s))-1\le |u|/(s\sqrt{2\pi})$. Couple the initial observations of a state and its representative, share the encoding randomness, and, for matching messages, couple their returns for that shared action. By a union bound the transcript TV is at most the two mean-gap bounds in $\zeta/D^2$ (the terms involving $\delta_0,\delta_1$). Changing the target contributes at most $2D\delta_T$ to clipped squared loss. Thus each risk at a state is within $\zeta$ of its representative's risk, giving the advertised feasible upper bound. All error terms can be made arbitrarily small. With distinct target values and positive Gaussian noises the finite-menu genie from (7) has positive two-point risk by (4), so successive refinement eventually gives a factor-two bracket. No smooth inverse, uniform slope lower bound, or finite bound on fiber cardinality enters (7) or (8).

**Action families supplied by approximation.** If a finite action list covers a larger menu in $\sup_x|\phi_a(x)-\phi_{\tilde a}(x)|$ to tolerance $v$, restricting to that list increases either optimal risk by at most $D^2v/(\sigma\sqrt{2\pi})$. Replace each selected action by its covering element, keep the decoder fixed, and apply the equal-variance TV bound conditionally on each message. Thus (7) and (8) also yield certificates for a menu supplied with such covers, including a compact continuous parameterization with a known uniform modulus. Without any description of an action menu, finite searches cannot generally certify an optimum over the menu. For example, on an infinite list of individually queryable actions take $N=1$, uniform $X$, $T(x)=x$, and all return means zero. Changing a single unexamined action to $\phi_a(x)=Cx$ leaves every examined answer unchanged, while lowering attainable risk from $1/12$ to at most $\sigma^2/C^2$. Formulae (1) and (2) apply to either list.

### 2e. Counterexamples to a universal slope rate and branch-index rule

All examples have uniform $X$, $T(x)=x$, and satisfy the density and target derivative assumptions.

1. **Initial slope and bit count do not set the quantization rate.** Take $\psi(x)=x,\ \phi_a=0,\ N=1$. The only transcript information is independent noise, so $R^*=1/12$ for every $\tau$, while the proposed $N^{-2}\min\{1,(1+\ln N)\tau^2/|\psi'|^2\}$ tends to zero as $\tau\downarrow0$. With the same $N,\tau,\psi$ and $\phi_a(x)=x$, the decoder $\operatorname{clip}_{[0,1]}Y_1$ has risk at most $\sigma^2$, tending to zero even when the proposed term stays positive. In the repository's M5.2 Class I result the argument of $F_N$ is a **follow-up** inverse-slope noise scale $\sigma/L_1$. Initial noise also enters a separate precision term. Its Class II folded sensor is the follow-up of a protocol whose initial sensor is invertible.

2. **Arbitrarily many bits cannot send an unobserved branch.** For $\psi(x)=\cos(2\pi x)$, $x$ and $1-x$ induce the same message law for every encoder. With constant follow-up the symmetry gives $\mathbb E[X\mid M,Y_1]=1/2$, so the risk is exactly $1/12$ for every $N,\tau,\sigma$. In the opposite direction, for $\psi(x)=\cos(\pi K_0 x)$ with integer $K_0>1$, one message and $\phi_a(x)=x$ already give risk at most $\sigma^2$. Thus the number of initial branches is neither a necessary bit threshold for accurate estimation nor a sufficient one. More generally $I(X;M\mid U)=0$ because the encoder observes a noisy function of $U$ alone.

3. **Plateau mass and modulo preimages.** If $\psi,\phi_a$ are constant on an interval of length $\ell$ for all actions (constants may depend on $a$), all states there have the same transcript law. The contribution of that interval to squared risk is at least $\ell^3/12$, by minimizing $\int_I(x-c)^2dx$ over $c$ separately for each possible transcript. For $\psi(x)=\{Kx\}$ with integer $K\ge2$, the quotient $U$ is uniform and the true branch $J=\lfloor KX\rfloor$ is independent and uniform on $\{0,\ldots,K-1\}$ up to a null endpoint. Since $X=(J+U)/K$, a constant follow-up leaves a floor $(K^2-1)/(12K^2)$, even if $U$ is given exactly. A follow-up reading $x$ instead has risk at most $\sigma^2$ in both examples.

4. **One exact collision need not produce continuous-prior risk of its squared diameter.** With $\psi(x)=\cos(2\pi x)$, $\phi_a(x)=\sin(2\pi x)$, the states 0 and 1 have identical laws and $\Delta=1$, at every noise level. On the uniform prior the risk tends to zero as $\tau,\sigma\downarrow0,\ N\to\infty$. Quantize the clipped $Y_0$ on $[-2,2]$ at mesh tending to zero. Couple all noise levels with fixed standard normals and decode the argument of the reconstructed complex pair in $[0,2\pi)$, divided by $2\pi$, with arbitrary value at zero. For every $0<x<1$ the argument is continuous at the true point, so the bounded loss tends to zero almost surely and in expectation. Worst-state risk remains at least $1/4$ by (4) for the identical endpoint laws.

5. **Identical raw joint distances, unbounded ratio of optimal risks.** Write $r_c(x)=\{x+c\}$, choose $\tau=\sigma=s\in(0,1/8]$, $c=s^3$, $N=1$, and use a single follow-up action. Compare $(\psi,\phi)=(r_c,r_{1/2})$ with $(r_{1/2},r_c)$. Swapping the two coordinates preserves the entire $d_{\rm joint}$ matrix. Each channel has unit absolute slope off its one interior jump. Each has one double fiber consisting of the endpoints and singleton fibers elsewhere on its image. In the second experiment, clipping $Y_1-c$ to $[0,1]$ gives MSE at most $s^2+c\le2s^2$, because the wrapped part has mass $c$. In the first, pair $x\in(0,s)$ with $1-x$. The message is constant, target separation is at least $3/4$, and return means differ by $2x\le2s$. By (4), $r_x+r_{1-x}\ge(3/4)^2\Phi(-1)$ for every decoder. Integrating over these disjoint neighborhoods gives $R^*\ge (9/16)\Phi(-1)s$. The ratio diverges as $s\downarrow0$. The raw pair-distance matrix loses the order in which the compression bottleneck acts.

### 2f. Continuous benchmarks for the four numerical channels

For uniform $X$, $T(x)=x$, suppose all returns used by a policy are functions of $U=\psi(X)$ plus independent noise. Then $\mathbb E\operatorname{Var}(X\mid U)$ is the risk of a receiver told the exact quotient and is a lower bound for every message budget by (3).

| Initial mean | Risk given the exact quotient | What the quotient omits |
|---|---:|---|
| $x$ | $0$ | The inverse gives the state. |
| $\cos(\pi K x)$, even integer $K\ge2$ | $1/12$ | Reflection $x\mapsto 1-x$ preserves the quotient, forcing conditional mean $1/2$. |
| $\operatorname{clip}(x,l,1-r)$, $l,r>0,\ l+r<1$ | $(l^3+r^3)/12$ | Both plateau interiors survive as uniform intervals conditional on their respective endpoint values. |
| $\{Kx\}$, integer $K\ge2$ | $(K^2-1)/(12K^2)$ | The branch $J$ is uniform and independent of the quotient. |

For the clipping row the interior inverts exactly, and a plateau of length $l$ has probability $l$ and conditional variance $l^2/12$. For the modulo row use $\operatorname{Var}(J)=(K^2-1)/12$ in $X=(J+U)/K$. In the cosine row the constant decoder attains $1/12$ at any noise level and bit count. With the identity initial channel, constant follow-up and any noisy $N$-label encoder, the risk is at least $1/(12N^2)$. Indeed independent return noise can be averaged out. For any $N$ reconstruction points, assigning each $x$ to its nearest point lower-bounds the distortion of even a stochastic encoder. The nearest-point intervals have lengths $l_j$ summing to 1, and each contributes at least $l_j^3/12$. Convexity finishes the proof. Equal bins centered at their midpoints attain this value at $\tau=0$, and dominated convergence gives the same limit as $\tau\downarrow0$. For **all four** initial channels, a permitted return $Y_1=X+\sigma Z_1$ gives the common feasible upper bound $\sigma^2$ by projection onto $[0,1]$, already at $N=1$.

Thus (1) and (2) characterize the general experiment, (4)–(6) quantify local collisions, and (7) and (8) give constructive matching accuracy bounds under their explicit menu and representation assumptions. The bounds depend on the observable experiment. The counterexamples rule out the requested reduction to local slopes, a branch-count threshold and raw joint distances.
