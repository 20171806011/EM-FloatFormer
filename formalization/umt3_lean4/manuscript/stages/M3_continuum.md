### I8. Exact identifiability for continuous cyclostationary spectra

The graph test in I2 uses finite arrays. A priori, an alternative tensor factorization might not correspond to *any physical process* with the given cyclic spectra. We now remove that concern for an unrestricted two-view filter experiment. This argument is not the replacement of an infinite waveform by a finite periodic DFT.

**Experiment.** Use either continuous time with period $T>0$ or integer time with integer period $T\ge1$. At a finite set of distinct frequencies (modulo $2\pi$ for integer time) measure noise-clean spectra of H1: a list of off-diagonal CAF blocks and full balanced fourth blocks including permutations and adjoints. The signed cycle of every selected tuple belongs to $(2\pi/T)\mathbb Z$, modulo $2\pi$ where appropriate. Others have zero time mean by summing over successive periods. Zero cycles require the corresponding noise assumptions or subtraction. As a second version, include all positive definite zero-cycle signal powers at the vertices. No arbitrary partial diagonal constraints are added.

Let $Y^0=A*S$ be a pair of complex outputs from two independent centered scalar sources, with a linear time-invariant two-by-two matrix of finite-measure filters (absolutely summable in discrete time), $A_f$ invertible at each measured node. Use jointly measurable sources with uniformly bounded fourth moments, $T$-periodic joint moments through order four and absolutely integrable or summable cyclic cumulant lags at the needed cycles. In the version with powers require these lag conditions at all second-order cycles connecting measured frequencies. Independence here is of the two processes, not of their frequency increments. Only this finite list is supplied; an unknown but fixed nonsingular filter is allowed. This is not the narrower two-real-source steering model, nor a claim that an arbitrary complex scalar mixture supplies a second view.

**Theorem I8.** For compatible data, the measured-node contribution projectors $A_f E_{jj}A_f^{-1}$ are identifiable up to one global exchange **if and only if** the graph and component tests of I2 pass, equivalently the connectivity and nullity test (36). This includes the all-powers version. With powers unobserved, even the countermodels can have smooth compactly supported source pulses driven by independent innovations at period multiples, finite dependence range, and causal steering with a finite-delay causal inverse. In continuous time, in this last statement it is the pulse shapes that are smooth functions of time; steering may use point delays. In either time convention its frequency response can be smooth and everywhere invertible.

**Forward algebra.** Applying the delay calculation of H1 componentwise gives (28) and (27), with the diagonal entries the respective scalar cyclic spectra. Independence kills the mixed cumulants. The swap and adjoint symmetries used in I1 hold as well: take the limit of the phase-averaged window cumulants in (41), with sums replaced by integrals in continuous time as justified below. For each finite window they follow by permuting factors and conjugating. Thus sufficiency, the constructive test and the local conditioning proofs apply directly. The linear criterion uses the same algebra, including the extra positive definite self blocks when supplied. The issue for necessity is realizability, treated next.

#### Interpolating a physically admissible countermodel

For each measured frequency $f$ let $z_f=e^{-ifh}$, with $h=1$ in discrete time or a small positive delay in continuous time such that all $z_f$ are distinct. Taking $h$ times the maximum absolute frequency difference less than $2\pi$ suffices in continuous time. Define the polynomials
$$
b_f(z)=\prod_{g\ne f}\frac{z-z_g}{z_f-z_g}.
$$
Then $b_f(z_g)$ is one for $g=f$ and zero otherwise. A polynomial in $z$ represents a sum of delays by nonnegative integer multiples of $h$ with complex tap weights. These are exact interpolation statements with no claim of good coefficient conditioning.

Any desired invertible steering matrices at these nodes can first be made determinant one by scaling their first columns by the reciprocal determinant and undoing that scaling in the first source's node coefficients. This means multiplication by the compensating scalar in each positive slot and its conjugate in each negative slot; projectors do not change. Every determinant-one two-by-two matrix is a product of shears $I+cE_{12}$ and $I+cE_{21}$. Indeed if the first pivot is zero, add the second row to the first. Clear the lower left by a row addition, then clear the upper right. For $a\ne0$ the product
$$
J(a)=(I+aE_{12})(I-a^{-1}E_{21})(I+aE_{12})
=\begin{pmatrix}0&a\\-a^{-1}&0\end{pmatrix}
$$
gives $\operatorname{diag}(a,1/a)=J(a)J(-1)$. Inverses of shears negate their coefficients. For each node replace $c$ in its factors by $c\,b_f(z)$ and multiply all nodes' factors in a fixed order. At any node only that node's product remains. Everywhere the determinant is one, with polynomial inverse by reversing and inverting the shears. Thus the constructed filter and its inverse are causal finite-delay filters. Both are smooth and bounded in frequency, with a positive uniform least singular bound by the bounded inverse.

Next, for each scalar source independently take iid vectors $V_k$ indexed by the periods $k\in\mathbb Z$, with one coordinate per measured frequency. Introduce causal pulses $p_f$ of finite duration and transforms satisfying $P_f(g)=1_{\{f=g\}}$. In discrete time use the taps of $b_f$. In continuous time take a smooth nonnegative bump of integral one supported inside a sufficiently short interval $(0,\epsilon)$; for example normalize the bump in I7. Its transform $B(g)$ is nonzero at every measured node since $|B(g)-1|\le |g|\epsilon$. Filter it with $b_f$ and divide by $B(f)$. Form
$$
S(t)=\sum_{k\in\mathbb Z}\sum_f p_f(t-kT)V_{k,f}.
$$
For centered vectors of finite fourth moments these processes are well defined (uniformly finitely many terms at a time), measurable, have the required periodic moments and have finite dependence range. Their cyclic cumulants have bounded lag support. At each selected tuple their scalar cyclic spectrum is **exactly**
$$
S_p(f_1,\ldots,f_p)=\frac1T
\,{\mathrm{cum}}(V_{0,f_1},\ldots,V_{0,f_{p/2}},
\overline{V_{0,f_{p/2+1}}},\ldots,\overline{V_{0,f_p}}).
\tag{44}
$$
In fact only a single common period index survives in a cumulant by independence. Integrate or sum $t$ over one period. For each common $k$ substitute $u=t-kT$; $e^{-i\xi kT}=1$ and the intervals partition the line. The $p-1$ lag transforms then separate by the substitutions $u_j=u+\ell_j$, with $u_p=u$. The remaining phase on $u$ is $e^{-i\epsilon_p f_p u}$, so the $p$ pulse transforms isolate exactly the specified indices, conjugating the negative slots. The factor $1/T$ is the period average, not a variance power. This proves (44).

With unobserved powers take any alternative lines and recovered diagonal scalar coefficients from the necessity proof of I2, including disconnected exchanges. Handle the column normalization just described and multiply **both** the requested second and fourth arrays by $T$ before using the realizability lemma of I1 to choose the $V_k$ laws. Equation (44) now realizes all selected spectral entries. No contradictory request at an unlisted cycle is imposed. This proves necessity in that case with the promised regularity.

#### Why the power-constrained version also works

For a scalar source, complete the measured-node second-order array by its **actual** spectral entries within the same residue class modulo $2\pi/T$, and zeros between classes. This is a positive semidefinite matrix. Here is a proof avoiding any need for absolute summability of the covariance itself at *every phase*. In a window of length $b$ take the Fourier integrals normalized by $b^{-1/2}$ (sums for discrete time). Multiply the component at $f$ by $e^{-ifa}$ for a start $a$ uniform over one period. Average the uncentered outer products of these centered random integrals over this start. This is positive semidefinite, as is its restriction to each residue class. For a pair in one class the entry is precisely the first formula of (41), with an integral in continuous time: at fixed lag the allowed last-time interval has length $(b-|\ell|)_+$ and phase averaging gives $c^{f-g}(\ell)$. The interchange on finite windows follows from bounded second moments. Dominated convergence using the assumed cyclic lag integrability gives the desired entries as $b\to\infty$. Positive semidefiniteness passes to the limit by testing any vector. Take the direct sum of the resulting class blocks.

In the **connected failing** case the all-powers proof of I6 shows that every selected fourth array vanishes and a nontrivial rotation in true normalized coordinates preserves the required second-order diagonalizations. Form the full two-view positive semidefinite matrix from the actual completed source matrices and steering by blockwise congruence. Apply the alternative inverse steering at the vertices, including the determinant normalization, and retain the two principal submatrices for the two source labels. Their required entries are exactly the desired diagonal coefficients, as in I6. Use proper Gaussian $V_k$ with these matrices multiplied by $T$ as covariances; the fourth cumulants remain zero. The pulse construction proves necessity here too.

In the **disconnected** case take independent copies of the original pair of processes for distinct connected parts. For each new source label add the chosen scalar process from each part after filtering it by $\sum_{f\ \mathrm{in\ part}} b_f$; exchange the choices in just one part. The two new scalar processes are independent because all copies and the two original sources are independent. The filters isolate the correct spectra at measured nodes and preserve the stated lag assumptions by finite translation. Mixed-part entries stay zero: no nonzero selected block crosses parts, by the all-pair rule. At each node choose the original steering with the same exchange. Realize it by the determinant-one construction, multiplying the corresponding source interpolation values by the required compensating factors if necessary. This preserves the powers as well as the higher moments and completes both directions. $\square$

The necessity construction requires neither moment interpolation on a continuum of observed nodes nor a bound on the duration, norm or speed of the unknown filters. Imposing such a bound can remove alternatives, as I7 illustrates. It is not a classification of the laws of the entire processes.

#### Using measured projectors on an actual cropped stream

There is a second boundary to respect: a noncircular FIR or long-tail response does not exactly multiply the DFT of a cropped block. Here is a deterministic error bound for a discrete-time record and all its DFT bins. Assume $Y_t=Y^0_t+W_t$, $Y^0_t=\sum_l A_l S_{t-l}$ on the line and $Y^{(j)}_t=\sum_l A_l E_{jj}S_{t-l}$. Use a summable matrix filter and a bounded source trajectory, or assume convergence of the bounds below. On a length-$N$ crop put $\|x\|_N^2=N^{-1}\sum_{t=0}^{N-1}\|x_t\|^2$ and
$$
R_N=\sum_l\|A_l\|
\left(\frac1N\sum_{t=0}^{N-1}\|S_{t-l}-S_{(t-l)\bmod N}\|^2\right)^{1/2}.
$$
Suppose the true projectors $P_j(f)$ on this grid have norms at most $K$ and the estimates have uniform error $\le e$ in a common order. This premise can come from estimates at fewer frequencies and (39), not from applying the finite-window diagonal model without correction. Apply the estimated projectors binwise to the unitary DFT of $Y$, then invert. The resulting contribution estimate satisfies
$$
\|\widehat Y^{(j)}-Y^{(j)}\|_N
\le e\|Y^0\|_N+(K+e)\|W\|_N+(K+1)R_N.
\tag{45}
$$
Indeed the circular responses to the same crop differ from their actual counterparts by at most $R_N$ in both the sum and the separated term, by the triangle inequality. The exact projector on the circular total gives exactly that circular contribution. Insert and subtract these terms, use the DFT norm identity from I3, and bound the estimated-minus-true action on the **actual** total directly.

For $\sup_t\|S_t\|\le U$, $R_N\le 2U\sum_l\|A_l\|\sqrt{\min(1,|l|/N)}$, since at most $\min(N,|l|)$ indices differ for each tap. This bound holds also for $\|R_N\|_{L^2}$ with $U=\sup_t(E\|S_t\|^2)^{1/2}$ by the $L^2$ triangle inequality. It vanishes by summability and is $O(N^{-1/2})$ for fixed FIR. No independence between estimated projectors and the record is required for (45). With a given order and fixed successful charts, bounded-degree local interpolation and two FFTs preserve the near-linear arithmetic count. The last term is essential even with exact projectors: take $A_0=I,A_1=E_{12}$ with all other taps zero. Use a source that vanishes on the crop, with just the second component equal to one one tick before the crop. Its first observed tick is the first basis vector, entirely due to source two; the bin projectors for this triangular steering assign it entirely to source one. Both contribution errors and $R_N$ equal $N^{-1/2}$. A failure to establish the needed error, frequency coverage or ordering is grounds to abstain, not a license to treat the crop as periodic.
