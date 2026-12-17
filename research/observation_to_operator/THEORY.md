# From one observed waveform to a reusable operator

## Experiment and units

Let a length-$N$ circular, time-invariant channel have impulse response $h\in\mathbb C^N$. Write $F$ for the ordinary forward DFT, with the inverse carrying the factor $1/N$ (as in NumPy). Then $H=Fh$ and the time-domain operator is $F^{-1}\operatorname{diag}(H)F$. With a known transmitted pilot $p_j$ and received waveform $y_j$, define $P_j=Fp_j$ and $Y_j=Fy_j$. The model for $m\ge1$ pilots observing the same channel is

$$
 Y_{jk}=P_{jk}H_k+E_{jk}.
$$

After this write phase, a new query is a probe waveform $q$, with spectrum $Q=Fq$. The required answer is the clean spectral response $T_Q(H)=Q\odot H$, or its inverse DFT. The query menu $\mathcal Q$ below consists of spectra. It is public at design time. The individual query is revealed after writing. The host readout may use the query and the stored state. The pilots and coordinate convention are public. Any sample-dependent metadata would also have to be stored. These theorems assume one channel throughout the write and read phases. Each unrestricted frequency coefficient may vary independently.

All error bounds below use Euclidean norm in the stated **spectral** coordinates. Divide the norm of a response by $\sqrt N$ to obtain its ordinary time-domain Euclidean norm. The deterministic noise budget is $\sum_{j,k}|E_{jk}|^2\le\eta^2$. Statistical noise models have different risk criteria.

## 1. A gradient writes the operator

For $L(w)=\tfrac12\sum_{j,k}|P_{jk}w_k-Y_{jk}|^2$, define

$$
 b_k=\sum_j\overline{P_{jk}}Y_{jk},\qquad
 d_k=\sum_j|P_{jk}|^2.
$$

Interpreting the gradient as the ordinary gradient of the real and imaginary parts, packaged into one complex number, gives $\nabla L(w)_k=d_kw_k-b_k$. This follows by differentiating a real perturbation in each of the two coordinate directions. For a single pilot with unit magnitude on every frequency, a step of size one from zero gives $w=b$. With zero noise, $w=H$ exactly. Weight $w_k$ multiplies the corresponding frequency of every new probe. Thus the physical loss and the write rule determine a temporary linear layer that an instrumented host can call. The theorem supplies the physical layer. The host still needs a route from a later query to its input and output.

For general pilots, one diagonally preconditioned step writes $\widehat H_k=b_k/d_k$ on each excited bin. New pilots add their separate contributions to $(b,d)$. The pair preserves the entire quadratic loss up to an additive constant independent of $w$. This includes its gradient at any future $w$. A write that saves only $b$ may lose the scale needed for a future read if the pilot energies change and are unavailable to the reader. For example, $(P,Y)=(1,1)$ and $(2,1/2)$ have identical $b=1$ and different noiseless gains $1$ and $1/4$. Fixed, public pilot energies can instead be built into the readout.

## 2. Exact identification and the price of noise

For a bounded query menu let $s_k=\sup_{Q\in\mathcal Q}|Q_k|$. Define $R^*$ as the infimum over all deterministic writers and readers with unrestricted storage of the supremum of $\|\widehat T_Q-T_Q(H)\|_2$ over the channel, the admissible noise, and the query. Independent queries are answered using the same written state. Allowing randomized rules and scoring the expected norm leads to the same lower bounds by the triangle inequality.

**Theorem.** If some $s_k>0$ and $d_k=0$, then $R^*=\infty$ for unrestricted $H$, even with noiseless measurements. Otherwise

$$
 R^*=\eta\max_{k:s_k>0}\frac{s_k}{\sqrt{d_k}}.
$$

The right side is zero when all queried coordinates vanish. In particular, the necessary and sufficient condition for exact noiseless responses is that the union of the query supports lies within the union of the pilot supports.

**Upper bound.** Store $b/d$ on excited frequencies and apply the diagonal layer. Cauchy–Schwarz gives $|\widehat H_k-H_k|\le\|E_{:k}\|_2/\sqrt{d_k}$. Multiplying by $|Q_k|$, squaring and summing gives the claimed uniform guarantee.

**Converse.** On an excited coordinate $k$ use the two channels $H^\pm=\pm(\eta/\sqrt{d_k})e_k$. For each, use $E^\pm_{jk}=-P_{jk}H^\pm_k$ on that coordinate and zero elsewhere. Each noise array has norm $\eta$ and both produce the identical received array $Y=0$. Their required responses to query $Q$ are $2\eta|Q_k|/\sqrt{d_k}$ apart. A common answer incurs at least half this separation on one instance. Take the supremum over $Q$ and the maximum over $k$. A blind coordinate permits arbitrary amplitudes in the same construction using zero noise. If an external prior bounds its magnitude by $B$, the two choices $\pm B$ instead give an error floor $B|Q_k|$ for that query. This floor is exact when only one missing coordinate is in question and the remaining coordinates are known.

This converse concerns all writers, including nonlinear networks, and uses no restriction on the number of parameters. If one assumes a known short impulse response or another coupling between bins, a missing frequency can sometimes be inferred. Such structured channel classes need their own identifiability analysis.

**Corollary on pilot design.** Suppose the experimenter can assign nonnegative energies $d_k$ freely, subject only to $\sum_k d_k\le D$ with $D>0$. For a nonzero menu the optimal minimax spectral response error is

$$
 \frac{\eta\|s\|_2}{\sqrt D},\qquad
 d_k=D\frac{s_k^2}{\|s\|_2^2}.
$$

Indeed, $c=\max_k s_k/\sqrt{d_k}$ implies $\sum_k s_k^2\le c^2D$, and this allocation attains equality. A single pilot with prescribed spectral magnitudes implements it in this model. Peak power and time-domain envelope constraints would change the design problem. The result says which frequencies to excite **before** the individual question is known.

## 3. Persistent bits and executable rank

Consider the noiseless, fully excited case and require all probes with $\|Q\|_2\le1$. Relative to a fixed identity layer, the required additive change is $A=\operatorname{diag}(H-\mathbf1)$ in the spectral basis. Let $a_{(1)}\ge\cdots\ge a_{(N)}$ be the sorted magnitudes of the entries of $H-\mathbf1$ and put $a_{(N+1)}=0$. A single unrestricted additive matrix patch $B$ with rank at most $k$ has optimal worst-probe error

$$
 \inf_{\operatorname{rank}B\le k}\sup_{\|Q\|_2\le1}\|(A-B)Q\|_2=a_{(k+1)}.
$$

**Proof.** Keeping the largest $k$ diagonal entries achieves the bound. For $k<N$, restrict $B$ to the span of the $k+1$ corresponding coordinate vectors with largest magnitudes. There is a unit vector there in the kernel of $B$ by rank–nullity, and $A$ sends it to a vector of norm at least $a_{(k+1)}$. For $k=N$ take $B=A$. Unitary change of basis preserves the result in time coordinates.

In particular $H_k=c$ for all $k$, with $2\le c\le3$, describes a single real physical degree of freedom. A shared scalar gate implements the channel exactly using the real parameter $c$. On a fixed finite-precision grid it implements it to error $r$ on all unit probes using $\log_2(1/r)+O(1)$ bits. A grid of spacing $2r$ gives the upper bound. Gains more than $2r$ apart give a packing lower bound from any one unit probe. Nevertheless, every rank-deficient additive patch of the identity has worst-probe error at least $|c-1|$. The claim is for one specified linear layer and a worst case over the full unit ball. A gate, several layers, a restricted query subspace, or an average-case probe distribution changes the representation problem.

The finite-bit analysis for sparse spectral operators is developed separately. [Finite-bit bounds](BIT_BUDGET.md)

## Scope and antecedents

Fourier diagonalization of a circular channel, the least-squares normal equations and spectral low-rank approximation are established linear algebra. The contribution here is an explicit write/read experiment with a sharp, common information model for the bounds, an optimal allocation for its query menu, and a falsifiable distinction between memory bits and the structure of the callable patch. The proofs describe an idealized channel. Synthetic and host experiments test particular implementations of the write and read rules. [Gray, *Toeplitz and Circulant Matrices: A Review*](https://ee.stanford.edu/~gray/CIT006-journal.pdf) · [Schlag, Irie and Schmidhuber, *Linear Transformers Are Secretly Fast Weight Programmers*](https://proceedings.mlr.press/v139/schlag21a.html)
