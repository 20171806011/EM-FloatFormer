### H6. The actual one-port, two-real-source IQ manifold

The augmented image pair can sometimes supply **two views from one physical port**. Treating its steering as an arbitrary invertible matrix throws away constraints tying different frequencies to the same front end. We now determine those constraints and solve the resulting smaller model. This is not a method for separating two arbitrary complex streams from one mixture.

**Physical model.** At the input to H1 take
$$
x(t)=c_1 S_1(t)+c_2 S_2(t)
$$
with independent centered **real** processes, unknown complex constants linearly independent over the reals, and constant imbalance $|\alpha|>|\beta|$ **before** the same unknown complex scalar filter on the superposition. The filter response is nonzero at the measured nodes and their mirrors. Noise and selected moments are as in unpowered I1 or I8. Use one representative from each of finitely many distinct non-self-mirror pairs, retaining the two sensor slots $(Y_f,\overline{Y_{-f}})$ there, never adding the conjugate copy as independent data. In discrete time these exclusions are modulo $2\pi$. In the finite-frame version use real periodic source words and circular filtering. In the infinite-process version use the periodicity, lag and allowed-cycle conditions of I8. No other frequency values, powers, equalizer, prescribed phase dictionary, or speed limit on $H$ are supplied.

Write $d_j=\alpha c_j+\beta\bar c_j$. The steering columns at $f$ are exactly
$$
\binom{H(f)d_j}{\overline{H(-f)}\,\bar d_j},\qquad j=1,2.
$$
This follows by taking the positive and conjugated negative frequency slots of the real processes. For continuous spectra it is the same time-domain mixing followed by H1's lag calculation. The map $c\mapsto d$ is invertible real-linear with inverse $(\bar\alpha d-\beta\bar d)/(|\alpha|^2-|\beta|^2)$. Thus $d_1,d_2$ remain independent over the reals. In particular this argument covers any **fixed nonzero** admissible image coefficient and does not turn off imbalance to construct an alternative.

**Theorem H6.** In this model an unpowered symmetry-consistent list is attainable with a proposed ordered pair of complementary contribution projectors if and only if $T_f=P_f^+-P_f^-$ obeys (35) with zero right-hand side, $q(T_f)=1$ and
$$
(T_f)_{11}=i t\quad \text{for one common real } t \text{ at all vertices}.
\tag{50}
$$
Equivalently the entire additional restriction on trace-free involutions is a set of **real linear equations**. The exchange sends $t$ to $-t$.

**Proof.** Every physical column has a finite nonzero slope $z_{fj}$, the second entry divided by the first. The ordered ratio $z_{f1}/z_{f2}$ is independent of $f$, has unit modulus and is not one by real independence. Conversely these conditions are sufficient for the lines. Choose nonzero $d_j$ with phases giving
$(\bar d_1/d_1)/(\bar d_2/d_2)=z_{f1}/z_{f2}$;
this is possible by halving an angle on the circle and the two directions are not collinear. Set $H(f)=1$ and $\overline{H(-f)}=z_{f1}d_1/\bar d_1$. The required amplitudes and phases at the finitely many distinct signed nodes can be assigned by the interpolation polynomials of I8 (or by the finite inverse DFT). A finite sum of delays suffices, with smooth frequency response. We require nonvanishing here only at the specified nodes.

In a basis of the two lines the involution has eigenvalues $+1,-1$ in order. In sensor coordinates write it as
$$
T_f=\begin{pmatrix}p_f&b_f\\c_f'&-p_f\end{pmatrix},
\qquad q(T_f)=p_f^2+b_f c_f'=1 .
$$
The first rows of the two eigenvector relations give $p_f=(z_{f2}+z_{f1})/(z_{f2}-z_{f1})$. This is purely imaginary and common exactly under the stated ratio condition. In the converse direction $p_f=it$ implies $b_f c_f'=1+t^2>0$, so neither off-diagonal entry vanishes and the slopes are $(1-it)/b_f,(-1-it)/b_f$. This proves the equivalence of the line restrictions. Quantities $b_f,c_f'$ are matrix entries, not the transmitter constants.

It remains to verify realizability with the real signals, not just a complex diagonalization. In the physical bases just constructed (35) diagonalizes all specified blocks by I9; all column scalings are absorbed into the scalar coefficients. At the representative frequencies choose independent complex source vectors by I1. For finite periodic words fill in only the required conjugate mirrors and put unused frequencies to zero. The inverse DFT is real, and the selected entries are unchanged. For I8 use (44) with the period factor. Make each interpolation pulse $p_f$ equal in transform to one at $f$, zero at all other representative nodes **and at every negative mirror**, using the union of nodes for the interpolation. Replace the pulse innovation term $p_f(t-kT)V_{k,f}$ by
$$
p_f(t-kT)V_{k,f}+\overline{p_f(t-kT)V_{k,f}} .
$$
The additional pulse has transform zero at each representative because the original pulse vanishes at the opposite nodes. Thus the real signals yield exactly the old selected entries in (44), including all conjugated slots, and have the same bounded-duration and moment properties. Causality and the finite lag support of the construction are preserved. This proves both necessity and sufficiency. $\square$

For a filter **before** the IQ image map, a known noncommuting image map could first be undone on the augmented outputs. With both unknown in that order, condition (50) need not hold. A time-varying mixing direction, differential transmitter filters on the real streams that do not preserve the real-line steering law, or a restriction on the admissible scalar filter can also change the inverse problem. What follows is for the displayed physical order and the stated selected-list experiment.
