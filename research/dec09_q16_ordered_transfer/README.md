# Q16/Q3: a scalar transfer check can hide the sign of an ordered coherent cascade

**Decision.** A held device × environment combination can pass *every* linear-polarizer intensity check, and both isolated module calibrations, while giving the opposite sign of circular polarization. If a signed cause or order is the target, add a traceable matched circular control, not more of the same linear powers. Separately, if input batches have independent amplitude scales and only normalized linear powers can be compared, the sharp universal line-table check has **five input rays, not three**. Even that check is blind to conjugation.

This is a synthetic/analytical two-polarization model, not a field result or a claim that a known physical layout has uncertain order.

## 1. Frozen crossed transfer and typed cause

At declared input/output reference planes, use invertible, stable narrowband Jones matrices with calibrated coherent axes and one fixed operational sign convention. One **device module** may add a quarter-wave relative retardance $D=\operatorname{diag}(1,i)$; one **environment module** may perform the real 90° polarization rotation $R=\bigl(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\bigr)$. Unit amplitude is already passive/lossless here. The controlled topology can put the rotator after the retarder or before it, with both in the same reference basis; for example place independently qualified elements in the two slots of a fixed two-mode path. Each possible topology has whole trace $J=RD$ or $K=DR$ with the rightmost factor applied first. This models an unbound order/inconsistent reference-plane placement, not a receiver sitting at a position already proved to be downstream of all environment mixing. A traceable topology or matched basis-transport receipt would itself eliminate the uncertainty in this model.

The three accessible device × environment cells $(I,I),(D,I),(I,R)$ are **identical as whole coherent operators** in the two layout worlds. Their independently validated standalone calibrations may be exact. At the held simultaneous cell,
$$
 RD=\begin{pmatrix}0&-i\\1&0\end{pmatrix},\qquad
 DR=\begin{pmatrix}0&-1\\i&0\end{pmatrix}=i\,\overline{RD}.
$$
For any real Jones input $x$ (linear polarization) and real analyzer $q$, the calibrated intensity $|q^\top Jx|^2$ agrees in both worlds. Both layouts also preserve total power on every genuinely complex input, since they are unitary. Even an independent *held-layout* linear intensity calibration cannot distinguish them; it need not read the scored circular receipt. The signed target response is the Stokes component
$$
 S_3(y)=2\operatorname{Im}(\bar y_1y_2)/\|y\|^2 .
$$
On the balanced linear unit input $(1,1)/\sqrt2$, $RD$ yields $S_3=+1$ and $DR$ yields $-1$. A real axis-aligned pilot is useless in this very same fixture: it has $S_3=0$ in either order. A signed cause conclusion here means **which of the two fixed admissible orders produced the measured handedness given exact standalone operators**. It does not identify where arbitrary unknown device or path faults occurred. A handedness label requires a physical orientation and phase reference, not just a received intensity or an internally chosen sign.

## 2. Exactly what is certified by all linear powers

### Absolute intensities: 3 × 3 on a locked electromagnetic scale

For any two invertible complex two-port matrices J,K,
$$
 |q^\top Jx|^2=|q^\top Kx|^2\quad\text{for every real }(q,x)
 \quad\Longleftrightarrow\quad
 K=\lambda J\ \text{or}\ K=\lambda\bar J,\quad|\lambda|=1 .
$$
Indeed the equality is a real-variable polynomial identity, hence an equality over the complex polynomial ring using $F_J(q,x)=q^\top Jx$: $F_JF_{\bar J}=F_KF_{\bar K}$. The homogeneous quadratic $F_J$ is irreducible there: if it factored into two linears, the absence of $x$-only and $q$-only terms forces one factor to depend only on $x$ and the other only on $q$, so J would have rank 1. Unique factorization therefore identifies $F_K$ up to scalar with $F_J$ or $F_{\bar J}$; the measured energies determine modulus 1. Conversely either relation gives the same linear powers. The claim is for nondegenerate coherent two-port operators, not absolute response of a rank-one polarizer.

Absolute measurements on *any* three distinct real input rays and three distinct real analyzer rays, with known actual wave amplitudes and scales, amount to the whole table. Hold each analyzer fixed and interpolate the homogeneous quadratic across the three inputs, then across the three analyzers. A nonzero binary homogeneous quadratic has at most two distinct projective roots. This is sharp in a rectangular product menu for the stated identification class. With only two input rays, use their real basis to make independent complex phase multipliers on the two columns. In particular compare I and $\operatorname{diag}(1,i)$ in that basis: all analyzer intensities agree on the two test rays but the new matrix is neither the original nor its conjugate up to a single phase. The same argument on rows covers two analyzer rays even with arbitrary inputs. A different nonrectangular collection may use another count; 3 × 3 is the scope, not a global nine-measurement theorem.

### Fractions with a new gain per input: five rays are exactly necessary

Suppose instead that each input has been independently normalized by a same-output two-port total, so one compares only
$$
        p_J(q,x)=|q^\top Jx|^2/\|Jx\|^2
$$
for real unit analyzers q. This applies when important absolute amplification information is not cross-bound between excitations. This scalar fraction itself requires the separate total power and a matched numerator with the same gauge; a lone amplitude power reading with unknown per-exposure gain is not this observable. Per realized input ray two independent linear fractions (e.g. analyzers e1 and 45°, plus total power) give Stokes $S_1,S_2$. Pure nonzero coherent Jones vectors satisfy $S_1^2+S_2^2+S_3^2=1$, so a matched pair has either the same complex output ray or the conjugate ray. One sees this directly from the two diagonal entries and the real cross entry of its normalized rank-one coherency matrix; only the sign of its imaginary cross entry is free.

For invertible J,K and any five distinct real input rays, equality of these fractions forces $K$ to be a nonzero complex scalar times J or $\bar J$. On each input either
$$
       F(x)=\det(Jx,Kx)=0,\qquad
       \text{or}\qquad G(x)=\det(\bar Jx,Kx)=0 .
$$
Each is a complex homogeneous quadratic on the real projective line; if both are nonzero they can cover at most four distinct rays. An identically zero determinant means the relative map fixes every input ray, and is scalar (two basis eigenlines and their nontrivial sum suffice).

**Four always admit a counterfit.** This is not a failure of one badly placed calibration. For any four distinct predeclared real rays, apply a real invertible basis change putting two at slope 0 and infinity, with remaining two finite nonzero slopes $r,s$. In homogeneous coordinates use vectors $(1,t)$. Pick a real $\kappa$ of sign opposite $rs$ and not in $\{-1,0,1\}$. Set
$$
 a=-\frac{\kappa(r+s)}{1+\kappa},\quad c=-\kappa rs,\quad
 H_0=\begin{pmatrix}a&1\\c&-a\end{pmatrix},\quad
 \Delta=a^2+c>0,\quad D_\kappa=\operatorname{diag}(1,\kappa).
$$
Here $H_0^2=\Delta I$. The determinant comparing $H_0(1,t)$ and $D_\kappa(1,t)$ is
$$
 \kappa t^2+(1+\kappa)a t-c=\kappa(t-r)(t-s).
$$
Choose an invertible J with $\bar J=J H_0/\sqrt\Delta$; its rows can be the real $+\sqrt\Delta$ left eigenvector $(a+\sqrt\Delta,1)$ and $i$ times the real negative eigenvector $(a-\sqrt\Delta,1)$. Take $K=J D_\kappa$. On the 0 and infinite rays K's output is proportional to J's, while at r,s it is proportional to $\overline{Jx}$, so all four normalized linear tables coincide. Yet $D_\kappa$ is non-scalar and $H_0$ isn't diagonal, so K is neither proportional to J nor $\bar J$. Transport the matrices back through the real input basis; conjugation commutes with this transport. A suitable scalar attenuator makes each operator passive without changing any normalized power evidence. They are general invertible coherent cascade candidates; this lower bound need not be sharp if a stronger unitary-only or perfectly known topology prior is imposed. No lower bound for outcome-adaptive probe selection is asserted. It does not conflict with the usual three **full Jones ray-pair** calibrations: those reveal the entire complex output ray, rather than one of two candidates independently at each input.

Thus when oscillators or gain controls prevent comparing absolute energy between acquisitions, a three-ray linear-power pass cannot even certify the two-element conjugation class. Five rays close exactly that loophole, but no number of linear-only checks in this model certifies the sign between a genuinely conjugate pair.

## 3. One signed control is necessary and sufficient, at a sharp margin

Suppose the known order candidates remaining after a linear-power pass are J and its conjugate up to scalar, not two arbitrary noisy fits. Execute one independently matched circular-analyzer trial on a prechosen **real unit** input x in the same held layout/configuration, without revealing its sign during ordinary transfer scoring. Use analyzer $(1,i)/\sqrt2$ with the convention of §1 and report its fraction of the simultaneous coherent two-port total. The two predictions are
$$
       \tfrac12(1+S_3(Jx)),\qquad \tfrac12(1-S_3(Jx)).
$$
A common gain cancels; an uncalibrated differential phase in the detector can instead flip handedness and must not be hidden in the normalization. One such logical scalar needs a genuine circular projection (or a coherent cross-quadrature readout) plus its same-gain total receipt. Price both if they require independent port measurements. An independent audit can obtain it on a matched calibration excitation for the same persistent layout/epoch, not by opening an arbitrary old held target. If the layout can change when the excitation changes, that portability is an unproven premise.

For a deterministic additive error bound $\epsilon$ **on this normalized fraction**, classification by the best available real input is guaranteed iff
$$
       2\epsilon < m(J)=\max_{x\in\mathbb R^2\setminus\{0\}} |S_3(Jx)|.
$$
The forecast intervals intersect at equality via their midpoint 1/2 (also possible if the fraction report is clipped to [0,1]). With strict separation test which interval contains the measured value (reject an inconsistent result); zero signed controls cannot decide a nontrivial conjugate pair even with exact linear evidence. An arbitrary incomplete range of feasible probe rays replaces the maximum by the maximum over that admitted menu; without attainment use the corresponding strict supremum criterion.

To choose the pilot, use $A=\operatorname{Re}(J^\dagger J)$ and $C=\operatorname{Re}(J^\dagger \sigma_y J)$ with $\sigma_y=\bigl(\begin{smallmatrix}0&-i\\i&0\end{smallmatrix}\bigr)$. They are real symmetric, A is positive definite, and $S_3(Jx)=x^\top Cx/(x^\top A x)$ on real x. Thus $m(J)$ is the maximum absolute generalized eigenvalue of $(C,A)$, attained along a corresponding real ray. If J is not projectively real then $m(J)>0$, indeed one of e1, e2 and e1+e2 has nonzero $S_3$. To see this, if the first two outputs have zero circular component, write them as complex scalars times two independent real vectors; the third output has circular numerator proportional to the imaginary part of the product of one scalar conjugate with the other, times their nonzero real determinant. If it too vanishes, the scalar ratio is real and J is projectively real. In that case there is no distinct conjugate ray to distinguish. A pure global phase difference is also invisible to this normalized check; a task that truly needs absolute phase instead needs a coherent external reference. For the crossed quarter-wave fixture, $m=1$ (balanced linear input), hence exact discrimination iff $\epsilon<1/2$ under this deterministic error model.

What can pass: if the task only asks a conjugation-invariant output (e.g. transfer of linear intensity) the verified linear table addresses it directly. If independently known order alternatives are neither proportional nor conjugate, the qualified full linear check rejects at least one. If the target is held signed circular response and both conjugate worlds remain allowed, a linear pass is not a signed pass. The error threshold here assumes exactly identified candidates/modular calibration and precise pilot description; it is not an estimate of parameter uncertainty obtained from noisy fitted powers, and it is not a policy-wide receiver/propagation causal claim.

## 4. Acceptance checklist and verification

Before reporting a held device × environment combination: (i) register the ordered reference planes or admissible order alternatives, and independently calibrate isolated factors; (ii) distinguish calibrated absolute energy from per-exposure normalized fractions, including the physical total measurement; (iii) retire the amplitude-only verification gate for signed claims exactly where a conjugate fit remains; (iv) if using the extra signed control, lock analyzer orientation, pilot geometry, configuration/epoch binding and a demonstrated fraction error bound below half the predicted separation. If neither a verified topology nor this observation exists, return the compatibility set/abstain. No high accuracy on the visible diagonal controls, and no amount of same-kind scalar rereading, changes the exact ambiguity.

**Relation.** [Calibrated amplitude closure](https://github.com/20171806011/EM-FloatFormer/commit/7796e0187468ce9897b9f07b9b7c9f52b4a8b8af) treats scalar products and gain calibration paths. [Coherent Jones recombination](https://github.com/20171806011/EM-FloatFormer/commit/e4f4a86682420e50000dd8ea25cb82e6b2467308) and [conditioning](https://github.com/20171806011/EM-FloatFormer/commit/e0e4e71e979f571580e4805e246ae674bf7cfcca) concern matched **complex ray pairs** of one order-known operator. [Reciprocal cause discrimination](https://github.com/20171806011/EM-FloatFormer/commit/e66b8c36d4a7ad7d03256c83b2623e83ac432c73) uses scalar reverse/tap factorization. [Q10 operator order](https://github.com/20171806011/EM-FloatFormer/commit/ca6bf32f32741b793a8e88012f8712f9274e5855) handles time-shift/modulation under coherent phase reports. These are different from the exact *all-linear-power* quotient and calibration-normalization distinction here. For physical Jones/Stokes conventions see [Hamaker, Bregman & Sault, radio polarimetry I](https://aas.aanda.org/articles/aas/pdf/1996/07/dst6484.pdf); the sign convention in this experiment is the explicit formula above.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true OrderedTransfer.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks 11 finite/algebraic statements: exact opposed hardware products and linear powers, signed balanced control, integer Stokes identity/sign alternative, three-root quadratic obstruction, four-ray cross-ratio construction identities, and interval touching. The complex UFD argument, projective five-ray proof, continuous eigenvalue optimum and physical calibration qualifications are written proofs, not end-to-end formalized. Fraction/quadratic-field replay checks 6,400 matched absolute powers, 19,683 coherent accessible-cell checks, 870 canonical arbitrary-four-ray panels and 83,520 matched normalized analyzer controls plus fifth-ray rejection. No field data, hardware, models or new external operations.
