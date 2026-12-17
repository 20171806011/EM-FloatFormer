# Q16: four adaptive linear-ray trials suffice where five fixed trials are needed

**Decision.** If each selected input ray returns exact normalized linear Stokes components under one stable invertible Jones matrix, take any three distinct rays first. Compute the finite compatible transfers, then choose a separating fourth ray. At most four transfer classes survive; any seven distinct unused rays contain a valid fourth. Three trials cannot guarantee identification even when chosen adaptively. Even an infinite linear-only sweep cannot identify absolute circular handedness.

This closes only the noiseless normalized-linear query bound left open by [the ordered-transfer calibration result](https://github.com/20171806011/EM-FloatFormer/commit/2ee6d27230f11e7822cc7d34e826173f58ee863a). It does not replace the matched signed calibration for orders that differ by conjugation.

## 1. The exact three-ray exception

A legal input is a real projective ray $[x]\in\mathbb{RP}^1$ in a fixed calibrated input basis. A trial returns normalized $(S_1,S_2)$ of $Jx$ (equivalently all normalized real analyzer fractions) for one unknown fixed $J\in{\rm GL}_2(\mathbb C)$. The fractions use the same-trial coherent two-port total; they are not independently renormalized numerator channels with unknown differential gains. The whole fraction record is one input trial, not one raw hardware sample. Gains can be renormalized separately across rays. No signed circular analyzer, complex output or relative amplitude between trials is supplied. The model allows any invertible coherent transfer; a unitary-only prior is not assumed. Every projective candidate can be scaled to a passive operator without changing these data.

The target is the observational class $\{[J],[\bar J]\}$, where brackets discard one global nonzero complex scalar. Each exact return has $S_3=\pm\sqrt{1-S_1^2-S_2^2}$ because the output is a pure Jones polarization. Thus its possible projective output rays are a singleton real ray, or a nonreal pair $\{b,\bar b\}$. A mixed/depolarized Stokes model is outside scope. An exact receipt outside the unit disk is a model/receipt failure, not a reason to invent a sign.

Pick three distinct input rays $x_1,x_2,x_3$ and denote the possible output sets $B_1,B_2,B_3$. Select a lift $b_i\in B_i$ with all $b_i$ distinct. Each lift has a unique projective invertible transfer. For construction take bases $U=[x_1\ x_2]$, $V=[b_1\ b_2]$, set $x_3=U(c_1,c_2)^\top$, $b_3=V(d_1,d_2)^\top$, and use
$$
 J=V\,\operatorname{diag}(d_1/c_1,d_2/c_2)\,U^{-1}.
$$
All ratios are nonzero because the three input and output rays are distinct. Conversely mapping the first two rays fixes those columns up to multipliers; the third fixes their ratio. Enumeration gives all possible fits. Pairwise distinct lifts are essential: keeping the same orientation of a repeated pair would make the fit singular.

Let $u$ count distinct **nonreal conjugate pairs** among the three output sets. Sets are identical or disjoint as conjugation orbits. A real singleton cannot recur for a valid invertible transfer. A nonreal pair can recur at most twice, in which case the two lifts are forced to be opposite. Hence every distinct nonreal pair contributes exactly one binary choice, including a recurring pair. There are $2^u$ distinct projective fits; global conjugation pairs them freely when $u>0$. The number of observational classes is $|\mathcal C|=2^{\max(0,u-1)}\in\{1,2,4\}$.

Fewer than three distinct input rays never determine an arbitrary invertible transfer in this class: even with two oriented outputs their relative column multiplier is free. After three, identification succeeds **iff $u\le1$**. This includes all-real returns, one nonreal pair appearing once, or one pair appearing twice and a real third. If $u=0$ the fit is projectively real by uniqueness and conjugation. If $u\ge2$, do not select a default sign; genuinely different transfers remain.

## 2. Adaptive fourth and sharp three-trial lower

For two distinct candidate classes J,K, their fourth normalized linear report collides at x iff
$$
 F(x)=\det(Jx,Kx)=0 \quad\text{or}\quad G(x)=\det(\bar Jx,Kx)=0.
$$
Because the classes differ, neither determinant is identically zero. If one were, the corresponding relative projective map would fix every real ray and be scalar by the three-ray uniqueness argument. Each polynomial is homogeneous quadratic in two real coordinates with complex coefficients, with at most two distinct real projective roots. Their union contains the three already probed rays and has at most **one** additional ray. Thus at most $\binom{|\mathcal C|}{2}\le6$ unused rays fail to separate some pair. If $|\mathcal C|=1$ stop. Otherwise compute all candidate predictions at each fallback ray, pick one giving distinct predictions, and identify the class by its measured response. **Any seven distinct unused admissible rays suffice** (ten available rays in the whole menu when the first three are fixed). This is not a minimum hardware menu size. Only the choice of the fourth ray is adaptive: mathematical candidate predictions do not require any extra physical reads.

The earlier fixed-four lower is not contradicted. For instance start at slopes $0,\infty,1$ and preselect $-1$ as the fourth. Take J with rows $(1/2,1)$ and $i(-1/2,1)$, and $K=J\operatorname{diag}(1,1/4)$. At each of the first two inputs the two fits agree, and at the third and fourth inputs their outputs are conjugate, and these are different observational classes; slope 2 resolves them. The pinned result gives a counterfit for any four fixed distinct rays under the same unrestricted model.

**No adaptive three-trial guarantee.** For a deterministic policy reply with disjoint nonreal conjugate pairs on its consecutive distinct probes, choosing each new pair different from the previous pairs. At every stage a compatible invertible operator exists: select lifts and use interpolation when the third distinct input arrives (a partial two-ray match always extends). A repeat returns its earlier exact answer and gives no new constraint. The completed transcript of three distinct inputs is realized by four different classes. Those fixed worlds replay the same adaptive path, because the policy sees only their shared normalized replies. No single output is correct in all four. An uncertified early return does not count as full identification.

The impossibility also rules out a pointwise almost-sure guarantee for randomized measurable policies with a hard three-trial cap. Put a positive smooth prior density on the projective matrix manifold. For a fixed random seed, serve repeats from their identical exact prior responses and pad shorter paths to three distinct rays; this can only give additional usable information. The first exact **lifted** output has positive density on the complex projective line. Conditional on it, evaluation at the now-fixed distinct second input has positive density away from the first output. To see this, parameterize matrices by the images of three fixed distinct input rays, with the first chosen pilot one of them: conditioning on its image leaves positive density on the two remaining coordinates. At each fixed first output, simply change the other two fixed input coordinates to ones including the selected second input. Conditional on the first two lifted outputs and hence the input path, the remaining transfer freedom is a nonzero complex relative diagonal factor in those two bases, with positive density. Evaluating at the distinct third input maps this factor bijectively and smoothly to the projective line minus the first two outputs. Thus the lifted rays have equivalent density on distinct triples also under adaptive input choice. Real or conjugate-pair degeneracies are null. The normalized observation folds this generic set by independently conjugating the three coordinates; each sign choice has positive conditional weight because the fold is locally nonsingular on each hemisphere. All four classes remain possible with positive weight almost everywhere. No measurable estimator succeeds with probability one under the prior. Integrating over the policy seed rules out a pointwise almost-sure guarantee. This does not assert an optimal nonzero-error risk for randomized policies.

**No absolute sign.** On every adaptively reachable input J and $\bar J$ have identical normalized linear reports. Unless J is projectively real they can have opposite nonzero circular response on real inputs. The four-trial recorder certifies the class only, not which physical sign or conjugate order actually occurred. That requires a different coherent/circular measurement or already authenticated topology receipt.

## 3. Only a localized final-read noise certificate

When the first three reports are exact, the list is known. For any legal fourth ray t and candidates $J_j$ put $s_j(t)=(S_1(J_jt),S_2(J_jt))$ and
$$
  \Gamma(t)=\min_{j<k}\|s_j(t)-s_k(t)\|_2.
$$
A deterministic Euclidean error radius $\eta$ on the **two-component normalized fourth report** permits guaranteed identification using t iff $2\eta<\Gamma(t)$, by disjoint closed balls and the midpoint witness at equality. The midpoint of two valid Stokes projections stays in the disk. Thus within a locked finite pool, maximize this computable gap before the trial. This tests the planned report margin; it is not a general stability guarantee from four noisy measurements or a bound on raw sensor voltage. When earlier records are imperfect the candidate set need not be finite and the algorithm here cannot be applied just by treating measured values as exact.

No uniform fourth gap holds for the fixed initial panel $0,\infty,1$ even with candidate matrices close to unit condition number. For $0<h\le1/4$ use
$$
 J_h=\begin{pmatrix}1&ih\\-ih&1\end{pmatrix},\quad
 K_h=J_h\operatorname{diag}(1+h^2-2ih,\ 1+h^2+2ih).
$$
At the two coordinate rays their outputs agree projectively; at slope 1 the outputs are conjugate, since $J_h^{-1}\bar J_h(1,1)^\top$ gives precisely those two column factors divided by $1-h^2$. They are not one class: the unequal column factors forbid global proportionality, and their common nonreal coordinate output forbids conjugacy. Both matrices tend to I. Their condition numbers are $(1+h)/(1-h)$, since the two diagonal factors for K have the same modulus. For all unit real x, the projective chordal distance $d(J_hx,K_hx)$ is bounded by $\|(K_h-J_h)x\|/\|K_hx\|\le (1+h)(2h+h^2)/(1-h)<4h$. The normalized full Stokes vector distance is twice projective chordal distance (equivalently use the normalized rank-one coherency projectors). Thus the two predicted linear reports differ by less than $8h$ at **every** eligible fourth ray. Both can be made passive by scaling without changing the reports. This is a finite-separation warning for this panel, not a universal finite-noise lower bound for every adaptive multi-round design.

## 4. Reproduction and qualification

Before using as a matched calibration control, freeze the stable Jones/custody regime, measured input orientation, normalization denominator and the candidate fallback rays. Do not score corrected circular signs as a by-product of a linear-only fit. If assumptions, predicted margins or independent receipt qualification fail, return the compatible classes and do not treat lack of further observations as a pass.

The paired coherent Jones theorem identifies with three full complex rays using different evidence; the pinned fixed normalized linear theorem identifies the observational class with five predeclared real rays. The new difference is exact sequential choice at the **same per-trial normalized linear interface**. We do not investigate additional archives, run a host, change any physical calibration rig, or extrapolate to noisy full acquisition.

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true AdaptiveRays.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 verifies 12 finite/integer declarations: lifted-class counts for all nonreal/duplicated/real types shown, an abstract distinct probe pool exceeding its blocked list (six versus seven), the third-ray diagonal uniqueness algebra, integer quadratic root counting and the at-most-one extra collision consequence, and closed-interval overlap at the error margin. The general complex projective interpolation, normalized Stokes equivalence, randomized prior argument and Euclidean report-ball calculation are written proofs, not end-to-end Lean developments. The Gaussian-rational checks enumerate 1,320 three-output panels (912 need the fourth), 1,872 pairwise collision checks, 96 explicit outcome-adaptive lower transcripts, the failed fixed fourth and alternative, and a shrinking-margin control. No real observations, hardware or new model calls.
