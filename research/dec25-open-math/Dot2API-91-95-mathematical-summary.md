# December 23–25: returned mathematical consultation results (native Dot2API #91–95)

This is an annotated, non-operational mathematical summary of the previously returned consultations, not the original private task transcripts or a new validation. All launch receipts indicated GPT-6.2 Astra / ultra; actual inference telemetry was not independently exposed. No new training, real captures, hardware measurements, or performance guarantees are claimed.

## #91 — four independent mathematical routes
- Products of real SPD contractions: two SPD factors have positive real spectrum, since their product is similar to SPD. For $m\ge3$ on a common invariant real plane, the reported sharp modulus is $\exp[-m\operatorname{arcosh}(\cos((\pi-\theta)/m)/\cos(\pi/m))]$ with equal fastness and axes advanced by $\pi/m$. The common-plane hypothesis cannot be replaced by merely requiring a final complex invariant plane: a three-dimensional counterexample has $\theta\approx0.45910819,\rho\approx0.35907260$, exceeding the planar bound $0.12383569$. General sharp high-dimensional bound remains open.
- S4 permutation representation: $V=\mathbf R^4=1\oplus U$, $\Lambda^2V\cong3\oplus3'$. For antisymmetric $b$, set $r_i=\sum_j b_{ij}$; gradient part $(r_i-r_j)/4$, cycle part the residual. 144 equivariance checks exact. A genuinely invariant summary with no alternative evidence cannot identify two swapped named labels; equal observation laws give binary minimax error at least 1/2. Dimensionality alone does not prove impossibility.
- Two separate rectangular isometries do not imply the composite is isometric. Nested compatible subspaces are necessary for the proposed construction. Complex64 diagnostic errors for a low-rank versus dense implementation: $2.96\cdot10^{-7}$ spectral, $4.93\cdot10^{-7}$ Gram; BF16 defect $1.26\cdot10^{-3}$. These are numerical checks, not a training result.
- Delayed-query M3 model, uniform bounded box: for $0<\kappa<1/4$ the reported exponent envelope is $[7/8+\kappa/2,\min(1,7/8+\kappa)]$ on uniform finite grids. A clustered menu can retain exponent $7/8$ despite growing cardinality; equal cardinality can produce different exponents. Thus entropy/cardinality alone does not determine the phase diagram. Hermite root bound needs index $\lceil k/2\rceil$; for $k=4$ root is 1, not $\sqrt3$. General intermediate phase diagram remains open.

## #92 — statistical identifiability
- On model class M and observation map F, target H is identifiable iff F(m)=F(m') implies H(m)=H(m') for every admissible pair. For bounded perturbations, disjoint inflated observation images are necessary and sufficient for exact labels. Exact coordinate symmetries do not imply finite-estimator invariance.
- For complex random variables, rotation transports bidegree cumulants by the corresponding phase character. Radialized moments are not full complex cumulants; normalization can break symmetry near zero variance.
- For null and alternative laws P and Q, power of any level-alpha test is at most alpha + TV(P,Q). Therefore even perfect calibration on a specified null cannot guarantee strong detection against every alternative. Finite rank methods require exchangeable independent calibration units; pooled coverage is not individual conditional coverage.

## #93 — finite statistical estimation
- The squared norm of a centered complex proper Gaussian vector is a weighted sum of independent exponential variables determined by the covariance spectrum; a single effective degrees-of-freedom number does not generally specify its distribution.
- Selection, contamination, and temporal correlation can break naive null calibration; different latent source decompositions can induce identical observable laws. A shrinkage rule optimized for squared error need not optimize classification accuracy.
- In the stated oracle mixture model, with known mixture fraction d and off-population mean, the covariance difference of global demixing versus the active-sample average is $(1-d)\Sigma_0/(Nd^2)$, positive semidefinite (conditional on the stated independent fixed-sample assumptions).
- Phase symmetry holds before operations that do not commute with the group action; asymptotic delta-method uncertainty is not exact finite-sample uncertainty.

## #94 — five-pillar foundations
- Contractive finite-state recurrence admits bounded-state abstract streaming; covariance under a represented transformation is conditional and says nothing about unrepresented inputs.
- Identification of a population distribution, a latent decomposition, and a realized sample are different problems. Distinct hidden decompositions can be observation-equivalent.
- Measurement correction in a calibrated parametric model requires identification assumptions; unknown intrinsic impropriety can destroy identifiability even at arbitrarily small noise.
- Mondrian split conformal coverage is conditional on the exchangeable calibration group, with discrete finite rank resolution. Universal acceptance/rejection of arbitrary unseen classes cannot be inferred without a relationship between populations.
- Softmax exact identity $p_j=1/(1+\sum_{i\ne j}e^{s_i-s_j})$. For n competing items, uniform margin $D\ge\log(n(1-\epsilon)/\epsilon)$ suffices and is sharp when all competitor logits coincide. Independent orthogonal anchors are bounded by effective rank, not an unconditional architecture capacity. Equal observation laws separated by Δ yield squared-loss minimax lower bound $\Delta^2(1-\mathrm{TV})/4$. An inverse Fisher matrix alone is not a confidence interval.

## #95 — mathematical and numerical exactness
- Contractive rank-one affine recurrences admit algebraically exact block equations in real arithmetic; rounding and conditioning change finite-precision behavior. Sequential and block arithmetic are not generally bitwise identical. Round-to-nearest tie-to-even exp-to-one breakpoint for binary32 is $-\log(1-2^{-25})$ in the stated ideal rounding model.
- Evaluation of a finite-window functional is not in general invariant under filtering: symmetry of the ideal infinite model does not prove invariance of windowed samples. Quantization envelopes cover only their stated errors, not total uncertainty.
- Covariance and other finite summaries need not identify latent factorization. Identical observable laws can yield different latent conditional variances.
- CV+ categorical marginal coverage: with K folds and sample size n in the stated theorem, lower bound $1-2\alpha-\min\{2(1-1/K)/(n/K+1),(1-K/n)/(K+1)\}$; n-fold reduces to $1-2\alpha$. This is not automatically leaf conditional coverage. Repeated transformations of one underlying sample are not independent calibration units.

## Evidence scope
These are conditional analysis, artificial mathematical fixtures and counterexamples. They are neither a verified physical realization nor a demonstrated gain in a trained model. The underlying consultation records remain distinguishable from this public abridged mathematical summary. The report does not contain real-data or deployment recipes, private task payloads, or credentials.
