# A timed path geometry that cannot in general be flattened to one effective operation

This advances the [v4 reversible-frontier project](https://github.com/20171806011/EM-FloatFormer/tree/0b12a86b7867ed6351863ecad3fa86b0c4929a23/research/reversible-clock/frontier-v4) and [its manuscript](https://github.com/20171806011/EM-FloatFormer/tree/f6c12a4eb6380e817a70ed5b64900b1d27c2016d/research/reversible-clock/paper-en). The result is for a **locally labeled, serial configuration geometry**. It provides exact clock and path comparisons and an obstruction to coarse-graining. It does not assert that thermodynamic parameters can be extracted from a dependence graph or from Shannon entropy without a physical model.

## Local data and timed geometry

Start with a finite directed graph of legal configurations. Label each vertex by live storage μ(v). A memory ceiling M keeps only vertices with μ≤M. For each directed move e specify kinetic weight w_e=√α_e>0, retention rate b_e>0, and fixed erasure toll κ_e≥0. The midpoint model uses b_e=γ(μ(v)+μ(v'))/2 (or includes a fixed additional baseline). The results for a specified path also allow an arbitrary positive given b_e. Reversible transitions can be traversed in both directions, have zero erasure toll, and may have the same local kinetic/retention labels if the device is physically symmetric. An irreversible transition is directed and contributes its given toll, which can be stipulated to be a price times bits erased when those bits and charging convention are independently defined. The graph alone does **not** define that number: for example the same logical bit reset loses one bit under a uniform independent input and zero *conditional* bits if a retained record already fixes the input. To represent input-dependent losses one needs a richer state/transition model; this theorem assumes fixed local tolls.

Lift the graph to elapsed time. Traversing e from t to t+τ>t costs

    A_e(τ) = w_e²/τ + b_e τ + κ_e.

The action of a timed path is additive; the admissible timed path must remain inside the memory filtration and arrive by D. This is directed and symmetric only on symmetric moves at the spatial level; do not identify it with a Riemannian state manifold. Nonnegative time price λ yields directed edge lengths

    ℓ_e(λ) = inf_{τ>0} [A_e(τ)+λτ]
           = κ_e + 2w_e √(λ+b_e),      τ_e(λ)=w_e/√(λ+b_e).

Complete the square to prove both formulas. At fixed λ, their shortest-path distance is a (possibly asymmetric) spatial distance with triangle inequality; at a hard deadline its Lagrange bound may **not** be sharp globally (the earlier project exhibits a gap). Take the envelope **after optimizing each path's own clock** to get the hard-deadline value, not the supremum of shortest-price distances.

For a nonempty fixed path P put G_P(λ)=Σℓ_e(λ) and T_P(λ)=Στ_e(λ). Then

    E_P(D) = max_{λ≥0}[G_P(λ)−λ D].

Indeed T_P strictly decreases to zero; if D≥T_P(0) use λ=0, otherwise take the unique positive λ with T_P(λ)=D. That choice is simultaneously a feasible clock and a sharp lower certificate. Under b>0 the optimum E_P is differentiable for D>0, with E'_P(D)=−λ_P(D), including the free-clock boundary where λ→0. The hard-deadline path geometry can compare complete routes with exactly the same elapsed-time window.

## New result 1 — The retention debt of replacing a path by one operation

For a fixed path let W=Σw_e, toll K=Σκ_e, and p_e=w_e/W. Compare the path with one calibrated operation of kinetic coefficient W², the same toll K and scalar rate μ>0. At any time price they differ only via

    B(λ) = (Σ p_e√(λ+b_e))² − λ
         = b̄ − Σ_{i<j} p_i p_j (b_i−b_j)²/(√(λ+b_i)+√(λ+b_j))²,
    b̄ = Σ p_e b_e.

The identity is weighted variance for the variables √(λ+b_e), then rationalization. For a nonconstant retention spectrum, B is continuous and strictly increasing from b₀=(Σp_e√b_e)² to b̄, with B(λ)<b̄ at every finite price. In fact

    Var_p(b)/(4(λ+b_max)) ≤ b̄−B(λ) ≤ Var_p(b)/(4(λ+b_min)).

So the error in effective retention is precisely order 1/λ at short-clock prices, with limiting λ(b̄−B(λ))=Var_p(b)/4. A fixed parked baseline β≥0 gives the transformed response β+B(λ+β), rather than overriding the shape of B. This is a concrete failure of scalar retention under compositional coarse-graining even when short-time work and erasure toll are calibrated exactly.

**Sharp all-deadline comparison (assume nonconstant spectrum).**

* If μ≤b₀, the calibrated operation always has energy no higher than the path. It is strictly lower everywhere for μ<b₀. At μ=b₀ equality occurs once the path is on its free clock.
* If μ≥b̄, the path always has strictly lower energy than the operation.
* If b₀<μ<b̄, there is exactly **one** hard-deadline switch D*. The operation is better below D*, the path above D*. If λ* is the unique solution B(λ*)=μ, then

      T_operation(λ*) < D* < T_path(λ*).

In particular the thresholds b₀ and b̄ are sharp conditions for domination. If the spectrum is constant the formulas reduce to the exact one-operation model with that constant retention.

**Proof of the switch.** The sign of G_path−G_operation is the sign of B−μ. At the common-price crossing its derivative is positive: at λ* the prefactors of the square-root values agree, and B'(λ*)>0 by strict decrease of every nonzero variance term. Hence T_path(λ*)>T_operation(λ*). At D=T_operation(λ*), the operation is exactly optimized at λ*, but the path is not at its own optimum there and gives strictly larger energy. At D=T_path(λ*), the reverse reasoning gives strictly smaller energy for the path. If fixed deadline optimized energies tie, evaluating their lower bounds at one another's optimal prices forces λ_path≥λ*≥λ_operation. They cannot both equal λ*, as the two times differ. Thus at any tie (E_path−E_operation)'=−λ_path+λ_operation<0. A continuous differentiable difference in which every zero has strictly negative derivative can only cross zero once (a second downward crossing requires a zero crossing back). The extreme μ cases follow from pointwise priced domination. At μ=b₀ the two zero-price values tie; the lower free-clock time for the operation follows from (Σp√b)(Σp/√b)≥1 or the derivative of the variance term, and the path with λ>0 costs strictly more than its free value. This completes the cases.

**Exact witness.** A path with two work coefficients 1, retentions 1 and 9, and zero toll has b₀=4,b̄=5. Replace it by the calibrated operation α=4,b=9/2,K=0. At λ*=7/2 the two step square roots are 3√2/2 and 5√2/2; the macro root is 2√2. The hard-deadline crossing lies in (1/√2,8√2/15), and exact rational certificates sharpen it to [0.72894011,0.72894014]. The example compares kinetic primitives under an explicitly specified action; it does not assume that the macroedge is a legal gate on the original graph. A capacity comparison requires checking the legal intermediate peaks independently.

## New result 2 — What the whole energy–deadline curve can identify

Take the same assumption of a fixed finite nonempty path with given labels. Its energy curve for **all D>0** identifies exactly its total toll K and its weighted retention spectrum ν=Σw_e δ_{b_e}, not a list of primitives in order. This is a genuine inverse invariant of the timed geometry; simply knowing a single minimum energy at one deadline does not determine ν.

Direct recoverability: for every λ≥0,

    G_P(λ) = inf_{D>0} [E_P(D)+λ D].

The inequality ≥ follows from the fixed-path price lower certificate. The reverse holds by taking D=T_P(λ). Next W=lim_{λ→∞}G_P/(2√λ) and K=lim_{λ→∞}(G_P−2W√λ). The remaining transform (G_P−K)/(2√λ) near 1/λ=0 is a convergent power series with kth coefficient binom(1/2,k)∫b^k dν; all of these binomial coefficients are nonzero. Thus equality of curves identifies all moments. If two finite discrete measures have the same moments, use an interpolation polynomial equal to one at a chosen support value and zero at each other value of the finite union to see that their masses there coincide. Conversely equal ν and equal K give identical G and E. In particular a genuine multi-level route cannot have an exact one-operation curve: the substitute would have a single atom. Operations with repeated identical retention rates do not require separate atoms. Erasure order, number of erasures, quantum/thermal interpretation, peak capacity and path legality do **not** follow from the curve. In the graph the memory ceiling is given by the filtration and directed erasure by the transitions. Timing by itself does not recover either.

## Reproduction and scope

Run `bash reproduce.sh` with Python 3, Lean 4.36.0, leanchecker, and the matching mathlib build on LEAN_PATH (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842). CPU uses independently rounded rational square-root bounds for 3,150 variance interval checks, 450 exact rational-root identities, 22 certified hard-deadline bisection steps, and four exact finite moment-recovery regressions. The crossing enclosures use feasible rational clocks (upper bounds) and individual route price certificates (lower bounds); numerical price search only proposes rational candidates and cannot create a false certificate.

Nine Lean declarations cover the primitive minimizing square, finite weighted variance decomposition, rationalization, monotone/strict pair-denominator bounds and the crossing's exact radical/time arithmetic. The analytic passage to a curve derivative, its unique switch and the power-series/interpolation inverse argument are supplied as written proofs, not as end-to-end Lean formalization. No quantum geometry, measured device energy, or claim of literature priority is made.
