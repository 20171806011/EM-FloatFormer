# A common-cut theorem for selective late-role readout

**Counterfactual condition.** Changing the target role must change its predicted bit; changing any other role must not change it, under the same nuisance and hidden sensor errors. **One read-only cache family** has unique Bayes decisions per role and fixed strictly positive sensor noise, yet the resources needed to get those decisions from the cache depend jointly on the role interventions, calibration algebra and when the role becomes known. Neither correct marginal readouts with full access nor a bitwise unchanged cache suffice.

The model stores \(b_i=X_i+q_i(W)+\eta_i\) and uniform binary calibration \(W\). The \(q_i\) are known quadratics; hidden flips have probability \(0<\rho_i<1/2\). Each allowed expensive read is one explicit binary **linear** mask; it may depend on previous probe replies only if adaptivity is allowed. No masks are permitted to evaluate a hidden nonlinear pipeline. Full [model and proofs](PROOF.md).

## Exact conditions, explicit implementations

Let \(m\) be the number of roles, \(d=\dim W\), \(B_i\) the quadratic polar forms, and \(2t_i=\mathrm{rank}\,B_i\). Write \(U\) for their common radical and \(\nu\) for the largest dimension of a subspace **isotropic for every** \(B_i\).

| Mode | Minimum for exact Bayes risk and role selectivity |
|:---|:---|
| Fixed shared linear seal | \(m+d-\dim U\) stored bits |
| Adaptive common reads, role revealed only afterward | \(m+d-\nu\) returned bits |
| Role \(i\) announced first | \(t_i+1\) adaptive or \(2t_i+1\) nonadaptive returned bits |

A prescribed linear seal succeeds iff its kernel lies in the graph \(\{(q(v),v):v\in U\}\). The smallest successful linear seal also admits all the optimal late role-specific selectors and the optimal pre-role adaptive program. The construction computes masks via binary linear systems, not tables of unseen outputs. It can implement a mask by a scan of the stored bits while charging the returned bits separately from actual mask-evaluation time and public parameters.

For edge corrections \(q_{uv}=W_u W_v\), \(\nu=\alpha(G)\): shared adaptive reads cost one bit per role plus the minimum vertex cover of the calibration graph. A **6-vertex star and 6-vertex path** have the same five roles, all individual probe budgets (2 adaptive, 3 fixed), the same sensor-noise risks and the same minimum linear seal of 11 bits. But they require **6 versus 8** shared adaptive reads *before* the role is revealed. This is a direct paired obstruction to inferring a joint frontier from marginal readouts or the common radical.

## Approximation matters

For one later named role, \(t=\mathrm{rank}\,B_i/2\), the adaptive and fixed correlation at \(k\ge1\) probes are, exactly,
\[
2^{-\max(0,t+1-k)}\quad\text{and}\quad
2^{-\max(0,t-\lfloor(k-1)/2\rfloor)}.
\]
At \(k=0\) correlation is zero. Correlation \(A\) gives risk \(\rho+(1-2\rho)(1-A)/2\). The matching approximate rules are **selective** even when they err. For \(t=1,\rho=1/8,k=2\), the optimal risk is \(1/8\) with adaptive and \(5/16\) with fixed reads.

For shared pre-role adaptation, any budget below \(m+d-\nu\) forces some role's normalized excess \((R_i-\rho_i)/(1-2\rho_i)\) to be at least \(1/(4m)\), even with a public seed. For two disjoint edge roles this bound is tight at **3 probes instead of 4**: each role's risk at noise \(1/8\) is precisely \(7/32\). The deficient joint clean success is at most \(3/4\); with independent noise the two-edge example falls from \(49/64\) to exactly \(77/128\) both correct. A fixed rank-deficient linear seal forces some role's normalized excess at least \(1/4\).

**Transferable principle:** an adaptive transcript is a common affine leaf. To preserve all roles, every nuisance direction in that leaf must make every required readout jointly affine; the necessary polar constraints also supply a matching query protocol in this family. **Limit:** this does not hold unconditionally for nonlinear cache access, unspecified data distributions, unpriced decoder computation or arbitrary learned representations. The general problem would need an approximate joint-restriction theorem or a replacement geometry. No empirical field or host data are used.

## Verification

Python standard library only; use CPython 3.10+ without `-O`. For Lean put the official stock Lean 4.36.0 Linux x86-64 **binary directory** (not an elan wrapper) first on PATH.

~~~sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
python3 -B exact.py > "$out/exact.json" && cmp exact.json "$out/exact.json"
python3 -B verify.py > "$out/lean.log" && cmp lean.log "$out/lean.log"
~~~

Exact integer/rational checks include all 29,212 fixed mask subspaces at three symplectic pairs plus role bit, small independent optimal adaptive parity-tree searches, all 1,099 labeled graphs on 1–5 vertices (compared with independent minimum-cover checks), direct solver vs explicit compiled masks on six families, and fair randomized protection at one bit short. The search for small witnesses is for validation; the proof's matching readout uses a basis and Gaussian elimination per known coset. Finding a largest common-isotropic basis itself need not be efficient: the graph case contains minimum vertex cover.

| Lean module | Checked statements |
|:---|:---|
| Geometry | Role flips, noise-cost equation, radical stabilizer as graph, polar obstruction from affine-leaf purity, exact coset parity extension. |
| Parity | Transcript fibers exactly constraints of the executed masks; translated fiber directions closed under addition; answer consistency, depth and explicit linear masks. |
| GraphRole | Edge polar determinant, nonzero-distinct forms force a determinant witness, independent representatives and coordinate-space converse, endpoint-conditional mask. |
| Bias | Exact integer sign sum for omitted independent bilinear pairs and noise/near-gap arithmetic. |

The verification log records `--trust=0`, per-module normal replay, merged normal and `--fresh` replay, and axiom declarations for all 37 named statements; expected standard axioms only. **Written rather than a single Lean theorem:** finite-field rank/dimension, symplectic normal form, conditioning and noise laws, leaf-space assembly and optimizer, exact nonadaptive coset average, graph dimension reduction, sharp joint approximate gap. CPU enumeration is supplementary validation, not claimed as a substitute for these proofs.

Related primary presentations: [On the parity complexity measures of Boolean functions](https://www.sciencedirect.com/science/article/pii/S0304397510001647) supplies the access model; [Carlet's Boolean-functions monograph](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf) covers quadratic polar forms and flat spectra; [Karp's node-cover reduction](https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf) is the graph complexity background. No priority claim for those methods or for unsearched nearby results.

