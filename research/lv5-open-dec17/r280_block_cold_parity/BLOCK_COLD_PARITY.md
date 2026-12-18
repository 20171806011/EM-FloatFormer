# R280 — Fixed cold-read budgets attain the adaptive order nonadaptively

Use R279's fair k-bit source, at most B archive bits, late nonzero parity, and independent jointly targeted reference attenuation κ. Suppose 1≤q≤B≤k and k≥2q. Then
`Adv*_q = Θ_q(κ sqrt(B^q / 2^k))`.
This is a per-fixed-query average advantage over guessing, minimised across queries; constants may depend on q. Deterministic query-dependent addresses suffice and can all be selected before any archive contents are seen.

Partition k source coordinates into q blocks as evenly as possible, and split the storage budget B similarly. Align larger budgets with larger blocks so each B_i≤k_i. R279 supplies a single addressed read in each nonzero-query block with signed correlation at least (1/2)sqrt(B_i/2^k_i). The zero local query contributes constant +1, hence correlation 1 with no read. Independently distributed source blocks imply correlations multiply; the one overall reference attenuates only the joint result and is paid once. With B_i≥B/(2q), the achieved advantage is at least (κ/2)2^(−q)(B/(2q))^(q/2)2^(−k/2). The adaptive upper from R279 is (κ/2)sqrt(sum_{j=1}^q binom(B,j)/(2^k−1)), of this same fixed-q order. This does not remove possible finite constant gaps or match uniformly in growing q. Time, address availability, write and working memory are not included for free.

At k=3, B=2, no shared seed and deterministic archiving, the two-read upper limits worst correlation to sqrt(3/7), while the finite correlation grid has spacing 1/4. This guarantees ≤1/2 for some parity. The archive of one raw source bit plus a two-bit bent sign attains worst correlation 1/2 via full MAP, and R279 attains the same with one read using a different archive. Exact numerical improvement from an extra read is zero in this tiny instance. Both the finite endpoint and the analytic asymptotic claim are synthetic; no model, radio, or hardware was used.

Finite.lean checks the explicit seven-query witness and grid implication with Lean 4.37.0. The general block construction, Parseval derivation, and full numerical histogram are not formalized in Lean.
