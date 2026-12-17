# R45 replay expectations
- Match residual row counts exactly to interval DP for every small group/threshold sequence, including g=0 dates with nonzero r, and verify pointwise monotonicity of surviving counts when dropping any initial prefix.
- The trajectory updater only gets its prior syndrome dictionary and each arriving symbol; any initialization of a growing row is an explicit linear combination of old same-group summaries.
- L=3 profile (0,2,1) exhibits committed widths [1,2,1], with a live nonempty group shrinking at expiry and a previous extra row created from old state; separate gap case discards irrelevant inputs.
- Exhaust all allowed erasure sets in actual fixture windows; no optimality inference from finite sampling beyond the analytic proof.
