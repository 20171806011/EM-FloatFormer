# P4+ | prospective extension, after P4 CPU and proof design | 2026-12-13

The first declaration did not require strict positivity of every kernel entry.
This is an explicitly separate, post-P4 extension. It will not revise the P4
counts, thresholds, failures or preregistration.

Conjugate reachable x by z=1/8+(3/4)x. Keep the P4 visible conditional law
in the x coordinate, i.e. probabilities ((1+4z)/12,(5-4z)/12,1/4,1/4).
Predicted posterior in z units after A,B,L,H respectively:
1/8, 7/8, 1/16+z/2, 7/16+z/2. Predictions before inspection:

* The four joint matrices, scaled by 192, are
  A=[[14,2],[70,10]], B=[[10,70],[2,14]],
  L=[[45,3],[21,27]], H=[[27,21],[3,45]].
  Every entry is strictly positive and the sum has identical rows [96,96].
* All finite-word probabilities from the same stationary prior are exactly
  equal to those of P4. All posterior ties and every stated report error carry
  over. The pure-start likelihood bound is 5, attained at a single letter.
* Check direct integer matrix products on every word through length 7,
  both pure starts and the stationary mixture. Verify every postulated link
  without using floating point. Provide separate algebraic/Lean scope.
  No claims on other parameter values, generic perturbations or active readings.
