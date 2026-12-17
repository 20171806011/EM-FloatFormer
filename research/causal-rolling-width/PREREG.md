# Rolling overwrite versus an XOR walk | local lock, 13 Dec 2026

Freeze the following before the dedicated theorem run and exact tests,
after an analytical design informed by the separate one-flip family.
This is not a claim of independent third-party timestamping or priority.

d=2^r, r≥3, k≥2, L=kr≤d−1, Q=d^k. Start X=Y=0; on each new letter
a in [0,d) set X=d*(X mod d^(k−1))+a (the last k letters, newest
least significant). Set Y=Y XOR g(a) with g(0)=0, g(1..L) the binary
basis, and remaining values 2*(a−L)+1. At the current X,Y the single
passive source has masses 2Q+X, 2Q+Y, 2Q−X, 2Q−Y on letters 0..3,
and 2Q on each other, denominator 2dQ. Forecast next 0 or next 1,
separately. Uniform absolute error 0≤epsilon<1/(4dQ) for every finite
word, including empty. No randomization or persistent channels except
the bit register; the public clock and combinational work are free.
Only the writer sees the fresh letter. No extra writes. All same-tick
code aliases and clock reassignments legal subject to actual Hamming
distance ≤1 at each transition.

Predictions:
* Q abstract forecasts and labels for each task; each reaches all Q
  values at the same time L. Both tasks have d distinguishable
  successors on each step, with identical singleton letter partitions.
* Y has exact one-flip width d−1. A cyclic bank construction realizes
  X with k(d−1) bits. Necessarily X satisfies kd<3b, preferably via
  a kernel-checked weighted cube inequality. Aim for a written or
  stronger checked kd/e bound and the finite local first-branch bound
  d^k≤V_b(k)−C(b+1−d,k) where V_b is Hamming ball size.
* Thus the width ratio is unbounded, e.g. k=r≥5. Do not claim an
  exact X optimum unless upper and lower bounds coincide.
* Check finite arithmetic and realizations for small cases and large
  integer counts without enumerating the huge word sets. Distinguish
  proofs from tests and actual per-phase raw symbol information from
  an abstract successor count. No hardware-power or fixed-epsilon claim.
