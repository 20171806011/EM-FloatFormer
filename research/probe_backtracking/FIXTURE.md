# A certified 54-call same-budget separation

Use the ONE-batch controller of THEOREM.md at N=1024, tau=1, m=10,
q=3, T=18, internal threshold h=3/10, and chain threshold g=1/10.
There are exactly 54 actual Gaussian samples; every validation is counted.
The cache/readout/10-bit global patch-index budgets are unchanged. The
claim is uniform over the true leaf by the complete tree's symmetry.

These parameters are a FINITE certificate. Their wrong-internal-node
return probability is about 0.396668<1/2, so the uniform positive-drift
proof does not apply. No asymptotic claim is inferred from this fixture.

## Full Gaussian transition probabilities

Compress a physical state to (l,d): l is its common prefix with the true
leaf, truncated at m; d includes chain depth. At a true chain l=m but d
can exceed m. This is NOT the infinite common-prefix length used in the
asymptotic potential.

Define A=Phi(.7 sqrt3), B=Phi(-1.3 sqrt3), D=2Phi(.3 sqrt3)-1,
C=Phi(.9 sqrt3), E=Phi(-1.1 sqrt3), F=Phi(-.1 sqrt3).
The complete transitions are:

* True internal node, l=d<m: (l+1,d+1) with A, (l,d+1) with B,
  and (max(l-1,0),max(d-1,0)) with 1-A-B. Root middle means staying.
* Wrong internal node, l<d<m: (l,d-1) with D, (l,d+1) with 1-D.
  Both forward children are wrong and combine into the same compressed state.
* True leaf/chain: forward (m,d+1) with C; retreat with 1-C, to
  (m,d-1) if d>m, or (m-1,m-1) if d=m.
* Sibling wrong leaf/chain, l=m-1: forward with E, otherwise retreat.
* Other wrong leaf/chain, l<m-1: forward with F, otherwise retreat.

Every leaf/chain call uses its REAL parent node. Its signed mean is +1,
-1 or 0 in exactly those three cases. The compressed transition depends
only on (l,d), not theta or which physical node in that class was reached.
This proves lumpability and the worst-leaf interpretation. The executable
also compares the full physical-node transitions against this recursion
for 27,174 cases; those floating comparisons are additional regressions.

## Independent CDF certificate, using exact rational arithmetic

Let Q=10^15. certify_fixture.py independently computes narrower intervals
than the supplied envelopes. It uses NO floating CDF or Gaussian sampling.

1. Enclose pi by Machin's identity pi=16 atan(1/5)-4 atan(1/239), with
   64 and 16 alternating-series terms respectively and the next-term
   remainder. The identity follows from tan(2a)=5/12, tan(4a)=120/119,
   and tan(4a-b)=1 for a=atan(1/5), b=atan(1/239); the angles lie in the
   relevant first-quadrant branch. No finite decimal pi is assumed.
2. Enclose sqrt(3/(2pi)) on a 10^-70 rational grid, using integer square
   roots and exact squared endpoint checks.
3. For positive rational a<=13/10, integrate the uniformly convergent
   exponential series on [0,a] to obtain

       Phi(a sqrt3)=1/2+sqrt(3/(2pi)) *
         sum_(k>=0) (-1)^k (3/2)^k a^(2k+1)/(k!(2k+1)).

   Consecutive absolute terms have ratio
   (3/2)a^2(2k+1)/((k+1)(2k+3)) <=a^2/2<=169/200<1.
   Thus 96 terms and the next term bound the remainder. The rational
   ratio inequality is checked in Lean. Negative arguments use exact
   reflection. All subsequent enclosure operations are Fraction/integer
   operations; square-root enclosure uses squared comparisons, not floats.

The resulting integer endpoints (lower, upper), divided by Q, are:

| Probability | Independent interval | Supplied enclosing interval used in Lean DP |
|---|---:|---:|
| A | [887327153149166,887327153149167] | [887327153125247,887327153181302] |
| B | [12171691826870,12171691826871] | [12171691786396,12171691856996] |
| D | [396668227708133,396668227708134] | [396668227683636,396668227741044] |
| C | [940483550771496,940483550771497] | [940483550744294,940483550808042] |
| E | [28373408244690,28373408244691] | [28373408205561,28373408273816] |
| F | [431245115067960,431245115067961] | [431245115062256,431245115072207] |

The full rational pi/square-root endpoints and algorithm parameters are
saved in fixture-certificate.json. Machin's identity, termwise integration
and the alternating-series enclosure specialization are complete written
steps, NOT end-to-end Lean theorems. No floating agreement is substituted
for these analytic justifications.

## Lower-mass recursion and result

Start with b_0(0,0)=Q. For EACH outgoing compressed edge use its lower
integer probability L_e; complement probabilities use Q minus the upper
endpoint(s). Add floor(b_t(state)*L_e/Q) to the destination. The edge is
rounded DOWN before summing, including when destinations coincide.
Every row's lower probabilities sum to <=Q. By induction, b_t(state)/Q
is at most its actual full-Gaussian probability. The floor/product
inequality is checked in Lean. There is no periodic wrapping, omitted
noise tail or renormalization of lost mass.

Using the supplied enclosing intervals gives EXACTLY

    sum_(d>=10) b_18(10,d) = 908161559008548.

The narrower independently generated intervals give 908161560479424;
we report the more conservative supplied-envelope value. The resulting
uniform expected one-hot patch loss is at most

    2(1-908161559008548/10^15)
      =22959610247863/125000000000000
      =0.183676881982904 <0.183677.                   (F1)

The inherited all-preselected theorem, applied with K=54, gives

    1-(2*54+1)/1024 =915/1024=0.8935546875.           (F2)

The preselected lower is a UNIFORM-PRIOR average over mechanisms, and
therefore also a worst-mechanism lower. It does not assert that every
individual mechanism has that loss under every policy.
Both sides have the same physical-call budget. The preselected converse
allows arbitrary real weights, so does not gain an unfair storage
restriction. The adaptive patch stores the same 10-bit leaf index. The
new Lean scalar comparison checks (F1)-(F2); full protocol/CDF lifting is
explicitly the written assembly above.

Monte Carlo is separate. The fixed published seed produced 394 wrong
patches in 4,000 trials, loss mean 0.197, about 1.4 standard errors above
the certified expectation upper. A finite sample mean may exceed an
expectation bound; this is not hidden or substituted for the certificate.
There were 53 recoveries after a wrong first leaf. The proof and exact
lower-mass arithmetic, rather than the sampled mean, establish (F1).
