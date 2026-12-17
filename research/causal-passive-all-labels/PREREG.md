# Q | prediction before any numerical/Lean run | 2026-12-13
New extension of the previously checked P4 and strictly positive P4+, not
the six-level missing package. Passive, all finite histories, deterministic
updates, error measured in absolute probability of the next A. Under a
posterior x the visible conditional probabilities are (1+2x)/8, (3−2x)/8,
1/4, 1/4 for A,B,L,H; posterior after each respectively 0,1,x/2,(1+x)/2;
x starts at 1/2. P4+ has z=1/8+3x/4 at every reachable history and the same
visible kernel there. No action, no hidden memory, no randomized rule.

## Predictions
For each positive integer q (capacity, not bits), the permanent optimum is
1/(8q) for offline whole-history recoding and also free online reports.
Equal-posterior ties with a clock: same 1/(8q) when q odd, 1/12 when q=2,
and 1/[8(q−1)] for every even q≥4. Global ties or jointly time-homogeneous
update and decoding with same-time ties cost 1/[8(q−1)] for every even q.
q=1 costs 1/8. q=2 is taken from the previous P4 result, not retested by
a table search.

An even-q≥4 lower bound should require only tying the two endpoint histories
at their midpoint, not assuming any label intervals. Test the following
finite strong form. Write m=q−1 odd, m≥3, and choose N,k positive integers
with m*k<N. At a parent time include the mesh 0..N in units 1/N, then the
two children i and N+i in units 1/(2N). Distinct parent labels are required
at index distance ≥ k, distinct child reports at index distance ≥ 2k;
reports must be functions of child labels, and both child reports are
determined by the parent label and arriving letter. The two midpoint reports
cannot agree. Proposed obstruction: the midpoint report cannot cover
any child i≤N−k; use the last parent with 0's label before i, then force
q+1 parent labels by packing the remaining gap. Mirror this and pack q
child reports plus the midpoint.

## Locked checks
* Init-only Lean 4.36.0 -t0 and leanchecker on the finite packing proof and
  equal-bin transitions, with explicit scope; separate any written steps.
* Integer or exact rational tests q=1..64: both endpoints, every P4
  transition, empty history, every history of length ≤6, free and tied
  rules. Test the even-q≥4 finite geometry at mesh powers through 2^12
  wherever a positive k exists, using k=floor((N−1)/m). Include the first
  even-q transition inconsistency of the naive equal bins and a q=2
  negative control for the proposed obstruction.
* No old 4096-table search, no change to earlier packages, no external
  calls, no publication. Numerical tests do not stand in for the theorem.
