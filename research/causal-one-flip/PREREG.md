# One-flip passive prediction | local content lock | 13 Dec 2026

Before numerical searches or theorem compilation, fix d=2^r, r≥3, alphabet
{0,...,d−1}. Both targets from the same process must satisfy a worst-case
accuracy bound on every finite word (including empty), after writing but
without the input symbol, uncounted history, outputs, or any other receipt
at readout. Initially X=Y=0. At the next step 0,1 have probabilities
1/d plus X/(8d²),Y/(8d²) respectively; 2,3 have 1/d minus the same two
offsets; all other symbols have probability 1/d. Here X,Y are integers
0..4d−1. Predict either probability 0 or probability 1, separately.

On odd arrivals replace X mod 4 by the new symbol mod 4; on even arrivals
replace X div 4 by the new symbol. Y XORs a direction g(j), with j the
symbol mod 4 on odd arrivals or the full symbol on even arrivals.
Directions g(0..3)=0,1,2,4; for j≥4 use 8*(j div 2−1)+7*(j mod 2).
The task, clock and program are fixed exogenously. No randomization in
the primary theorem. Width b bits; each observation can change at most
one bit in either direction. Aliased codes, arbitrary usable subsets,
clock-indexed assignments and arbitrary finite control logic permitted,
but any retained private state is in the b bits.

Predictions to test:
* At exact accuracy and for every e<1/(16d²) both abstract minima are
  4d labels (r+2 unconstrained bits), with all labels attainable together
  by time 5. Both have alternating one-step fan-out 4 and d.
* Minimum physical widths X=d+2 and Y=d−1. Four first moves followed
  by d distinct indexed second moves per row give 4d outcomes for X.
  Distinct outcomes cannot use two toggles in swapped order or more
  than one double toggle. Expect the union size 4b−5 (b≥3), enough
  to force the bound even under arbitrary aliasing. Two syndrome banks
  attain it. Y uses one bank and will have 4d−9 distinct targets over
  the same two arrivals. This nine is only a count in this construction.
* Independently test r=3..8, exact mass and witness arithmetic, all
  one- and two-step directions, the lower certificate, and reachable
  finite states on feasible small cubes. Include controls for topological
  overlap vs crude radius-two volume, relabeling and lost observation
  access. Explicitly distinguish core Lean checks from written steps.
* No real hardware or energetic claim, no optimization of average
  switching. No accounts, uploads or training. Survey prior work; no
  blanket priority claim. No changes to earlier research packages.
