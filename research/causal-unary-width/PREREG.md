# Freeze: exact unary one-write width

Local theorem check, no data collection or fit. A total deterministic
homogeneous controller starts at zero, reads one identical letter per tick,
and reports at empty input and after every letter. Output equality is
literal, including for repeated symbols. No clock or remembered extra input.
One physical transition can stay put or flip one bit. Arbitrary state aliases
and combinational logic are permitted.

For minimal eventual transient t and least positive eventual output period p,
predict unconstrained capacity t+p and one-write capacity t+r where
r=1 for p=1, r=p for even p, r=2p for odd p>1. A capacity is the needed
number of register words before rounding to the next power of two.
Predict one whole extra bit for (t,p)=(0,3), but none for (2,3).
No uniqueness or priority claim about the cube embedding.

Checks fixed before running:
* Enumerate all physical one-write deterministic transition tables on cubes
  b=0,1,2,3, from zero; catalogue physical tail/cycle shapes, then for each
  shape test every binary output assignment on visited vertices exactly
  once. Compare both directions against capacity; do not presume the
  physical lasso is the minimal output lasso.
* Generate a cube order for every b=0,...,9 and every admissible r up to
  2^b (1 or positive even). Check distinctness, adjacency, closure, and
  reverse-prefix tail attachments for every t in range. Include r=2 as
  two directed traversals of one edge, not a simple undirected 2-cycle.
* Preserve negative examples about repeated output letters and a self-loop
  on a nonconstant periodic demand. Distinguish real output recurrence
  from agreement of isolated symbols.
* Attempt end-to-end kernel proof using the pinned no-clock interface.
  Explicitly distinguish the actual scope checked in Lean from written
  interpretation, citations and CPU checks. No empirical or RF claims.
