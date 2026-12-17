# A precise boundary before returning to continuous queries

The new result is about a FIXED finite set. It does not establish a
query-uniform code for every real t in[0,1]. Even the strong projection-gap
criterion used by this construction cannot transfer unchanged.

Let a scalar pattern contain x>y, d=x-y. Its Cartesian pair pattern contains
(x,x) and(y,y). Their target difference at query t is(1-t)d. For any
0<lo<hi<=d, set v=(lo+hi)/2 and t=1-v/d. Then t is in[0,1], and

    lo<|(1-t)d|<hi.

If lo<d<hi, query0 already gives such a difference. Thus a scalar Cartesian
pattern that, for EVERY real t, requires every pair of projected targets
to differ by at most lo or by at least hi must have diameter at most lo.
The two quantified statements are actually checked in Uniformity.lean.
With lo=O(r),hi=Omega(H), this blocks directly reusing the large shared
scalar patterns with the same uniform guard over the entire continuum.

This is ONLY a counterexample to a sufficient guard. It is NOT a risk
lower bound, does not show that an optimal decoder fails, and does not
account for a complete encoder's measurable assignment of source states
to translates. A pair of candidate points may not coexist with positive
conditional mass in a used cell. Message-dependent patterns, feasible
subsets, different actions and readers using likelihood are not ruled out.
The next task must address those distinctions explicitly.
