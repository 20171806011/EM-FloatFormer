# Switching-rate addendum

This prediction arose **after** the base algebra, its first 59 Lean statements and the $N=8,9$ alternating-cut CPU construction, and **before** the independent rate-specific checks. No pre-discovery forecast claim.

Same protocol and TV as [the original contract](CONTRACT.md). $k$ is any single positive integer chosen after the write. No joint vector of simultaneous or repeated tests. Count the essential switches of the deterministic writer along $t=|X|$ in each fixed $(j,q)$, in the worst row. No finite-word cost for specifying cuts, evaluating them, or representing real constants is charged.

Prediction in HC, $M=K=3,L=4,\gamma=3/4$: preserving *exactly* the optimal analog risk $33/140$ while approximating some common hard-sign stochastic writer within uniform TV tolerance $\epsilon$ costs $\Theta(\log^2(1/\epsilon))$ switches. With $n\ge1$ the construction uses at most $n(n+10)+2$ switches at TV $\le2^{-n}$. Conversely, with $R$ switches, let $s=\lceil\sqrt{R+1}\rceil$. Then $\epsilon\ge2^{-27s-1}$, including any choice of the benchmark conditional on row and sign. Use dyadic shrinking bins for the upper bound; for the converse use powers $64^j$, $0\le j<s$, disjoint shells $[1/16,15/16]$ in the powered coordinate, local sign polynomial, weight $[x(1-x)]^{4s}$, and the strictly interior mixing weight forced by the optimal-risk panel. The constants are deliberately loose. The upper count is for this family of polynomial tilts and tests, not a generic statement about all continuous experiments.

