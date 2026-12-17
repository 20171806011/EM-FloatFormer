# Exact highest-node decomposition for arbitrary endpoints

Fix a line of n toggleable nodes with r other pebbles permanently held throughout this subproblem. A configuration is a subset of the n nodes. A move may toggle j if j=1 or j−1 is present. Peak occupancy, including the r held pebbles, cannot exceed M. For a move whose smaller endpoint occupancy is k (including r), energy with duration t>0 is 1/t+(k+1/2)t. Start and end subsets are arbitrary. Early completion is permitted, with no post-completion charge. A subproblem needs no time or energy if it starts and ends at the same legal state.

## Normal form

Call the highest node H. Lower moves are independent of its presence. In a walk, select two successive flips of H that enclose an **on** segment with H off immediately before the first flip and immediately after the second. Remove both flips and execute its lower moves with H absent. Their prerequisites are unchanged, occupancy decreases by one, the cap holds, and they may keep their original durations. The deleted flips had strictly positive costs. The shortened walk has no greater total time and strictly smaller energy. For a priced objective E+pT with p≥0 the same operation strictly improves it. This proof also applies to a discrete duration grid and to positive nondecreasing scalar edge costs in the smaller endpoint occupancy.

In a 00 walk (H absent at both ends), eliminate every on segment. In a 01 walk only the final on segment can remain; its insertion may precede further lower moves. A 10 walk reverses this description. In an 11 walk, any two off segments separated by an on segment can be merged by eliminating that intervening on segment. Consequently 11 has either no off interval or exactly one. This reasoning retains every optimum, not just a restricted recursively constructed path family. It relies on a chain whose highest node has no descendants among the movable nodes, retention monotone under deleting that node, and a budget given by an upper bound on elapsed time.

## Recurrence

Write a,b for the lower (n−1)-node masks. Let L be the arbitrary-endpoint cost function on n−1 nodes with r held pebbles and H the corresponding function with r+1 held. Here H denotes a cost matrix; the top bit in subscripts records the highest node. A portal z is a lower mask containing node n−1 (no prerequisite for n=1) with r+|z|+1 ≤ M. Its flip costs w(z). Let ⊕ denote minimum, ⊗ serial composition, and define

```
cross(X,Y)[a,b] = min over portals z of X[a,z] ⊗ w(z) ⊗ Y[z,b].
F00 = L
F01 = cross(L,H)
F10 = transpose(F01)
F11 = H ⊕ cross(F10,H)
```

The 11 excursion term expands as a minimum over z,y of H[a,z] ⊗ w(z) ⊗ L[z,y] ⊗ w(y) ⊗ H[y,b]. Symmetry follows because toggles, retention costs, and their time budgets are reversible on this model. A walk in normal form splits at its surviving flips into exactly these pieces. Conversely concatenating legal pieces at their common portal realizes the required endpoints with peak at most M. These two implications give equality. The minimum of an empty set is +∞. At n=0 the empty-to-empty cost is zero if r≤M, and +∞ otherwise. A forbidden endpoint also has value +∞.

* **Fixed time price p≥0.** Eliminate each duration independently. Then w(z)=2√(r+|z|+1/2+p) and ⊗ is addition. The recurrence is an exact arbitrary-endpoint priced distance, including cases where switching off the highest node is useful.
* **Finite hard deadline D≥0.** Every entry is now a function of its allowed budget. Use infimal convolution, (f⊗g)(D)=inf over u,v≥0 with u+v≤D of f(u)+g(v), and pointwise minimum. The portal edge curve is w(z;d)=inf over 0<t≤d of 1/t+(r+|z|+1/2)t. For d>0 this is evaluated at t=min(d,1/√(r+|z|+1/2)); w(z;0)=+∞. For D=0 a valid identical-endpoint walk has value zero, all other cases +∞. The zero-leg identity function is zero for every nonnegative allowed budget. Budget splitting and concatenating exactly establish the recurrence for the hard deadline without interchanging path minimization and a common time-price optimization.
* **Attainment on continuous finite budgets.** Positive-cost cycles can be removed between repeated full states, so it suffices to compare finitely many simple paths. On a nonempty fixed path with energy bounded by a finite incumbent U, each duration satisfies 1/U ≤ t ≤ D. The resulting set with total time ≤D is compact and the objective is continuous there. Thus finite optima are attained. The convolution formulation needs no assumed closed-form finite encoding of all intermediate continuous value functions.

For the scalar recurrence, direct portal loops and memoization over (remaining length, held count) take O(8ⁿ) arithmetic operations and O(4ⁿ) scalar entries for a single root. At depth n−ℓ there are at most n−ℓ+1 different held counts, and a length-ℓ portal product costs O(8^ℓ). For a grid of B positive ticks, a budget convolution can be tabulated in O(B²); storage per entry is O(B). This procedure still has exponential state size.

## Independent finite checks

Run `python3 -B layer/check.py` from the phase-2 project root. It uses Python 3.10+ standard library only.

* For n=1,…,5, held r=0,1 and every M from 0 through n+r, compare every ordered endpoint pair against Dijkstra's algorithm on the entire legal graph. Two prices are checked, 0 and 3/2, using integer weights floor(10⁶·2√(k+1/2+p)). The normal form applies directly to these positive monotone integer kernels. These 33,672 comparisons verify finite cases of the discrete scalar recurrence. The underlying irrational scalar formula and general-n recurrence are proved above.
* On the same masks and caps, compare every ordered endpoint value at budgets 0,…,8 half-time units. The exact cost for an i-tick step is 2/i+(2k+1)i/4. Multiply by 4·lcm(1,…,8) to get integers. The baseline dynamic program considers every final edge, every positive allowed duration and all possible prior states on the full graph. Its budget carry-forward permits unused time. The layered implementation independently uses the portal recurrence and budget convolution. All 151,524 entries agree, including unreachable endpoints.
* **Strict 11 excursion.** At n=5, r=0, M=4, go from {4,5} to {1,3,4,5} with D=4. Toggling (5,1,2,3,2,5) at durations (1,1,1/2,1/2,1/2,1/2) uses 39/2 energy. It first removes node 5 and reinserts it on the final step. The exact grid optima are 39/2 unrestricted and 59/2 if node 5 remains on. Even allowing arbitrary real durations, the always-on lower-dimensional graph has zero-price energy **at least 29.353876**, as certified by the downward-rounded integer Dijkstra distance. The displayed real-feasible walk costs 19.5, so every continuous-time optimum must include a temporary removal. This last comparison proves a continuous-time structural claim without equating a grid optimum to the continuous optimum.

The CPU comparisons exercise the finite graph implementation and exact discrete time model. The normal-form, concatenation, and real-budget proofs above supply the mathematical bridge beyond the checks. No kernel proof of this entire unrestricted recurrence is claimed.
