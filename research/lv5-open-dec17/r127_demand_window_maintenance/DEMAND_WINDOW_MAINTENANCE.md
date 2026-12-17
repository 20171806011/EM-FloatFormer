# R127｜实际只读一项，仍可能要维护整个候选组
## Interface
Start an epoch with n arbitrary independent-address payload symbols present in
volatile registers. Before the new epoch's demand hint, choose k named items
that also have resident, always-available durable copies. Only these directly
stored copies are free of volatility; no free coded backing information,
payload-bearing controller, or slot sharing. The external matched source can
supply a named original only by a paid restore, including one local write.
Resident-copy initialization and ordinary output reads are separate charges.
After each fresh post-load hazard, each non-durable item is independently
erased with probability p, fixed and known. This is one repair window: no new
erasure between an inspection, restore and the service deadline.

A public hint G (chosen before hazards) gives the set of eligible addresses.
After all actions, a uniform d-subset of G is demanded, independent of the
hazards and action transcript conditional on G. The scorer accepts only when all
requested items are actually available, without guesses. A status inspection
yields one validity bit, no payload. B restores and S inspections are hard
per-window upper limits, with arbitrary causal interleaving, private coins and
free knowledge of the installed choices; any physical controller storing names
or counts has its own additional ledger. G is not encoded in the payload.

## Exact optimum
Write m=|G|, v=|G intersect durable|, N=m−v, s=min(S,N), and X~Bin(s,p).
Given X=x define a=min(N−s,(B−x)_+) and let Y~Bin(N−s−a,p). The best
success probability for a fixed G and durable placement is
    E [ binom(m−U,d) / binom(m,d) ],
    U=(X−B)_+ + Y.
The binomial coefficient is zero if fewer than d items are available.
For d=1, failure is exactly E[U]/m. This is a closed formula, not just a
recursion; restore demand is contingent on the observed count.

Proof. Outsiders and intact durable items cannot improve service. Restoring
twice to the same address does not help; inspections of a previously restored
or previously inspected slot are already known. Suspend every physical write
until after all inspections, while simulating its known status in the controller;
this preserves the lawful transcript (no second hazard) and the eventual valid
set. At any still uninspected susceptible address, original erasure is an
independent Bernoulli(p), even when the address was chosen by prior flags and
private coins. Thus the first s flags can be elicited without loss: pad any
stopping policy with unused truthful inspections and ignore them if desired.
Condition on the measured flags. Every still uninspected address is
exchangeable and has independent loss. Repair a known bad address before
spending a repair on an unknown one: if an otherwise selected repair to an
unknown is swapped to the known bad, the joint missing count is no larger under
the coupling that uses the same original unknown outcome. Repairing a known
good is useless. Consequently restore min(B,x) known bads, then up to a
uninspected addresses. The chosen remaining conditionally iid flags give the
law above. A uniformly requested d-subset avoids U bad addresses with exactly
the hypergeometric ratio, monotone decreasing in U, proving optimality. This
does not apply when the demand is guessed from the hazard or when the source
returns current rather than original payload.

## Group coverage and occupancy
Suppose k durable copies are assigned ex ante to a fixed public layout, and an
adversary selects one of g disjoint groups of size m, announces it before
repair, then the fixed within-group uniform demand rule is used. The best
worst-group optimum is the formula with v=floor(k/g) (0≤k≤gm). Pigeonhole
forces some group with at most this many; balanced placement attains it because
one extra durable item cannot harm (simulate any old policy with its virtual
erasure/status and skip its now unnecessary restores). For arbitrary overlapping
groups of equal size the same argument reduces minimax design to
max_{|D|≤k} min_G |D∩G|; unequal sizes or nonuniform demand need not reduce
to one intersection count. Hidden random durable relocation before an
adversary selects G is a different contract; no such benefit is claimed.
If the set of eligible addresses is announced before durable placement, those
copies can be concentrated into that set; if the exact d requested identities
are announced before repair, d blind restores suffice with no inspections
(durable copies can reduce that count). If no hint is supplied use G=all n,
even when only one eventual item is requested.

Fresh distinct payload epochs do not carry rescued symbols for reuse. Keeping
k durable slots installed for T equal-length unit epochs occupies kT
durable-symbol-epochs (time-integrated residency), even if few are queried;
preloading and static routing are not free operations. This is not electrical
energy and no claim about real I/Q or hardware follows. To use a group-local
implementation, a public group label selects a fixed local layout, per-window
flags/addresses can cost scratch; charging those does not weaken the lower
bounds, but the formula does not claim finite-width optimality.

## Sharp regime beyond one register
The formula implies, for a single late item,
    error ≥ p (m−v−s−B)_+ / m,
because at least (N−s−B)_+ completely unchecked slots remain. Thus for
0<ε<p and fixed worst-group size, a necessary action quota is
    S+B ≥ [m(1−ε/p)−v]_+.
No adaptive targeting or probability averaging inside the group can evade that
scope term. In the energy-proxy regime p small, a commitment B=O(p m) and
error ε=o(p) requires nearly m−v inspections unless a comparable part of the
group is held durable. This requirement arises even for one actual read.
The order is attainable with S=N: for pN growing, B about pN plus its
standard-deviation tail gives high probability that *every* item can be served
(Chebyshev for fixed δ suffices with excess sqrt(pN/δ)). More precisely, when
S=N, regardless of d≥1, the optimum is obtained by repairing real erasures,
and for demand d=m the full-group success is exactly Pr[Bin(N,p)≤B]. For example take
v=0, p=m^−1/2, and fixed desired ratio ε/p; use B=ceil(2sqrt(m)) for sufficiently
large m. A Chernoff bound on Bin(m,m^−1/2) yields failure exp(−Ω(sqrt(m))),
strictly below ε; S=m meets the near-linear order while refresh is sublinear.
If choosing smaller named groups g with distinct exogenous hints, replace m=n/g
and v=floor(k/g). This gain is paid early demand information, not the observed
demand being sparse by itself.

Different protocols can have identical final service accuracy on a late labelled
success panel while carrying different kT occupancy, S status reads and B
refresh calls. The test must separately meter those ledgers and the exact time
at which the hint is released; otherwise it cannot attribute maintenance or
measure actual joules. The iid hazard law is explicit and inherited from no
device; burst-dependent or within-window secondary failures break the proof.
