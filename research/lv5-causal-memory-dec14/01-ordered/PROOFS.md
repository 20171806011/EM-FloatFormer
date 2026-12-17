# Coordinating nonunique noisy feedback actions under finite tags

Private research follow-up. These results optimize choices among acceptable modes; they do not assume an arbitrarily prescribed policy has already been selected.

## 1. Exact ordered selection

An old context $x$ is observed before the probes, then retained only as one of $M$ names. After first receipt $z\in\{0,1\}$, an intermediate label selects a physical command $(z,b_z)$ from a fixed shared library. For each route, modes live on a known finite ordered grid; the permitted modes $I_z(x)=[\ell_z(x),u_z(x)]\cap\mathrm{grid}_z$ have nondecreasing endpoints in context order. Empty intervals make the desired guarantee infeasible. A library can provide a subset of grid modes. A label action is fixed once, not interpreted again using unretained context.

An old name chooses a paired row $b=(b_0,b_1)$. An acceptable table assigns each context a row in $I_0(x)\times I_1(x)$. Old memory counts distinct rows. Intermediate resources count distinct physical commands, one count $K_z$ per route. The necessity of these constraints despite arbitrary label aliases, and their attainability, are justified by the noisy read model below.

**Normalization, matching lower and constructive upper.** Every valid table has a coordinatewise nondecreasing table using no more old names and no new modes in either route. Neither contiguous context encoding nor monotone mode assignment is an extra restriction on the optimum.

1. Contexts with the same endpoint pattern can be reduced to one. With a finite grid, the ordered sequence of nonempty patterns is finite; each endpoint rank advances only finitely many times. For a computational result these patterns, or computable finite cutpoints, are part of the input. No effectiveness is asserted for arbitrary real black boxes.
2. Each paired row accepts a contiguous interval of contexts because each upper bound is inherited from the earlier context and each lower bound from the later one. Sort the used rows by their rightmost covered context, with a fixed tie break. At each context choose the highest ranked row whose left end is not after that context. Some original row covers the context, so the chosen row's right end cannot fall short. Its rank never decreases; no row type or command has been added.
3. In each route column replace the mode at a reached row rank by the maximum of its existing modes on reached ranks up through that rank. This uses an existing mode and is constant on each row fiber. The lower bound is preserved because the value only increases. Any earlier reached row had its mode below the earlier upper bound, hence also below the present upper bound. Thus the upper bound is preserved as well.

**Exact finite algorithm.** At context $i$ create one vertex for each allowed pair $b$. Connect consecutive layers only when neither coordinate decreases. Charge one new old name when the pair changes and one intermediate name in each changed coordinate. The first vertex charges $(1,1,1)$. In a nondecreasing table, changes plus the initial occurrence count exactly the distinct rows and modes. Thus the Pareto optimum over these paths is the optimum over all deterministic tables. For fixed caps $K_0,K_1$, a dynamic program keeps the least old count at every current pair and vector of intermediate counts. With $N$ patterns and at most $S$ pairs per layer, at most $O(NS^2(K_0+1)(K_1+1))$ transitions suffice directly; back-pointers recover one table. If there is only a total command cap, track the sum or try all available splits. With a fixed installed subset, delete unavailable values. The input contexts do not require any continuous register inside the controller after initial encoding.

This is not independent interval stabbing: increments of **paired rows** couple the individual choices. The assumption has content: forced modes $0,1,0$ in one column and a constant other column do not admit monotone normalization on that order. If there are arbitrarily many simultaneous receipt columns the product of grids can grow, so the two-column complexity is not a dimension-free result.

## 2. Strictly noisy physical witness, with a common late-query benchmark

The old context is known to the encoder until it writes one finite old name. Four fresh independent fair bits $U,W,V_0,V_1$ are hidden from it. The first probe returns $z$, a binary symmetric channel read of $U$ with error $1/4$. A finite intermediate label then chooses $(r,b)$. **One** second probe returns the pair $(y,w)$, with channels independent given inputs:
- $w$ guesses $W$ with probability $1/2+\mathbf1_{r=U}/4$.
- When $r=z$, $y$ guesses $V_z$ with probability $3/4-c_z(x,b)$, where $0\le c_z\le1/8$. Otherwise $y$ is an independent fair bit.
The plant retains the generated first receipt for routing; no controller is given it after erasing its tag. After the second read, only the finite terminal name remains; then the query asks $U,W,V_0,$ or $V_1$. Loss is binary Hamming (equivalently binary squared error). Risk is per context and per late query, averaged over hidden bits and read noise.

If a zero-cost mode exists at every context in both branches, the full-history reference knows $x$, uses the identical two probes, selects $r=z$ with any such mode and saves $z,y,w$. For each late query it reports its noisy copy if present and otherwise guesses. Risks $(1/4,5/16,3/8,3/8)$ are simultaneously attained. Choosing a different route does not help the other V task, so this is the common query-independent Bayes-optimal experiment. The raw triples $(z,y,w)$ are uniformly distributed under any selected table, since all four hidden bits are fair and channel outputs are symmetric. Conditional on each triple, the best U answer is $z$ with probability $3/4$; best W answer is $w$ with probability $11/16$ or $9/16$ according as $r=z$ or not; best $V_s$ success is $3/4-c_s$ when $s=r=z$, otherwise $1/2$. This follows by summing the other fair hidden bits; in particular $y,w$ cannot improve the posterior of $U$.

At excess $0\le e<3/64$, a wrong route on one value of $z$ loses at least $1/16$ in W even with the best decoder. Correct routing makes the unavoidable branch $V_z$ loss $c_z(x,b)/2$, hence the mode constraint is exact. Incorrect U or W decoding in one of the eight equally likely triples costs respectively $1/16$ or $3/64$; incorrect active V decoding costs at least $3/64$. Thus all triples must be distinguished despite the late queries. Eight terminal labels suffice, using one default answer on the uninformative V query. The strict terminal cutoff is sharp: at reference actions, merge the two w values for one fixed $(z,y)$, report the fixed w in this pair, and only W changes, by exactly $3/64$; seven terminal tags then suffice given ample other resources.

Define a continuously moving band $J_z(x)=[L_z(x),U_z(x)]$ with nondecreasing Lipschitz endpoints and choose
$
c_z(x,b)=\min\{1/8,\kappa\,\mathrm{dist}(b,J_z(x))\},\qquad\kappa>0.
$
Emissions remain strictly noisy and are Lipschitz in context; no analyticity is claimed. In the specified tolerance range $c_z/2\le e$ is exactly membership in the grid interval expanded by $2e/\kappa$. The endpoint pattern stays monotone. Therefore the ordered algorithm computes the optimal resource frontier of the physical experiment, not just of a chosen response tree. At least two distinct routes are indispensable; preselecting the second action misses a noisy cue.

## 3. Six contexts: tie choices change exact budgets

Use the grid $\{0,1,2\}$, $\kappa=1/8$, and sampled bands:

| context | route 0 | route 1 |
|---|---|---|
| 1 | [0,0] | [0,0] |
| 2 | [0,0] | [0,1] |
| 3 | [1,1] | [0,1] |
| 4 | [1,1] | [1,2] |
| 5 | [2,2] | [1,2] |
| 6 | [2,2] | [2,2] |

Any grid mode outside a sampled band differs by at least one, so these are exactly the acceptable actions there for every $0\le e<3/64$. Route 0 forces three old names and three modes. Route 1 has to use modes 0 and 2 somewhere. Using only these forces a cut between contexts 3 and 4, *inside* route 0's middle cell, so $K_1=2$ forces $M\ge4$. At $M=3$, contexts 3 and 4 must instead both use route-1 mode 1. Both bounds are attained:
- route-1 table $(0,0,1,1,2,2)$ gives $(M,K_0,K_1,L)=(3,3,3,8)$;
- route-1 table $(0,0,0,2,2,2)$ gives $(4,3,2,8)$.

These are the exact Pareto corners. The unrestricted-history reference can attain its same risks even with the command values installed by either corner: its modes always lie inside the corresponding band. In general the reference is defined over the common physical mode catalogue, not a silently changed reference reoptimized per insufficient label budget. Always taking the lowest acceptable action instead uses **five** old names at the same $K=6$ as the three-name optimum, without changing any query risk. Minimizing each branch's installed mode count separately fixes $K_1=2$ and cannot reach the smallest possible $M$.

This is also the exact continuous frontier on $[1,6]$. Between adjacent nodes raise the upper band endpoint linearly in the first half, then raise the lower endpoint in the second half. The left endpoint's entire band remains valid across the first half, and the right endpoint's across the second. Thus any optimal sampled table extends by choosing the nearer node without adding modes or names. The sampled lower bounds still apply. There is always a zero-cost grid mode.

## 4. Arbitrary finite episodes, one end-of-horizon question

Repeat any finite number $T$ of these ordered two-read episodes with independent fresh hidden targets and noisy beacons. Before each episode an exogenous context/calibration is presented to the encoder; it does not reveal a target or give an extra read of one. After every episode only a finite tag survives. No query is revealed until the end, when it can choose **any episode and any of its four targets**. The comparison reference follows the same probes, sees the same contexts, and retains the earlier read evidence. Every episode contains a genuinely useful adaptive decision.

For exact zero excess, the episode-wise correct routes, zero-cost modes, and canonical forced answer patterns are necessary: conditional on a complete earlier transcript, later raw observations use fresh physical targets and controls that are functions of observed history. They give no additional Bayes information about earlier targets. This also gives a sufficiently small positive-margin version for finite rows with a positive minimum violation; for the six-node lower bound one can require $e<8^{-T}/8$. Each received transcript at fixed context sequence has mass $8^{-T}$; a wrong route or a bad mode at a six-node context costs at least $1/8$ on each violating trajectory in a suitable query, and a wrong canonical late answer costs at least $3/8$ after routes/modes are correct. Correct calibrated tables attain zero excess on the full continuum. This does not assert a uniform positive tolerance for all growing $T$, nor exact toleranced windows under arbitrary cross-episode dependence.

At episode $t$ there are $B=8^{t-1}$ possible previous required evidence records (earlier triples $(z,y,w)$). Two distinct records cannot share a label at a present stage: supply the same continuation of calibration values and readouts (full support), then a query on an earlier episode requires different answers. The exact end-of-episode label count is $8^t$.

The joint hard old/action capacity region at episode $t$ is the **$B$-fold integer Minkowski sum** of the upward-closed single-episode feasible region:
- Lower: choose one concrete past path per previous required record, under any fixed calibration sequence up to now. All current contexts and receipts are possible after this path. Restricting a successful controller to this representative gives one valid local table. Its used old and intermediate labels cannot be shared between different earlier records by the identical-continuation argument. Sum these local requirements. The premise did not give the controller separate per-record tables in advance.
- Upper: for each earlier record choose an affordable local table, keep the record plus its local label, and after the second read append its new triple. This yields one shared controller and no early query information. If the library fixes multiplicities per physical command rather than total capacity per route, the summed resource coordinate is the incidence of **each command**, allowing distinct copies for different earlier records.

For the six-context family this has a succinct Pareto formula:
$
(M,K_0,K_1)=(4B-j,\ 3B,\ 2B+j),\qquad j=0,\ldots,B
$
and terminal capacity $8B$. Equivalently $M\ge3B,\ K_0\ge3B,\ K_1\ge2B,\ M+K_1\ge6B$. The physical library needs $B$ copies of each route-0 command and route-1 modes 0 and 2, and $j$ copies of route-1 mode 1. Choose the first $j$ earlier records in lexicographic order to use the three-row profile and the rest to use the four-row profile. No exponential policy search is needed even when $T$ is variable. At episode 2, $B=8$, $(28,24,20)$ is feasible by four of each local profile. Reusing either single profile on **every** earlier record fails. The result is valid at any finite number of complete episodes. To get an odd number of reads, one may append a final fresh-bit probe whose success is $3/4$ if its route equals the previous received y and $5/8$ otherwise, then append this observed bit for the late query. Exact routing is forced by that bit's loss, the old evidence count is unchanged before this last probe, and the terminal label count doubles.

## 5. What to change in an experiment

Measure and check the ordered, receipt-specific admissible calibration windows, then budget **paired** context rows and shared commands jointly. The prediction for the six-context design is specific: five commands force a fourth old row at the middle cut; assigning a sixth command to route 1 / mode 1 removes that row, while adding an irrelevant or duplicate command does not. Under repeated late recall the mixed-count criterion, not a single preferred tie convention, decides capacity. If independent measurements supply certified monotone inner and outer windows, use the same path algorithm twice for sufficient and necessary resource bounds; where they differ, validate the actual calibration boundary instead of spinning longer on a fixed policy. The proof does not infer those confidence sets from arbitrary data.

Reusable structure: common ordered windows; interval cover normal form; prefix-max remapping with no new commands; controller-layer resource increments; and per-evidence sum only when that earlier evidence is separately late-addressable and future physical probes reset. This is not a general optimizer for nonmonotone or action-dependent future hypotheses, or arbitrary coupled nonunique multistage channels. The arbitrary-horizon result has the explicit independent-episode condition. There is no claim about hardware, computational resources of raw acquisition, or scientific priority.

Lean checks the ordered interval/prefix-maximum remapping, distinct-vs-run counts, capped-distance band equivalence, conditional loss margins, finite local Pareto corners, and repeated integer budget inequalities. Full probability factorization, dynamic-program complexity and optimality, continuous bridge construction and the repeated evidence split are written; finite exact CPU verifies the documented instances and controller counts. No GPU runs, purchases or external calls.
