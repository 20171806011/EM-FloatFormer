# R101 — Equal diagnostic signals, unequal intervention reachability

## A single-use structural model

The initial declared scene has m≥2 cyclic banks. Exactly one bank J is occupied with a Q-ary word V; empty is a distinct symbol, not a possible word value. The early encoder sees the occupied bank and word, then seals one of K labels. No fresh scene read, pre-action rewind, reset or uncharged payload cache is available after that cut. One diagnostic call is mandatory: it reports an independent latent offset Θ, which is also required in the delayed answer. Its support S is nonempty. The agent chooses the diagnostic control a∈Z_m **from its archived label before seeing Θ**. In both interfaces the return is exactly the same Θ for every action and every source. The reversible interface leaves the scene unchanged; the destructive interface changes the scene by erasing bank a+Θ, marking that bank as inaccessible. After this call, the decoder gets m paid scene tickets, including the explicitly marked blank if erased, and must return V and Θ. The decoder can reconstruct the address a from the label, so no hidden action transcript is assumed. Giving the entire remaining scene is the same strong read allowance in both models. No return or discarded pre-action copy of the erased value is supplied.

This is a controlled counterfactual difference, not merely a changed noise law: even the **family** of input-to-diagnostic-return laws is exactly identical under every control. What differs is the set of facts that can subsequently be inspected from the common source. Background distinction: [Pearl, Causal inference in statistics: An overview](https://doi.org/10.1214/09-SS057). The circular map is a synthetic intervention model, not a proposal to configure RF or physical hardware.

## Exact strict-zero archive: choosing an intervention is part of encoding

For each a, its safe banks are the complement of a+S. Let τ be the smallest number of safe sets whose union is all banks (infinity if impossible). The destructive optimal alphabet is
```
                         K* = min(Q, τ).
```
The reversible interface always needs only one label, with fixed diagnostic control. The destructive interface with a fixed a needs Q labels: choose any θ supported and the scene with J=a+θ; the erased word can range over all Q values. Likewise with label-dependent actions <Q labels can succeed only if every J is safe for at least one label. Otherwise, at that J each label's action has a supported offset causing complete erasure. Conditional on this label and that offset the post-scene is fixed and gets at most one V right, so fewer than Q fail. If the safe sets cover, encode an action protecting J and leave V unread until after the intervention; otherwise Q labels storing V suffice. Finite independent randomization does not improve all-case zero error: fix a tape successful for the finite case/model intersection. An action chosen separately from the label with free access to J would change the model.

With S=Z_m minus {0}, safe sets are single banks, so K*=min(Q,m). Taking Q=2^n and polynomial m (e.g. n≥2 and m=n) gives exact sizes: zero reversible bits; log₂ m rounded up for destructive label-adaptive control; n bits for destructive fixed control. If S has full support, K*=Q and adaptivity alone never certifies safe preservation. The effect is already present even with arbitrarily powerful decoding, not an artifact of limited computational depth.

## Sharp word-error law, including full-support offsets

Let J have declared prior π, V uniform and independent, and independent Θ have mass p_θ. For K labels, unrestricted encoders, decoder, and installed choice of actions, optimal expected probability of incorrect word is
```
 (1−min(K,Q)/Q) · min_(a₁,…,a_K) Σ_j π_j min_l p_(j−a_l).
```
This is prior-average word error; it is not the minimax bit-error frontier for individual coordinates. For fixed j and actions, each label's erased-scene output gets at most one V right; all other V incur probability p_(j−a_l) if assigned label l. At least Q−min(K,Q) unmatched values pay at least the minimum of these weights. Equality: for each j separately assign distinct V values to distinct labels with zero error (fully recoverable if survived, reconstructed by that label otherwise), then assign every unmatched value to a least-risk label. The lookup decoder can depend on j inferred as a+Θ on erased scenes; no hidden occupancy flag beyond the stipulated unique occupied bank and erased index. The same label can install a different erased-scene guess for different j, because Θ distinguishes those cases given its fixed action. For linear Bayes loss, randomization cannot improve the optimum: fix an independent whole protocol tape, then minimize among deterministic rules. An action-dependent archive thus combines two kinds of information: where a safe/safer intervention is possible, and which payloads it can back up if that intervention fails.

With Θ uniform over its support, the minimum risk weight is zero on banks covered by selected safe sets and 1/|S| otherwise. For S=Z_m minus {0} and J uniform, optimum is exactly
```
 ((m−min(K,m))/m) · (1−min(K,Q)/Q)/(m−1).
```
A fixed destructive action instead gives (1−min(K,Q)/Q)/m by choosing K codewords but never changing control. For arbitrary nonuniform full-support offsets the strict-zero limit does not improve, but selecting interventions can still decrease the average tail risk. The co-optimization objective is a weighted coverage problem over actions, not the entropy of the returned diagnostic.

## Optional paid reversible path

If a reversible call is available at known surcharge c≥0, and the cost metric is expected (one per word mistake plus the surcharge), reserving one label for that route gives an exact second optimizer. For k=K−1 destructive labels, replace min_l p_(j−a_l) in the Bayes law by min(c,min_l p_(j−a_l)), and K in the factor by k. Compute the minimum over destructive actions; also compare to using all K labels destructively. When k=0 the inner minimum over actions is infinity and the option costs c. Proof: for each j the matched words use the k ordinary backup labels for free, while an unmatched word can either risk a destructive action at its hazard or use the reversible route at cost c. One reversible label is sufficient; further duplicates cannot help. This optional surcharge is a logical tradeoff, not physical energy.

## Boundaries and prospective control

A paid diagnostic that reveals Θ before action, grant of a second untouched copy, or an instrument that preserves the erased word in its return changes the frontier and must be counted. An inert tag-only audit with no post-action scene read cannot distinguish the two interfaces even with infinitely many traces. A prospective offline falsifier would precommit action assignments, use a matched independent truth copy for scoring only, and compare later retained accessibility under declared transition/reset semantics; it must not let the decoder consult that copy. Compare actual word errors and inaccessible outcomes rather than only diagnostic success rates. The provided proof and CPU fixtures do not establish empirical disturbance, actual device behavior, or native model use.
