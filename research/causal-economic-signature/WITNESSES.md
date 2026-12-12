# Signature plus independent verification

## 1. The exact joint object

For every public node $v$, let $W_h(v)$ be the valid witness set. A complete witness table $w$ assigns one admissible response label $w_v$ to each node. Before checking history-specific validity one may use the union of the candidate labels at that node. Define the service set

$$
C(\sigma,w)=\{h:\sigma_h=\sigma,\ \forall v,\ w_v\in W_h(v)\}.
$$

The minimum number of names is the minimum number of such sets covering the old histories. Equivalently it is the **sum over distinct economic signatures** of the minimum number of complete witness tables needed to cover the histories of that signature.

Necessity: each used name gives a common signature and a valid witness choice at each node by the expensive-stop tests. Combine these choices into one table. Sufficiency: choose for each history any covering name, then use that signature's compiled decision rule and the selected table. Neither this table nor its choices depend on a hidden member of the group. They are fixed parts of the decoder addressed by the paid name. Overlap of service sets is harmless.

This is a constructive finite cover, not a claim that the implementation literally stores an array for each history or that solving the smallest cover is fast. For an arbitrary proposed write it is enough to test equality of signature and per-node witness intersection on each actual fibre. With trivial purchases this gives the familiar verifier-only intersection test. Without witnesses it reduces to counting distinct economic signatures. It need not reduce to a pair graph with both requirements present.

## 2. One independent revocation challenge at stopping

Let $g\ge2$, $b\ge1$ be integers. Let $G$ have $g$ elements and $J$ have $b$ elements. The original archive has $d=gb$ labelled addresses $I=G\times J$. Exactly one address $i$ lacks the required original mark; all others have it. The writer sees the original archive and a calibration record specifying a class $z\in G$. Class $z$ selects a distinct $\lambda_z\in[-1,1]$ in [the packet experiment](REFERENCE.md). No old fields survive except the paid name.

After the stop and before returning a witness, the verifier may specify any revocation set $D\subseteq I$ with

$$
|D|+b<d.
$$

The response must be **one** original address outside $\{i\}\cup D$. The verifier checks its sealed copy and the real revocation, never a self-reported qualification. There is no replay of the archive, and no information from verification before the purchase choices. A deterministic response function $w:D\mapsto w(D)$ represents these late choices; only the indicated address is submitted. It is not an invitation to send a list. The mark is a separate evidence obligation, **not** a proof of the value of the random bit $Y$. Revocation changes the admissible witness, not the plant, target or past readings.

For a group of old histories let $F$ be the set of its possible missing addresses. One common response function exists exactly when $|F|\le b$:

- If $|F|\le b$, the union $F\cup D$ never fills $I$. A fixed first address outside it works.
- If $|F|>b$, choose $D=I\setminus F$. Its size is legal. Each individual archive still has a surviving mark, but no address can work across the group.

Every public stopping node has this same obligation. In particular one group can pass every pair test and still fail as a group: with $g=b=2$, three different missing addresses suffice for failure while all pairs pass. This is one late challenge with public replay, not a register required to absorb sequential deletions in place.

## 3. Equal marginals, different exact width

Consider two **supports** for the legitimate pair $(z,i)$:

- **Dense:** every $z\in G$ and $i\in I$ can co-occur.
- **Sparse:** $i=(z,j)$ for some $j\in J$.

Use uniform distributions only for comparing marginals. In both populations the calibration class, hence the entire history-indexed economic model, is uniform over the same $g$ possibilities. The missing address, hence the complete witness response menu, is uniform over the same $gb$ possibilities. Even expectations of arbitrary functions of either record separately coincide. There is no equality of their paired law. Width demands exact service of every supported history in the corresponding known population; a decoder is not told the realized pair.

| Width in names | Dense | Sparse |
|---|---:|---:|
| No late reference | $g$ | $g$ |
| Optional priced reference appended | $g^2$ | $g$ |

**Before.** All economic signatures agree. Each name can contain at most $b$ different missing addresses and all $d$ must be covered, requiring $g$ names. Writing the first component of $i$ suffices.

**After.** Equality of signatures is exactly equality of $z$. In the dense population each class needs $g$ names to cover its $d$ omissions, and classes cannot share. Writing $(z,\mathrm{first}(i))$ attains $g^2$. In the sparse population a single class already restricts omissions to a block of $b$ addresses; writing $z$ attains the necessary $g$. Fixed-width bits are the ceilings of the base-two logs.

For example $g=4,b=2$ gives 8 original addresses. Both populations need 4 names before the new instrument is available. With it, independent class and omission require 16 names; linked class and omission still need 4. No separate marginal summary of the economic and witness menus can determine this width for both populations. What must survive in the analysis is **which histories lie in which economic class together with their possible witnesses**.
