# Memory-aware erasure: endpoint loss, unavailable evidence, and actual heat

**The unit-cost erasure counter is not an information invariant.** For classical finite states, a route's ideal information charge is the endpoint entropy loss **plus exactly the accumulated correlations it could not access**. One can characterize the smallest address that eliminates that surcharge, even when several future cleanup operations may be chosen. Actual heat has two further nonnegative terms for fresh Gibbs baths. With a reused or correlated bath those terms must be recorded as a difference; a bath encountered twice is not two fresh baths.

This is an operational model and exact ledger, not a claim of a new form of Landauer's principle, hardware measurement, a universal distance, or a way to beat the thermodynamic bound. Natural logarithms are used; divide by ln 2 for bits.

## 1. A reset is a decorated edge, not just a change in occupancy

In each step write the *entire* retained logical boundary as S=(A,B), with A the scratch to be cleaned and B everything that stays, including any adjudicating reference. The controller may read only C=g(B); more generally allow a fresh randomized readout C sampled from a fixed channel B→C, independent of A conditionally on B. The perfect logical reset maps (A,B) to (0,B) and keeps B jointly intact. Clean ancillas may be appended, workspace may be rearranged by true permutations, and some of it may later be reset. A generated controller, noise record or fresh random bits are not free erased state: the allocation and restoration of any physical record must be accounted separately. Claimed joins compare the same *joint* logical endpoint, not merely matching marginals of registers.

Use J=H(A|C) as an **ideal reversible-thermodynamic information target** for that reset with C available, not as a guaranteed realizable work or heat at finite time, or as an exact one-shot expected-optimal work formula. Since C contributes nothing about A once B is known,
```
H(A|C) = H(A|B) + I(A;B|C)
       = H(S) − H(S') + I(A;B|C).
```
The proof is the Shannon chain rule: H(A|B,C)=H(A|B) and H(S)−H(S')=H(A|B). Equivalently the extra cost is
```
I(A;B|C) = Σ_b,c p(b,c) KL(p(A|b) || p(A|c)).
```
To see it directly, expand the ratio using S's joint law and (p(A|b,c)=p(A|b)); zero-weight cells contribute zero. Nonnegativity and vanishing exactly at equality of the two distributions are Jensen's inequality applied to −ln, with strictness on the common positive support plus the zero-support mass condition. Thus for a sequence with reversible permutations and resets,
```
total ideal charge = H(S_initial) − H(S_final) + Σ_resets I(A_i;B_i|C_i).
```
Every sum term is nonnegative. Equality holds **if and only if each reset has sufficient access** at its own pre-step distribution. If the whole final B is available to an unconstrained reset, one cannot infer that a sequence of locally constrained resets attains the same cost. The comparison requires fixed finiteness and full state boundary, not fixed register shapes; embedding one clean ancilla is entropy-preserving.

Example: A=B=R, a fair bit, with final (0,0). While B stays, erase A by controlled XOR with B, then blindly reset B: information charge 0+ln2. If the first operation is a blind reset, then blindly reset B, its ideal local charge is ln2+ln2. Same starting law, same final logical state, same two bits of peak logical storage; only access and transition differ. Copying A into a blank third register, using that copy to uncompute A, and then blindly erasing the copy offers no free saving: the last copy still has to be erased, or be explicitly included as retained output. Similarly a “restored” side register that has the correct marginal but loses correlations with a reference is not an unchanged resource.

## 2. The smallest controller for zero surcharge, and the exact bounded-memory objective

Take B's positive-probability support. The likelihood type (t(b)) is the probability vector (p(A|B=b)). If the controller must work for any one of several named future reset targets (A_j), with the **same** retained observation B, use the tuple of their posterior vectors (t(b)=(p(A_j|b))_j). Each target's erase is a separate experiment, with B staying intact; do not infer this rule for jointly erasing all targets unless the **joint** target posterior is also included in the tuple.

**Theorem.** The exact minimum nonempty address alphabet with zero surcharge for every named reset is the number (R) of distinct posterior types. A deterministic address equal to type attains R. Randomization cannot help: if two b,b′ of different types could yield the same code c with positive probability, both posterior vectors for any differing target would have to equal p(A_j|c) for the weighted KL loss to vanish; contradiction. Hence distinct types require disjoint nonempty sets of addresses. A fixed-width wire needs ceil(log₂ R) bits. Its entropy, its width, live workspace, and the energy/time needed to form it are four different quantities.

More generally, given b fixed bits and nonnegative task weights, the **exact logical minimum surcharge** is the least sum of weighted within-cell KL deviations to posterior centroids over all partitions of B into at most (2^b) cells. This follows directly by grouping the KL expression. Allowing stochastic addresses with a code alphabet of the same size cannot lower this minimum: generate a random lookup table U independently of the source (choose its entry for each b with that row's channel probabilities), and let C=U(B). For every target, (H(A_j|C)\ge H(A_j|C,U)=\mathbb E_U H(A_j|U(B),U=u)); subtract constants H(A_j|B) and use fixed nonnegative task weights. At least one deterministic table meets or beats the random table average upper bound. This does not price computation of the table, general graph compilation, a physical side-information read, or noise after encoding. This derives an access-dependent finite optimization; no priority claim for deterministic information quantization.

Two transparent checks. (i) If B=(X,Y), independent fair bits, and individual future targets are X and Y, any exact zero-surcharge address needs four values (two fixed bits). A one-bit address storing X incurs total charge ln2. That is optimal at one bit because (I(X;C)+I(Y;C)\le I((X,Y);C)\le H(C)\le\ln2). Parity has the same occupied width but leaves both marginal targets hidden, total charge 2 ln2; if the only target was X XOR Y it would be sufficient. (ii) Changing the law of A,B at the same memory footprint can switch the ledger charge: fair independent A,B versus A=B, with C=B, gives ln2 versus 0 to clean A. An occupancy program therefore cannot be assigned a universal reset fee from the count of live pebbles.

## 3. Finite classical bath: exact heat, even for noisy cleanup

Physical idealization: a fixed bath energy spectrum E and (β>0) with Gibbs law (gamma(e)\propto\exp(-\beta E(e))). Start with a *fresh bath independent of the entire system*. Perform a permutation on A and bath (G) controlled by C, leaving B,C unchanged. A′ need not be 0. Time-dependent driving/work to realize the permutation is allowed and not identified with bath heat. Let Q be the bath's mean energy increase. Under this convention
```
βQ = H(S) − H(S') + P + I(A';G'|C) + E_c KL(p(G'|c)||γ),
P  = I(A;B|C) − I(A';B|C) = I(B;G'|A',C) ≥0.
```
For the **physical** statement C is a deterministic function of B, or a physical sampled control already included in the retained boundary and priced, separating inaccessible B from C. Proof: conditional joint entropy H(A,G|C) is invariant under the controlled permutation; thermal independence initially gives H(A|C)+H(G). Expand Gibbs log probability to express (β Q=H(G'|C)-H(G)+\mathbb E_c KL(p(G'|c)||\gamma)), then expand H(A′,G′|C). Finally (H(A|C)-H(A'|C)=H(S)-H(S')+P). For the equality for P, condition on C and use invertibility on (A,G) and fresh independent (G): (I(B;A',G'|C)=I(B;A|C)); the conditional mutual information chain rule finishes. The penalty is precisely the inaccessible retained correlations exported to the bath, not an arbitrary extra weight.

**Same full logical endpoint, different actual heat.** Start with R fair and A=R; R stays. A fresh bath bit satisfies (p(G=1)=\epsilon\in(0,1/2)) and its energy gap is (Delta=\beta^{-1}\ln((1-\epsilon)/\epsilon)>0). Use either a blind SWAP of A and G, or CNOT from R to A followed by that same SWAP. In both procedures the joint logical distribution at the end is exactly (R\sim\text{Bern}(1/2)) independently of (A'\sim\text{Bern}(\epsilon)): same approximate cleanup, same logical retained correlations, same baths initially. Blind SWAP gives G′=R and (Q=(1/2-\epsilon)\Delta>0); controlled SWAP gives G′=0 and (Q=-\epsilon\Delta<0). The excess heat from removing C-access is (Delta/2), not universally (k_BT\ln2). Negative heat uses the low-entropy/correlation resource of A relative to R and an externally driven swap; full-cycle preparation and return are not free. For an **exact** clean output, known side information can permit reversible uncompute with no bath at all. In contrast, a finite full-support Gibbs bath alone cannot exactly clean a variable that has more than one value in the applicable conditional support using a permutation with no extra nonthermal sink: it cannot map (a\,|G|>|G|) initially occupied states injectively into the clean-output slice. No limiting extrapolation of the noisy SWAP heat is claimed.

## 4. Where return/reuse invalidates a fresh-bath credit

For arbitrary initial joint law of full S and bath G, and a joint permutation, the exact identity at fixed Gibbs reference is instead
```
βQ = H(S)−H(S')
   + [I(S';G')−I(S;G)]
   + [KL(p(G')||γ)−KL(p(G)||γ)].
```
Expand H(S,G)=H(S′,G′) and the Gibbs log, with no assumed initial product law. With one reused bath and no unrecorded operations on it, the bracket terms are state **differences** that telescope; summing the fresh-bath nonnegative penalties step by step would double-count correlations or treat invested nonequilibrium as free. Returning a bath marginal does not return its correlations, and later rethermalizing/redecorrelating it is part of the cycle. With fresh independent baths that genuinely leave the path after use, the fresh-bath terms are valid per edge. If literally the same bath returned to its original full independent joint configuration relative to the apparatus, with the same Gibbs law, then a mere joint permutation cannot lower the system entropy while restoring the whole bath and its factorization. No finite battery, controller, catalytic memory or other record is implicitly discarded. If it changes logical entropy or correlations it belongs in a sufficiently complete boundary.

Operational consequence for the reversible-clock project: the earlier route model priced a count (e\kappa) in addition to (\alpha/t+\gamma mt). Replacing the constant by a physical-information term requires at least the distribution of the live state **and** the side channels actually usable on each reset, plus bath resources if heat rather than an ideal charge is being optimized. Equal occupancy, or even an equal endpoint entropy drop, cannot determine exact energy. Under fully sufficient access, the entropy-decrease component alone is endpoint-only; remaining finite time, retention, physical excess, control and side memory still distinguish routes. A directed information charge need not be a metric or imply a unique time or distance.

## Sources and verification

- [Landauer, 1961, original IEEE paper](https://ieeexplore.ieee.org/document/5392446) and [Bennett, 1982, original review](https://fab.cba.mit.edu/classes/862.22/notes/computation/Bennett-1982.pdf) for erasure versus reversible cleanup.
- [Faist, Dupuis, Oppenheim and Renner, Nature Communications 2015](https://www.nature.com/articles/ncomms8669) for conditional *discarded* information in a specified physical information-processing resource theory. Their single-shot quantum/smoothed work formula is not asserted here; the present Shannon ledger is classical.
- [Reeb and Wolf, theorem 3, section 5, arXiv:1306.4352v3](https://arxiv.org/abs/1306.4352) for the finite-bath heat equality and correlations. The controlled accessible/hidden split above specializes entropy conservation and the exact finite classical Gibbs identity.
- [Earlier reversible-clock M8 model](https://github.com/20171806011/EM-FloatFormer/blob/9b0bc481d3d9b73d4a7c383e9f91f73ee70c652f/research/reversible-clock/frontier-v2/erasure/README.md) prices symbolic erasure events; it did not assign Gibbs heat to individual events.

Run `bash reproduce.sh` (Python 3 standard library, Lean 4.36.0 with built mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and leanchecker; configure PATH and LEAN_PATH). To avoid fragile floating-point cancellation, the exact CPU uses rational vectors of prime logarithms for finite-probability tests. The fifteen named Lean declarations cover weighted log-ratio chains, finite trace telescoping and zero surcharge equivalence at the sum level, posterior support cardinality and attainment, deterministic-table averaging, heat/correlation accounting identities given the Shannon and Gibbs identities, finite-bath integer capacity, and the signed heat witness. Shannon chain derivations, nonnegativity/equality of KL, conditional invertibility in the physical model, and complexity/physical interpretation are written proofs, not an end-to-end formal probability or thermodynamics development.

