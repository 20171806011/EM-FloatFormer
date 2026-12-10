# Knowing where to write still does not say what old evidence to keep

An exact, finite linear model for selective revision. It complements the [Q13 frozen-host audit](https://github.com/20171806011/EM-FloatFormer/blob/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope/README.md); this is not a claim about that model's internal state.

Let the old record x range over F₂ⁿ. Before the edit the host has cached Wx, a family of linear answers. A trusted edit supplies an authorized coordinate set S and exact replacement values y for those coordinates, not their signed changes from the old record. We need exact updated answers W x' and are not re-reading untouched raw values for free. A separate late-read budget, when specified, counts binary information from the old record. The replacements can be held fixed and carry no uncharged information about x.

## Knowing the support and the new values can still be insufficient

Let W_out be W with columns in S zeroed, and W_in be W with columns outside S zeroed. Then W x' = W_out x + W_in y, so the uncertainty is precisely W_out x within the fiber of the old cache. The old answers suffice iff ker W ⊆ ker W_out. Necessity is witnessed by adding a difference v∈ker W with W_out v≠0 to any old record; sufficiency holds because W_out is constant on each old-cache fiber.

For a predeclared menu S₁,…,Sₖ and no late reads, the exact additional cache budget, even allowing arbitrary nonlinear encoders, is

    rank(stack(W, W_out,1, …, W_out,k)) − rank(W).

On each fixed old-cache fiber the joint vector of all possible requested outputs takes precisely 2 to that exponent distinct values. Any persistent record enabling each future answer must distinguish them. A basis for the extra rows supplies a matching encoder. For two old bits, even the XOR query already shows the failure: original worlds (0,0) and (1,1) have the same XOR. Replacing the first bit with 0 changes their XORs to different answers, despite a completely explicit trusted address and replacement. If the external evidence supplies the signed XOR change rather than the absolute replacement, the missing old value problem does not arise.

## Exact tradeoff between remembering and measuring again, for two edits

Condition on Wx. The two possible target row spaces on an old-cache fiber have ranks a and b, with shared rank c (quotient all row spaces by the row space of W first). Suppose p fixed bits of extra cache can be written before the edit, and the decoder can obtain at most r additional binary answers from the old record after learning which edit occurred. Allow arbitrary exact encodings, adaptive binary questions, and unbounded computation. A late-read provider has access to x; the cost is the number of bits, not the implementation of the readout hardware.

Then the smallest worst-case late-read count is exactly

    max(0, a−p, b−p, ceil((a+b−c−p)/2)).

**Lower bound.** Each target alone has 2^a or 2^b values on a fiber; p cache bits and a depth-r binary decision tree give at most 2^(p+r) outputs. For the joint target, hypothetically run both edit decoders on the same old record and same extra cache but with the two different externally fixed edits. Their answer transcripts take at most 2^(p+2r) values, while the joint target has rank a+b−c on the fiber. This lower bound does not assume either the stored bits or late question answers are linear.

**Matching upper bound.** Let s=min(p,c). Cache s basis rows of the common row space, then cache x=max(0,a−s−r) private rows of the first target and y=max(0,b−s−r) private rows of the second. The three lower inequalities ensure there are enough such rows and s+x+y≤p. Asking for the remaining basis coordinates of the selected target takes at most r bits. If p<c then the private-row counts are both zero, directly from the individual lower bounds.

**Witness against judging edits separately.** Let a=b=4 and c=1. A 3-bit extra cache plus one late bit can recover either edit *if the cache is redesigned for that edit*. One cache cannot serve both at that cost: 3+2×1=5 is below the union rank 7. Two late bits are necessary and sufficient with the same 3-bit cache. To realize the witness with genuine overwrites, take seven pairs (uᵢ,vᵢ) of raw bits. Cache all seven parities uᵢ⊕vᵢ, leaving seven free vᵢ in any cache fiber. Edit 1 sets uᵢ=0 at indices {0,1,2,3}; edit 2 sets uᵢ=0 at {0,4,5,6}. The two revised output families require the indicated four vᵢ each and have exactly one shared unknown. No source distribution, waveform or learned model is evaluated here.

## Reproduce

```sh
lean --trust=0 -DwarningAsError=true TwoEditBudget.lean | diff -u lean-axioms.txt -
python3 replay.py | diff -u replay.tsv -
```

Lean 4.19.0 checks the integer allocation equivalence and the strict two-edit witness. The linear algebra, information-counting bounds and exact choice of observations are written above, not end-to-end Lean results. The exact replay independently enumerates feasible basis allocations on 3,135 dimension/budget profiles, including 876 for which the joint term is strictly stronger than both single-edit terms.
