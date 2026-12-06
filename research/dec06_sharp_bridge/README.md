# Sharp late-cache rate with marked erasures and silent flips

This closes the factor of two left open in the [two-erasure bridge](../dec06_bridge_erasures/README.md). The new lower bound shows that the protection for the two possible banks cannot be shared to first order, even though only one bank is ever read.

## Statement

Two arbitrary binary banks X and Y each contain n bits, with index 0 the anchor. The possible questions are X₀ XOR Yⱼ and Xⱼ XOR Y₀, j=1,…,n−1. The encoder sees both clean banks before the question and saves b fixed bits. After the question, the decoder selects one bank using the cache and question. It gets that bank once, with up to e explicitly marked erasures and up to s unmarked flips on the remaining bits. It must be correct for all states, questions and allowed corruptions. It never reads the other bank. There is no shared phase rotation in this theorem.

Write D=e+2s, r=floor(D/2), and V(t,r)=Σ_(i=0)^r C(t,i) (terms i>t vanish). For fixed e,s and n growing, the optimal late cache is

`b*(n,e,s) = 2r log₂ n + O_(e,s)(1).`

For all n≥2 the following explicit bounds hold:

* `b ≥ 2 log₂ V(max(0,n−1−b),r)` for any successful cache of b bits.
* `b* ≤ 1 + 2r ceil(log₂(n+1)) + 2(D mod 2)` by syndromes; caching the 2(n−1) query answers is always another upper bound.

In particular two marked erasures and one silent flip each have leading cost 2 log₂ n, unlike one marked erasure. For one marked erasure the exact costs are 2 bits for n=2 and 3 bits for every n≥3. With D=0 the [clean theorem](../dec06_postquery_bridge/README.md) gives exactly one bit. The asymptotic formula does not assume e,s grow with n.

## Converse: packing in both banks

Two clean bank words at Hamming distance d can give the same observed word exactly when d≤D. To build a collision, erase min(d,e) differing positions and split the remaining disagreements between at most s flips on each word. Conversely every original disagreement must be erased or flipped in at least one of the two scenarios. The observation includes the erasure mask.

Fix a largest cache cell, so it has at least 2^(2n−b) states. In that cell routing is fixed per question. Let d_X count the X leaves for which the query Xⱼ XOR Y₀ reads Y, and d_Y count the analogous Y leaves routed to X. If the full opposite bank is fixed, each diverted leaf has a fixed value: choose the allowed clean observation, and the answer reveals the leaf after cancelling the opposite anchor. This gives cell size at most 2^(2n−d_X) and separately at most 2^(2n−d_Y); in particular both d_X,d_Y≤b.

Partition the cell by the two anchor values and all diverted leaf values. In a slice, project onto the t_X=n−1−d_X remaining X leaves and t_Y=n−1−d_Y remaining Y leaves. Each projection separately has minimum distance at least D+1. For example, any two distinct X projections at distance ≤D can be represented by two states in that slice. The full X words differ only on those projected coordinates. Choose a differing leaf query: it reads X in both states, and its Y anchor is fixed. Its correct answer therefore differs even though the observed words can coincide. **The other-bank contents of the two states need not match**. This is why the two distance constraints can be applied to the same slice.

Radius-r Hamming balls about each projected code are disjoint, so their sizes are at most 2^t_X/V(t_X,r) and 2^t_Y/V(t_Y,r). The slice is contained in the Cartesian product of projections, whether or not the projections are dependent. Multiplying those bounds and summing over at most 2^(2+d_X+d_Y) slices gives

`|cell| ≤ 2^(2n) / [V(t_X,r) V(t_Y,r)].`

Use d_X,d_Y≤b and compare with the lower bound on largest-cell size. For fixed r≥1 the upper construction gives b*=O(log n). Therefore the remaining dimension is n−O(log n), and its ball volume is n^r/r! times a factor tending to 1. This yields the matching leading coefficient; for r=0 the rate assertion only says O(1).

## Achievability: one syndrome per possible bank

Here is a direct construction using binary-field power sums, the parity-check idea behind [Bose and Ray-Chaudhuri's codes](https://doi.org/10.1016/S0019-9958(60)90287-4). Choose m=ceil(log₂(n+1)), and label the n coordinates with distinct nonzero elements αⱼ of the field of size 2^m. For each bank store the r field sums Σ_j xⱼ αⱼ^k for odd k=1,…,2r−1. Add overall parity if D is odd. This costs rm+(D mod 2) bits per bank.

Two words with the same odd sums that differ on w≤2r positions would have vanishing power sums for all k=1,…,2r: for any even k repeatedly square the appropriate odd sum in characteristic two. For 1≤w≤2r the matrix of powers 1,…,w of the w distinct nonzero labels is an invertible Vandermonde matrix times a nonsingular diagonal. It cannot map the vector of w ones to zero. If D is odd, parity forbids the remaining candidate weight D. Hence distinct words with a common cache syndrome have distance at least D+1. By the observation-collision criterion, the syndrome and corrupted read identify a unique full bank. Read the bank containing the queried leaf, correct it, and use the additional bridge bit X₀ XOR Y₀. This proves existence, not an efficient decoder or a hardware benchmark.

## Exact one-erasure optimum without a clique search

For n=2 or 3, code an XOR difference of two states as an integer whose low n bits are X differences and high n bits Y differences. Fix the 2(n−1)-bit routing table of a cache cell (1 means read Y, 0 means read X). In order, the queries are Y leaves paired with X₀, then X leaves paired with Y₀, increasing by leaf index. For each route choose the following mask of coordinates:

* n=2: masks 5,5,3,3, in route order.
* n=3: mask 25 at route 0; 11 at 1–3; 19 at 4; 21 at 8; 7 elsewhere.

Each mask has n marked positions. For **every** nonzero difference supported on the chosen mask, some query changes its target while its chosen bank has at most one differing bit. The two states cannot share a cache cell, since that disagreement can be erased. The finite predicate is explicitly kernel-checked for all routes and possible differences in Small.lean, together with the mask weights. Therefore the values *outside* the mask distinguish all members of the cell, which has at most 2^n states. This yields b≥n at n=2,3. Fixing all extra leaves to constants embeds the n=3 case in all n≥3: the decoder can append those constants to the small observed bank, restricting corruption to the small bank. Upper bounds are two cached answers for n=2 or the bridge plus two parity bits for n≥3.

## Reproduction and limits

Run `LEAN=/path/to/lean ./reproduce.sh`. The included Lean 4.19.0 output records four finite mask/weight theorems, proved by ordinary `decide` (not `native_decide`), and two general arithmetic steps of the collision budget. The embedding, largest-cell argument, Hamming packing and field argument are written proofs, not fully formalized in Lean. Python independently checks pairs in the finite mask fibers, possible observation intersections for small mixed budgets, and nonzero syndromes over four binary fields. No RF validation or energy inference. One unknown wrong bit equalling two marked losses is about this worst-case binary model, not observed error frequencies.
