# Q10: lossless compositions can expose exponentially many old modes

A short exact description for a **single** terminal query need not be a closed type for later operator sequences. Here two fixed lossless operators, identical signal margins at every depth, and a single fixed terminal measurement require exactly **min(2^d,M) old bits** after d late choices. At depth one two bits suffice. There is no gain accumulation or rounding error. The growth is in which independently varying old mode the newly specified program can expose.

This complements the [previous one-boundary rounding certificate](https://github.com/20171806011/EM-FloatFormer/blob/89f2db720a10c236e975bfd415675b428c7d13ad/research/dec09_composed_rounding/README.md): here arithmetic is exact and both primitive operators are unitary permutations.

## 1. Physical operator family and fixed terminal tolerance

Consider an M-mode periodic complex-baseband block, odd M≥3, with independently chosen real coherent spectral coefficients x_k∈{−A,+A}, A>0. A stable phase reference is assumed; the target is the **signed coherent** output, not intensity, since intensity would erase the distinction. The old encoder has the whole block, then writes a finite old label. No access to the original record, reread, fresh signal, or sample-dependent parameters are allowed afterward. A researcher later selects d operations, each from the same two choices:

    (T_b x)_k = x_(2k+b mod M),   b∈{0,1}.

Because M is odd, multiplication by 2 modulo M is a permutation. Both maps preserve Euclidean distance, signal energy and the range of every coefficient. They also have a direct periodic digital signal interpretation: with a=(M+1)/2 and inverse DFT s[n]=M^(−1/2) sum_k x_k exp(2πink/M),

    s'[n] = exp(−2π i a b n/M) s[a n mod M].

Substituting j=2k+b, hence k=a(j−b), gives the identity. It is a sample-position permutation and a unit phase rotation on a **periodic buffered block**. It is not a claim about a causal intersample resampling device, or about an uncharged hardware implementation.

After the final operation, estimate the real part of mode zero to within a fixed absolute error e with 0≤e<A. The two possible target values, −A and +A, remain separated by 2A at every depth. The late word is a query, not a new source of information about x. One may reveal the whole word at once, or one symbol at a time; the lower bound allows the former and unrestricted computation.

## 2. Exact depth/old-memory frontier

For operations applied in order b_1,…,b_d, backwards substitution gives

    (T_(b_d) … T_(b_1) x)_0 = x_(b_1 + 2 b_2 + … + 2^(d−1) b_d mod M).

Before reduction mod M the accessible addresses are exactly all integers 0,…,2^d−1. Therefore the number of distinct accessible modes is K=min(2^d,M); allowing words *up to* depth d has the same count.

**Upper bound.** Store the independent signs of those K modes. Compute the address from the later word and read the corresponding stored sign. No false precision, late content read, re-encoding of the original record, or hidden metadata is needed. If 2^d≤M and choices arrive sequentially, an equivalent streaming reader keeps every second sign starting at index b_1, then at b_2 in the remaining list, and so on. After each move the sufficient list is halved and the current number of remaining choices is already known from the public horizon. No reread is involved.

**Lower bound.** Fix all inaccessible modes and vary the K accessible signs freely. If two different assignments share a cache label, some reachable index differs. Reveal a word that queries that index. The readout now sees the same label and the same word for two targets with disjoint tolerance intervals; no common output can satisfy them. Thus there must be at least 2^K distinct labels. At e≥A, in contrast, the constant estimate zero works and zero bits suffice. This proves the exact threshold for the stated numerical tolerance rather than only for binary classification.

For M=9 the budget by depth is 1, 2, 4, 8, 9, 9,… bits. A concrete failure of a one-step signature: if blocks agree on modes 0 and 1 but differ on mode 2, they agree on every one-step terminal answer, but the two-step word (0,1) separates them. More generally, for arbitrary pure permutations on a product source, it is the orbit reachable by pulling back the terminal coordinate, not the number of words as such, that counts. For example, identity-or-one-cyclic-shift gives only min(d+1,M) accessible modes after d choices.

**The growth is not a zero-error artifact.** For a more permissive randomized protocol with worst-state/query failure δ<1/2 and the same e<A, each queried sign must be predicted with at most δ error. Set the K reachable old signs to independent fair bits, and fix all other modes. Given cache and any public independent random seed, a deterministic MAP estimate of a queried bit is no worse than a randomized one. The binary conditional entropy of each sign is at most h_2(δ), by encoding it as this estimate plus its error bit. Conditional entropy subadditivity then gives a lower bound b≥K[1−h_2(δ)] on the cache width, since the public seed contains no old-state information and a b-bit label carries at most b bits. This is not an exact noisy rate, but it preserves the depth-order lower bound at any fixed δ<1/2.

## 3. Closure condition, and when depth cannot force more precision

For a finite exact terminal alphabet and a deterministic operator family A, define x~_d y when every terminal query of length at most d agrees. This is a true equivalence relation. It can be refined without listing all words:

    x ~_(d+1) y  iff  f(x)=f(y) and T_a x ~_d T_a y for every a∈A.

The number of equivalence classes is exactly the minimum old-label count for all these exact queries: distinct classes cannot share a label, and storing the class identifies its complete finite-depth answers. This is a standard observational-quotient argument, included here to state the type contract. A fixed type with encoder c and terminal readout g is closed when f=g∘c and

    c(x)=c(y) implies c(T_a x)=c(T_a y) for every a.

Then each operator induces an exact deterministic update on the retained labels. A one-step certificate without this closure need not compose. In a finite state space the refinements eventually stabilize; when one step adds no split, the recursion makes every later step unchanged. For the same lossless routing maps, total spectral energy would be a trivial depth-closed terminal target, unlike a selected output coordinate.

A fixed **compact** metric source with an invariant action domain, all operators nonexpansive, and L-Lipschitz numerical terminal readout f has a depth-independent **positive-tolerance** upper bound. Pick a finite ε/L cover by admissible state representatives, store the representative index, and simulate the requested sequence on that representative. Distance cannot increase, hence the final error is at most ε. For L=0 the readout is constant. This upper bound is for numerical tolerance, not for an unguarded discontinuous classification predicate. The exponential-in-depth family above uses sufficiently many independently occupied modes and saturates at M on every fixed device; norm per block is preserved during operations, but we do not assume uniformly bounded **total** block energy when M grows with horizon. These qualifications separate more reachable terminal tasks from ordinary precision or amplitude accumulation.

## 4. Existing work and a benchmark consequence

The previous [rounding-interface family](https://github.com/20171806011/EM-FloatFormer/blob/89f2db720a10c236e975bfd415675b428c7d13ad/research/dec09_composed_rounding/README.md) needs auxiliary labels because a gain exposes lost sub-LSB distinctions. Here each reached mode is separated by the same fixed gap and every operator is an isometry. The [evidence-address exchange](https://github.com/20171806011/EM-FloatFormer/blob/7d32de30163de3832a08eee85a1519e5cda7b8a6/research/evidence_address/README.md) and [late parity read-volume bound](https://github.com/20171806011/EM-FloatFormer/blob/97bcd6dfe0c239fcc3e66b6762957433afa8cba3/research/dec08_parity_read_volume/README.md) expose old contents through charged fresh reads or an outside surviving copy. The present result has no such access: it is the basic random-access obstruction instantiated by an explicit **two-primitive lossless program family**, not a new general random-access coding theorem or a new RF hardware capability.

For Q10, test the same retained representation before disclosing a sequence, first on each one-step primitive and then on composed words that pull the terminal measurement back to genuinely new modes. Include two recordings agreeing on every one-step query but disagreeing on a fixed late word, and a control where the terminal function is invariant under the operators. Score terminal truth after the whole physical composition, and separately audit whether the chosen typed state is closed under each operator. Failure on the distinguishing pair cannot be repaired by better downstream decoding if that pair has already been merged by the cache.

## 5. Reproduction and scope

    python3 -B verify.py | cmp - exact-check.txt
    lean --trust=0 -DwarningAsError=true CompositionDepth.lean | cmp - lean-axioms.txt

Lean 4.19 checked 13 declarations, including binary word reachability, the exact operator/coordinate recursion, odd modular inverse, disjoint tolerance intervals, closure propagation and stabilization, nonexpansive word composition, and the nine-mode count. The DFT realization, pigeonhole and entropy bounds, and compact-cover argument are written proofs, not end-to-end Lean statements. The independent exact checker evaluates 65,024 spectral queries across all 512 nine-mode source states, 4,096 streaming decodes, 46,850 integer phase-coefficient identities, and 25,550 address words for other mode counts and depths. No model call or physical data acquisition was used.
