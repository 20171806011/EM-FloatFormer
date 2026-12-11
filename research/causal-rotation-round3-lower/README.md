# A · What can one noisy measurement remove from an online state?

This is the converse for the [frozen Round 3 protocol](https://github.com/20171806011/EM-FloatFormer/blob/5a923029b30d83d3a51fd50a5d2e465681949631/research/causal-rotation-round3/MODEL.md). Every result on the continuous stream is deterministic, worst-case over every real input, query and point of the **closed** noise interval. A layer label can be any joint encoding, not necessarily measurable. No unpriced data persist between loads. The analyst's test histories, cuts, boxes and temporary calculations are not available to the controller.

## 1. Peak theorem

Let $T=2n\ge2$, $0<\sigma\le1/8$, $0<\varepsilon\le\sigma/2$. Put $K=\lceil1/(2\sigma)\rceil$, $H=(T/(2^{20}\varepsilon))^2$. For any feasible **loading** widths $W_t$ the following are necessary:

| Reader | Necessary inequality | Matched order with the public clock and free writes |
|---|---:|---:|
| None | $\max_t W_t\ge H$ | $(T/\varepsilon)^2$ |
| Complementary | $K\max_t W_t\ge H$ | $T^2\sigma/\varepsilon^2$ |
| One probe chosen by terminal label **before** query | $K\max_t W_t\ge H$ | $T^2\sigma/\varepsilon^2$ |
| One fixed probe chosen before loading | $K\max_t W_t\ge H$ | $T^2\sigma/\varepsilon^2$ |
| Postselection | $K^2\max_t W_t\ge H$ | $(T\sigma/\varepsilon)^2$ |

In fact even-indexed cuts suffice here. The first inequality holds for $\varepsilon\le 1/16$ without $\sigma$. The constants are deliberately loose; the **order**, not the integer optimum, is asserted. A stationary controller of union width $W$ can be viewed as a public controller of widths at most $W$, so these lower bounds survive removal of the clock. This does not transfer the public upper bounds. For write-constrained controllers the converse still holds by relaxation; the refined auxiliary controller is **not** required to obey that write graph.

For clarity the matching upper orders need only ordinary streaming quantizers. Quantize each incoming linear form to a lattice of mesh $\varepsilon/(2T)$ before addition. A full register spans a fixed bounded interval; a residue register reduces the quantized sum modulo an integer lattice period strictly above $2(\sigma+\varepsilon)$ and no larger than that plus one mesh. Each unwrapped form has error at most $\varepsilon/4$. Use two full coordinates (none), two residues and the queried read (post), or one residue for a fixed sensed axis and the other coordinate full (fixed and pre). For complementary reading keep a full sum $x+y$ and an $x$ residue. An $x$ receipt directly identifies its lift; a $y$ receipt subtracted from the estimated sum is within $\sigma+\varepsilon/2$ of the lifted $x$. Subtract the lifted value from the stored sum to recover $y$ if needed. In particular, each scalar load updates both forms immediately, not by first holding a real pair. The independent construction in B addresses clock and implementation details.

Writing $L=\log_2(T/\varepsilon)$, the least bits are $2L+O(1)$, $2L+\log_2\sigma+O(1)$ for each single-factor menu, and $2L+2\log_2\sigma+O(1)$ post. Taking ceilings changes the **difference** by less than one bit. Hence delaying the choice saves $\log_2(1/\sigma)+O(1)$ uniformly, even as both noise and error vanish. At $\sigma=\sqrt\varepsilon$ the orders are $T^2/\varepsilon^2$, $T^2/\varepsilon^{3/2}$ and $T^2/\varepsilon$; no relation between $T$ and $\varepsilon$ is required.

## 2. How a line input yields a box (only in a converse)

Write the final-frame prefix as $\sum_{t\le j}v_t u_t$ with $v_t=R^{T-t}e_1/T$. For a consecutive block $I$ its zonotope has center $c_I=\frac12\sum_{i\in I}v_i$, and centered support
$$
 h_I(w)=\tfrac12\sum_{i\in I}|w^\top v_i|.
$$
The projection width in direction $w$ is $2h_I(w)$; the smallest axis box uses precisely these widths for $e_1,e_2$. A centered inner box with sides $d_1,d_2$ is valid exactly if $d_1|w_1|+d_2|w_2|\le 2h_I(w)$ for every $w$. Thus the maximal axis square has side $\inf_{\|w\|_1=1}2h_I(w)$. Symmetry and convexity mean translating the inner box cannot improve it. For rank two it suffices to test normals perpendicular to each nonzero generator. This follows because a zonotope face in a given normal frees only generators perpendicular to it. For a unit direction $b$, the longest chord **parallel** to $b$ has length $\inf_{w^\top b\ne0}2h_I(w)/|w^\top b|$: the central chord is longest by taking half a difference. More generally the chord on $c_I+a+\lambda b$ is the intersection of all scalar intervals $|w^\top a+\lambda w^\top b|\le h_I(w)$. Projection width is not this chord length. A single segment has no positive-area box.

For a pair use unscaled columns $a=R^{k+1}e_1$, $b=R^k e_1$. They are unit vectors and $\det(a,b)=-4/5$. Its exact maximal square side is
$$
 \frac{|\det(a,b)|}{T\max(\|a\|_1,\|b\|_1)}
 \ \ge\ \frac{4}{5\sqrt2\,T}\ >\ p:=\frac9{16T}.
$$
For any consecutive $I$ the sum of the disjoint pair squares and the center of a leftover singleton supplies inner side $\lfloor |I|/2\rfloor p$, while each outer side is at most $|I|/T$.

Translate every scalar contribution to $(a(u-1/2)+(9/64,9/64))/T$ using the corresponding column $a$. This is a **known offset**, so differences and noise do not change. To realize any $z\in[0,p]^2$ set
$$
 w=Tz-(9/32,9/32),\qquad
 u=\tfrac12+\tfrac54\det(b,w),\qquad v=\tfrac12-\tfrac54\det(a,w).
$$
Both scalars are legal by $\|w\|_2^2\le81/512<4/25$; substitution gives exactly $z$ in the translated frame. This is one fixed word for each $z$, independent of all old histories. Applying the two actual updates to a **whole old label** therefore moves its reachable set by $z$ into one child. Discarding restrictions inside a pair only weakens a lower bound. Neither the query nor a real-valued partial input is handed to a stored state.

## 3. Why a label-dependent probe cannot defeat the bound

For any cut and old label, fix one common legal suffix, for example the zero blocks in the translated frame. All histories in this label have the same terminal label after that suffix. Write $S$ for their actual partial sums. For $x,y\in S$ with $\|x-y\|_\infty\le2\sigma$ the two worlds admit the same receipt for each possible probe, namely the midpoint of the two noiseless readings. This includes equality at the endpoint. For each question a single answer must work, hence
$$
 \|x-y\|_\infty\le2\sigma \quad\Longrightarrow\quad \|x-y\|_\infty\le2\varepsilon. \tag{1}
$$
The receipt may differ between questions, not between these histories for the same question. Ignoring a probe is always a valid way to represent a skipped read. No closure is taken.

When $2\varepsilon\le\sigma$, the left-hand relation is an equivalence on $S$: two consecutive edges imply distance at most $4\varepsilon\le2\sigma$. Each class has diameter at most $2\varepsilon$. Moreover every current input translates all points by the same vector, so every class fits in **one** successor class. The auxiliary label (old label, class) is therefore recursively writable, not an offline list of clusters. Its terminal answer is the midpoint of the infimum and supremum in the requested coordinate. Arbitrary nonconvex fibers and discontinuous controllers are allowed.

All partial sums fit in coordinate intervals of length at most one, since each generator has coordinate magnitudes at most $1/T$. Partition either range into $K$ closed bins of width $2\sigma$ (overlap at endpoints is harmless). Count classes as follows:

* Post: any common pair of bins implies (1), so at most $K^2$ classes.
* Pre: the **terminal label after the fixed suffix** picks an axis. Two points in a common bin on that axis admit a common receipt for **both** queries and hence lie within $2\varepsilon$ in both coordinates. This gives $K$ classes. Different old labels and different times can use different axes. No axis is fixed across the machine.
* Complement: proximity in $x$ implies proximity within $2\varepsilon$ in $y$ by asking for $y$. Now (1) applies, so a single $x$ bin suffices. Either axis works.

Lean uses an equivalent overlapping implementation. A bin is enlarged by all points of its own label within $2\sigma$ of any member. The enlarged set is still a single class if nonempty. Under translation choose an arbitrary image point and a child bin containing it; the entire image lies in its enlargement. Thus a bin boundary never creates a hidden additional write.

One independent post check: restrict every $u_t$ to $[0,2\sigma]$. Each sensor's total range is then at most $2\sigma$, so a single midpoint receipt **per sensor**, fixed in advance for every word, is legal. Feeding these constants to the policy gives a no-read controller on the restriction; rescaling yields tolerance $\varepsilon/(2\sigma)$. This proves the targeted post order at least for $\varepsilon\le\sigma/8$ by Section 4 below. The class lift covers the larger range without this loss.

## 4. Finite witnesses, not a measurable partition argument

Here is a self-contained alternative to the integral argument in [Round 2 A, §§3 and 7](https://github.com/20171806011/EM-FloatFormer/blob/bed8f552ebfb10ca8655f390244bd838de5ec3f5/research/causal-weighted-stream/README.md). It is related to [Wang's deterministic counting potential](https://arxiv.org/pdf/2406.12149) but uses real signed directions, nonuniform alphabets and test words lifted into a scalar-input plant. It does not follow by simply applying a discrete counter theorem to a continuum.

Suppose a no-read trace with widths $k_j$ admits every block translation in $[0,p_1]\times[0,p_2]$, with the whole-label property in Section 2. Set $B_j=jp$ coordinatewise. Fix $N_1,N_2\ge1$, $N=N_1N_2$ and $0<\beta<1$. Use the $N$ test slopes
$$
 s=(\beta i/N_1,\beta l/N_2),\qquad 0\le i<N_1,\quad 0\le l<N_2.
$$
At cut $j$, each slope is assigned **one** label whose fiber has, in each coordinate, a point at or below $r_j(s)=B_j\odot s$. Track a score $g_j(s)$ bounded by the sum of the two right slacks relative to $r_j(s)$, using two potentially different actual points, one per coordinate. The initial label works with score zero. Even the two lower witnesses can be different; the argument never asserts the presence of a fabricated corner.

Choose $h_j\ge0$ so that for $i=1,2$,
$$
 h_j\le (1-\beta)p_i,\qquad N_i h_j\le \beta B_{j,i}.
$$
If another slope assigned to the same old label has reference at least $h_j$ **below** the current one in some coordinate, feed the word for $p\odot s+h_j e_i$ on that coordinate. The other slope's lower witness pays for the extra shift, while the old high witnesses increase the score by $h_j$. The entire label moves together. If not, feed just $p\odot s$ and retain the score. These are different test histories, not extra actions by the candidate machine. At most one slope per label can be blocked when $h_j>0$: any two distinct slopes differ by at least $h_j$ on some coordinate. Scores finish at most $4\varepsilon$ because each terminal coordinate lies in an interval of length $2\varepsilon$. Setting $h_j=0$ at all unhelpful cuts and at arbitrary other omitted cuts gives the profile obstruction
$$
 \boxed{\displaystyle\sum_{j=0}^{n-1}(1-k_j/N)_+\, h_j \le 4\varepsilon .} \tag{2}
$$
For a noisy trace use $k_j$ equal to the upper bound on the refined widths, not the original widths. In particular $k_j=W_{2j}K$ suffices pre and complement, $W_{2j}K^2$ post. These are computable **necessary** profile tests, not a claim of sufficiency for arbitrary width vectors. The finite-test lemma also accepts varying rectangle sizes if $B_j$ is cumulative mass. For general pairings of variable box sizes $p_j$, the prior union lower bound supplies the additional test $|\bigcup_j[A_j-A_j/\sqrt{k_j},A_j]|\le204\varepsilon$ with $A_j=\sum_{i\le j}p_i$. One may also block over different legal consecutive cuts and take the strongest valid test.

**Uniform peak constant.** Assume a cap $W\ge1$ for the no-read or refined trace violates $W\ge R^2$, $R=T/(2^{20}\varepsilon)$. Then $R>1$. For $n\ge64$ take $\beta=1/32$, $N_1=N_2=\lceil8R\rceil\le16R$, $h=17\varepsilon/(2T)$ on $j\ge\lceil n/64\rceil$ before the last cut. These cuts number at least $31n/32$. Since $B_{j,i}\ge9/2048$ and $N_i h\le17/131072<9/65536$, the spacing test holds. The room bound follows from $\varepsilon\le1/16$. Each selected cut has $k_j/N\le1/64$. Formula (2) would imply
$$
 \tfrac{31}{32}\tfrac{63}{64}\tfrac{17}{4}\varepsilon\le4\varepsilon,
$$
which is false. For $n<64$ the last block alone contains a $\lceil R\rceil$ by $\lceil R\rceil$ grid at pitch $3\varepsilon$ starting at zero: $\lceil R\rceil 3\varepsilon\le6T/2^{20}\le9/(16T)$. Hold any old history fixed; its translated grid needs distinct terminal labels. This proves Section 1 directly in states, without inverting a potentially nonuniform error estimate.

**Many broad cuts.** Let $\varepsilon\le1/1024$. Among paired cuts $t=2j\ge T/4$ with another full two-step block remaining, at most $T/54$ cuts can have $k_j<(T/(32768\varepsilon))^2$. For $T\ge16$ set $N_i=\lceil T/(16384\varepsilon)\rceil\le T/(8192\varepsilon)$, $\beta=1/2$, and $h=288\varepsilon/T$ at these thin cuts only. Then $B_{j,i}\ge9/128$, so $N_i h\le9/256\le\beta B_{j,i}$, and $h\le p/2$. Each such cut contributes at least $216\varepsilon/T$ in (2). For $2\le T<16$ use $N_i=\lceil T/(16384\varepsilon)\rceil$ only if the alleged thin threshold exceeds 1, which already implies the same rounding bound. This also applies to a shorter prefix of the stream with the original normalization by $T$, if the terminal diameter test holds there. For example, $T\ge64$ ensures at least $T/32$ broad paired cuts in $[T/4,3T/8]$ when full pairs remain: at least $\lfloor T/16\rfloor\ge T/20$ candidates minus $T/54$.


## 5. Failure at the crossover; what still follows

For $\sigma\le\varepsilon$ postselection uses one label: read the requested coordinate. For $\varepsilon<\sigma$, even one label is impossible in this model. The terminal square has side $9/32>2\sigma$; two points in it differing by exactly $2\sigma$ horizontally admit common readings on either axis but cannot share an answer to the first query.

For $\sigma/2<\varepsilon<\sigma$ relation (1) need **not** be transitive. The smallest obstruction has three points $(0,0),(2\varepsilon,0),(4\varepsilon,0)$. Neighbors can share an answer, extremes are distinguished by the first coordinate probe, and no receipt sees all three. This is a counterexample to the local equivalence argument, not a claim about the optimal width of an entire continuous stream. Scaling the example by a common unit gives the exact $0,3,6$ check at $2\sigma=4$.

There is a quantitative fallback. Put $d=2(\sigma-\varepsilon)>0$, $J=\lceil1/d\rceil$. Form components with edges of sup distance at most $d$. Any chain stays within $2\varepsilon$ of its first vertex: the next distance from the start is at most $2\varepsilon+d=2\sigma$, hence (1) applies. A translated path is still a path in one child. Post thus has at most $J^2$ components per original label. For pre, split the chosen axis into $K$ bins of length $2\sigma$; in each bin both diameters are at most $2\varepsilon$. A set of distinct component representatives has at most $K\lceil 2\varepsilon/d\rceil^2$ members by covering each such square with small boxes. For a globally fixed first-axis probe, or for complement, link by **first-coordinate distance alone** at most $d$: proximity up to $2\sigma$ on this axis forces both gaps at most $2\varepsilon$ (use the other query and then (1) for complement). The same induction therefore gives at most $J$ components. A fixed second-axis probe is symmetric.

For $\varepsilon\le1/16$ divide $H$ by these respective counts. Combined with the upper constructions, for $\rho=1-\varepsilon/\sigma$ this leaves width factors $O(\rho^{-2})$ post and pre and $O(\rho^{-1})$ fixed and complementary. In particular there is a match for each ratio bounded away from 1 in this small-error range. For $\varepsilon>1/16$ we do **not** extrapolate the peak constant. Uniform sharp behavior as $\rho\downarrow0$ remains unresolved; the three-point example does not prove any such rate loss is necessary.

## 6. Direction conditioning and time order

These two extensions change the sequence of input vectors, not the menu or accounting conventions. They illustrate why neither the terminal zonotope nor a vague “rank two” label controls the answer.

### Near-parallel columns: determinant to the first power

Take blocks with columns $(1,0)/T,(1,\eta)/T$, where $0<\eta\le1$, still $T=2n$. In the regime $0<\varepsilon\le\min(\eta/512,\sigma/2)$, $0<\sigma\le1/8$, the following orders have **absolute constants independent of** $\eta$. Write
$$
 G=T^2\eta/\varepsilon^2,\qquad K_x=\lceil1/(2\sigma)\rceil,\quad
 K_y=\max(1,\lceil\eta/(4\sigma)\rceil).
$$

| Protocol | Width order |
|---|---:|
| None | $G$ |
| Pre or best fixed (first axis) | $G/K_x$ |
| Fixed second axis or complementary | $G/K_y$ |
| Post | $G/(K_xK_y)$ |

Proof: each pair realizes the rectangle $[3/4,5/4]\times[\eta/4,3\eta/4]$ divided by $T$; choose $v=Ty/\eta$, $u=Tx-v$. Subtract its lower corner. In (2) take $\beta=1/2$, $h=32\varepsilon/T$, $N_1=\lfloor T/(512\varepsilon)\rfloor$, $N_2=\lfloor T\eta/(512\varepsilon)\rfloor$. For $j\ge\lceil n/2\rceil$ we have $B_j\ge(1/8,\eta/8)$ componentwise. The room and spacing conditions hold. If $n\ge2$ there are at least $T/6$ such cuts before the end; widths at most $N_1N_2/8$ on all of them would force gain at least $(7/8)(32/6)\varepsilon>4\varepsilon$. For $n=1$ use the last rectangle's area divided by $4\varepsilon^2$. All floors are of arguments at least two. Thus no-read cost is $\Omega(G)$. The full ranges are $1,\eta/2$ and the lift divides by the counts in the table: a pre label may use the larger number, but complement may be bounded by the smaller one. This keeps the determinant factor $\eta$, not $\eta^2$ as with a square-only bound.

For upper bounds use the same streaming lattice as Section 1. Full widths are $O(T/\varepsilon)$ and $O(T\eta/\varepsilon)$; replace any directly sensed coordinate by its short residue when that is cheaper. Complement keeps a full sum and **either** a short second-coordinate residue or the full second coordinate, whichever is cheaper. For the former, subtract the $x$ receipt from the cached sum to identify $y$, or use the $y$ receipt directly, just as in Section 1. This proves every entry. If $\eta/2\le2\sigma$, complement actually equals no-read: all $y$ readings have a common value, forcing $x$ diameter at most $2\varepsilon$ within each label; the other query then forces $y$ diameter at most $2\varepsilon$. In this thin regime postselection gains at most a constant factor over pre, while complement can be costlier by order $1/\sigma$.

### Same endpoint set and equally long vectors, different peak cost

Let $u=(3,4)/5$, $v=(4,-3)/5$, and take $n$ copies of each divided by $T=2n$. Compare alternating $u,v,\ldots$ with $u,\ldots,u,v,\ldots,v$. Both have exactly the zonotope $[0,1/2]u+[0,1/2]v$. For $\varepsilon\le1/64$ their no-read peaks are respectively
$$
 \Theta(T^2/\varepsilon^2)\quad\text{and}\quad\Theta(T/\varepsilon^2).
$$

The alternating pair fits the same small square as before (absolute unscaled determinant 1), so Sections 1–4 apply. For the grouped order, accumulate the first scalar coefficient to error $\varepsilon/8$ with mesh $\varepsilon/(4T)$, then **after its last increment** requantize it to mesh $\varepsilon/4$ for $O(1/\varepsilon)$ labels. Accumulate the second coefficient at the original fine mesh while retaining the coarse first one. The resulting coordinate errors are below $\varepsilon$. The last first-axis update can compute and write the coarse code in the same transition.

Conversely, transform each no-read coordinate pair back to $u,v$ coefficients, costing error at most $7\varepsilon/5$ per coefficient. Fix $m=\lfloor1/(8\varepsilon)\rfloor+1$ first-coefficient values at spacing $4\varepsilon$ in $[0,1/2]$, each with a fixed realizing prefix. At every second-phase time $j$, the $m$ pools of reachable labels are disjoint: a common label and common suffix would confuse the preserved first coefficient. Write $w_{ij}$ for their sizes, $\sum_iw_{ij}\le W$. For a fixed prefix the last $n$ loads estimate the second coefficient. The scalar [harmonic inequality, §2](https://github.com/20171806011/EM-FloatFormer/blob/bed8f552ebfb10ca8655f390244bd838de5ec3f5/research/causal-weighted-stream/README.md) gives
$$
 7\varepsilon/5\ \ge\ \frac14\sum_{j=1}^n \frac{1}{T}\frac{j}{j+w_{ij}-1}.
$$
Average over $i$, use convexity of $1/(1+2w/n)$ and retain $j\ge n/2$ to obtain $7\varepsilon/5\ge 1/[16(1+2W/(mn))]$. Rearrangement gives $W=\Omega(n/\varepsilon^2)$ on the stated range. With the same fixed $\sigma=1/8$, the two orders for **each** noisy menu follow by the constant-factor lift and the option to ignore readings. The system must retain order information, for example the masses and conditioning of consecutive input blocks; no formula of the terminal set and multiset of directions alone can match within a universal factor.

## 7. Reproduction and limits

Run `bash replay.sh` here with:

* Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and `leanchecker` on PATH;
* built [mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and all dependency directories as absolute entries in `LEAN_PATH`;
* Python 3.12 (tested 3.12.16), no optimization or third-party modules.

`RotatingLower.lean` checks the determinant, explicit input word and whole-label two-step implication (`pair_word`, `pair_step`); closed-bin saturation and persistence (`lift_step`); finite witness scoring and aggregation for arbitrary changing alphabets (`finite_test`, `lifted_test`, `selected_cuts`); and the numerical constant including the small-horizon case (`block_lower`). Theorems `incident`, `read_sparse`, `pre_thin` and `comp_thin` derive the precise terminal implications from a readout rule. `zero_suffix`, `one_axis_lower` and `two_axis_lower` carry those set obligations to the state-count necessity, allowing label-dependent axes. `short_chain` checks the fallback induction. The full axiom transcript in `LEAN.txt` uses only subsets of `propext`, `Classical.choice` and `Quot.sound`. Compilation used `lean --trust=0 -DwarningAsError=true`, and kernel replay is recorded in `CHECKER.txt`.

**Written bridges, not claimed as kernel facts:** converting raw hardware histories to reachable sets and the public change of frame, the full range bound and choice of $K$, matching algorithms as summarized here, the many-broad-cuts substitution beyond the checked finite inequality, variable-block union via prior work, order and conditioning corollaries, and the fallback component counts. The Lean statements have explicit fiber hypotheses, not a formalized executable implementation of an entire physical observer. There is no global priority claim.

`check.py` verifies 8,100 rational pair words, 729 nonvacuous constant checks, and all 1,024 two-label update tables for a three-step binary restriction at 11 closed noise levels. Across the 11,264 table/noise pairs, 3,752 are post-feasible. Their 52,528 reachable refined class/input images are single-valued. These finite tests **do not** prove the continuum rate. A separate nonuniform alphabet fixture forces different axes on different labels of the *same* table: $T=3$, input maxima $3/4,1,1/4$, each symbol zero or maximum, $\sigma=1/12,\varepsilon=1/24$. Retain the first bit, test equality with the second bit, ignore the third. The unequal cell requires $x$ and the equal cell $y$; this rules out treating that policy as a globally fixed probe. It is not a comparison with reoptimized fixed-probe policies. See `EXACT.json` for all records. No chips, randomization, probabilistic noise, hidden-state perturbations or power measurements are inferred.

