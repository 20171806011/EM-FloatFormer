# How much paired lineage certifies a shared error?
## An exact retained-bits versus late-audit frontier

**Scope.** Finite, deterministic, zero-error calibration. No physical measurement, training, population generalization, or empirical calibration claim. This is a storage and testing result for *matched records*, not a two-read control policy or a bound obtained by propagating channel drifts. The later channel is revealed, not selected. The mathematical novelty of individual coding ingredients is not claimed.

**Result in one example.** There are 922 batches. Each record has exactly one wrong reference row out of 40 in every batch, so both channels report exactly 97.5% accuracy. Is it true that at most one batch changed its error location? For this class the exact number of retained bits with zero, one, two, or three *late* lineage lookups is respectively **922, 913, 904, 896**. Three lookups fixed before the later data arrive still require **919** retained bits, as do three late lookups with an affine retained tag. The region is not inferred from two percentages. It comes from a converse for every decision tree and a single implementable encoder and verifier per budget that work for all later records.

### 1. Experiment and accounting

For each of $n$ matched batches there are $T\ge2$ reference rows with trustworthy labels. Each channel has exactly one error among the same two **named** candidate rows in every batch; the other $T-2$ are correct. The error locations are $x_i,y_i\in\{0,1\}$ for the early and late records. All early/late batch marginals report $1-1/T$ accuracy. With $d=|x\oplus y|$,

$$
\#\text{shared errors}=n-d,\qquad
\#\text{errors in the XOR of the two binary answers}=2d.
$$

These counts follow batch by batch. At $T=40$ either no errors or 5% XOR errors are possible, even with the same late word $y$ and all the same marginal reports. Replacing XOR by the indicator of an error in both answers gives the same threshold problem, with direction reversed. The coupling matters even for rare marginal errors.

* The encoder sees $x\in\mathbb F_2^n$ before $y$ and emits one reliable tag of at most $2^b$ states. It may process the whole early word. This is **persistent** memory, not a streaming work-space bound.
* The verifier sees the tag and arbitrary later $y\in\mathbb F_2^n$. It may request at most $q$ single matched bits of the early archive, choosing addresses from its information so far. Address and answer interfaces are fixed; no arbitrary functions of the archive, additional identifiers encoding $x$, or side information about the hidden locations are provided. The external archive is a separate resource, **not** free retained memory. Without such an archive set $q=0$. An oracle call requires trustworthy correspondence of the two batch identities.
* The certification task is $[d\le t]$, $0\le t<n$, for **every** pair $(x,y)$. A false claim and an unwarranted rejection are both errors. For a fixed design one may require a menu of thresholds after reveal; a single-tag construction below covers a whole interval. It does not return the exact distance for every pair unless requested by design.
* No distribution, IID assumption, numerical confidence interval or physical re-observation is implicit. Randomness with zero error and worst-case budgets cannot help: finitely many pairs allow fixing a seed outside the union of the null error events. Positive-error hashing is different (§7).

Write $b^*(n,q,t)$ for the minimum bits and $V(n,u)=\sum_{j=0}^{u}\binom nj$ with out-of-range binomial coefficients zero. Put $r(n,q)=\lfloor\log_2 V(n,q)\rfloor$.

### 2. Main theorem (clean replies)

1. For every proper threshold, $b^*\ge n-1-r(n,q)$. When $V(n,t)$ is odd, **$b^*\ge n-r(n,q)$**. The latter bound works for every translate of **any** odd-cardinality mismatch mask, not only Hamming balls.
2. For $n=29\cdot 2^m$, even $m\ge10$, and **each** $0\le t\le 2^{m-3}=n/232$, equality in the odd bound holds simultaneously for $q=0,1,2,3$. For each $q$, one tag and decoder suffice for the whole threshold interval. The savings $r(n,q)$ are $0,m+4,2m+8,3m+11$ respectively. There is no use of adaptive reads *within* the verification phase in these constructions. Selecting them after $y$ is essential.
3. For those instances an affine tag, even with adaptive reads, requires exactly $n-q$ bits. The same is true of arbitrary tags if all calls are executed before $y$ (or if their addresses are irrevocably fixed before $y$). For any proper threshold $q=0$ costs exactly $n$.
4. For every fixed $0\le\rho<1/4$, all $t\le\rho n$ and $1\le q=o(n)$, uniformly,
$$
b^*(n,q,t)=n-q\log_2(n/q)+O_\rho(q).
$$
This is a first-order **savings** theorem, not an exact finite formula. Section 6 gives its generalization to adversarial replies.

Finite clean instantiations (the third row uses $m=10$):

| $n$ | admissible $t$ | $q=0$ | $q=1$ | $q=2$ | $q=3$ |
|---:|---:|---:|---:|---:|---:|
|124|0, 1|124|118|112|not asserted|
|922|0, 1|922|913|904|896|
|29,696|0 through 128|29,696|29,682|29,668|29,655|

### 3. Converse

**Odd translate mask.** Fix any tag cell $D$. For a mismatch set $A\subseteq\mathbb F_2^n$ put $f_y(x)=[x\oplus y\in A]$. On $D$ each $f_y$ is computed by some depth-$q$ binary decision tree. The tree and addressed coordinates may differ for every $y$ and every cell. Over $\mathbb F_2$ its split at index $i$ is $p_0+x_i(p_0+p_1)$; multilinearize using $x_i^2=x_i$. Thus each restriction is in the restriction of degree-$\le q$ polynomials, a space of dimension at most $V(n,q)$.

If $|A|$ is odd, for every $z$,
$$
\bigoplus_{a\in A} f_{z\oplus a}(x)=[x=z].
$$
Indeed, the left side counts ordered pairs $a,b\in A$ with $x\oplus z=a\oplus b$ modulo two. Off-diagonal pairs cancel under exchange and the diagonal contributes precisely when $x=z$. This is a rank argument, **not** an algorithm spending $|A|$ queries. Consequently the restrictions span every function on $D$, so $|D|\le V(n,q)$. Counting cells gives $2^n\le2^b V(n,q)$; integer rounding yields the bound. In the scaled family $(1+z)^n=(1+z^{2^m})^{29}$ modulo two, giving odd $V(n,t)$ for all $t<2^m$. By Pascal recursion,
$$
V(n,1)=n+1,\quad 2V(n,2)=n^2+n+2,\quad 6V(n,3)=n^3+5n+6.
$$
Substitution gives the stated floors; the third is close but strict since $29^3=24389<6\cdot 2^{12}=24576$ and the lower-order terms fit for $m\ge10$.

**Affine obstruction.** Any affine tag of $b$ bits has a nonempty affine fibre of dimension $k\ge n-b$. In its $k$ free binary coordinates every addressed bit is affine. The split argument still bounds the degree by $q$ over $\mathbb F_2$, hence $2^k\le V(k,q)$ and $k\le q$. This step needs the odd-mask hypothesis; see §7. For early-only calls, the tag together with the transcript is an at-most-$b+q$ bit summary (pad after stopping; earlier addresses are recoverable from the deterministic rules and responses). It must separate every $x,z$: if $d(x,z)>t$, use $y=x$; otherwise, for $1\le d(x,z)\le t$, flip $t+1-d(x,z)$ of their agreeing coordinates starting at $x$. Their answers now differ. This also treats early addresses fixed independently of $y$ even if later the verifier ignores some responses. No private information may be carried in a free address list. Storing a prefix and reading the remaining $q\le n$ bits meets both restrictions.

**Even masks: a real-rank fallback for balls.** This is a separate written proof. Over $\mathbb R$, the translate matrix of a Hamming ball is diagonalized by the Walsh characters $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$, orthogonal by flipping a coordinate in the symmetric difference. Its eigenvalue at level $r=|S|$ equals $V(n,t)$ at zero and otherwise
$$
\lambda_r=[z^t](1-z)^{r-1}(1+z)^{n-r}.
$$
Indeed the signed weight enumerator is $(1-z)^r(1+z)^{n-r}$ and cumulative summation divides by $1-z$. Put $N=n-1$. On the $N$-cube the sum of all characters of degree $t$ takes value $\lambda_{j+1}$ at weight $j$; summing it over one-bit neighbors multiplies it by $N-2t$. Hence
$$
(n-r)\lambda_{r+1}+(r-1)\lambda_{r-1}=(n-1-2t)\lambda_r,\qquad 1\le r\le n
$$
with absent terms omitted. Since $\lambda_1=\binom{n-1}t>0$, adjacent levels cannot both vanish, by recurrence backwards. Pair the characters as $S,S\cup\{1\}$ for $1\notin S$: at least one member of each of the $2^{n-1}$ pairs contributes rank, and the empty/singleton pair contributes **two**. Equivalently the weighted rank is $\sum_{i=0}^{n-1}\binom{n-1}{i}([ \lambda_i\ne0]+[\lambda_{i+1}\ne0])$. It is not an unweighted level count. On each cell the row restriction has dimension at most $V(n,q)$ by the real decision-tree formula $p_0+x_i(p_1-p_0)$. Summing over cells proves $2^b V(n,q)\ge2^{n-1}+1$ and the asserted integer lower bound.

### 4. Matching construction: syndrome tiling with private addresses

Choose a rank-$r$ binary linear map $\sigma:\mathbb F_2^n\to\mathbb F_2^r$. Its nonzero columns are confined to $D$ address coordinates. For each syndrome $s$ choose a **distinct** $q$-subset $J_s$ of addresses whose column XOR is $s$. Let $L_s$ be its binary indicator, followed by a payload $P_s$ in zero-column coordinates and zero padding. Pick payloads of pairwise distance at least $\max(0,2t_{\max}-1)$; the distinct equal-weight indicators already differ in at least two positions. Thus all leaders have distance $>2t_{\max}$.

* **Encode:** $z=x\oplus L_{\sigma x}$ lies in $\ker\sigma$. Store its $n-r$ nonpivot bits; a fixed invertible minor recovers exactly the pivot bits. This nonlinear tag does not retain $x$ or the syndrome separately.
* **Reveal:** from the tag and $y$, recover $z$. There is at most one $s$ with $|y\oplus z\oplus L_s|\le t$. If none, reject.
* **Audit:** request exactly the addresses of $J_s$. Accept if and only if $x_i\ne z_i$ for all these $i$. Indeed every member of the cell is $z\oplus L_u$, and $J_s\subseteq J_u$ forces $s=u$. Conversely the actual matching word passes. This is a common online verifier for all $y$, not an independently chosen codebook per late word.

The addresses are **logical positions in the early word**, not extra stored copies. The payload is part of each leader used to transform a tag; its coordinates are still arbitrary bits of the input. There is no assumption that the real data already form a codeword.

**One read.** Use all $2^r$ columns, zero included, and singleton markers.

**Two reads.** In four seed bits use the seven classes $0,1,2,4,8,15,0$. Among the first six the 15 unordered pair XORs are the 15 nonzero labels; the two distinct zero classes make zero. With $K=\mathbb F_{2^k}$, $k\ge3$, give the classes distinct slopes $a_j\in K$. Replace class $j$ by all columns
$$
(B_j,u,a_j u),\qquad u\in K .
$$
For each chosen seed pair, its two unknown field elements solve the last two coordinates uniquely by the nonzero slope difference. Thus $r=4+2k,D=7\cdot2^k$.

**Three reads.** Use the 23 binary columns given by the coefficients of
$X^i\bmod(X^{11}+X^9+X^7+X^6+X^5+X+1)$, $0\le i<23$. There are exactly $1+23+253+1771=2048$ sums of at most three distinct columns; the finite certificate in **audit.py** checks all are distinct. Append three separate zero classes, making every chosen subset a triple by zero padding. This is a binary Golay-type seed; the polynomial check is self-contained. For $k\ge5$ lift 26 classes by
$$
(B_j,u,a_j u,a_j^2 u),\qquad u\in K .
$$
Each chosen triple gives an invertible Vandermonde matrix since its slopes are distinct. Thus $r=11+3k,D=26\cdot 2^k$. These maps are surjective because the constructions hit every syndrome.

**Parameter ledger.** For 124, use $D=64,112$ respectively, with $k=4$ for the latter. For 922, use $D=512,896,832$, with $k=7,5$ respectively in the last two cases. For both sizes the payload is the $r$-bit syndrome itself. For the scaled family write $p=2^m$: the three choices have $D=16p,28p,26p$ (the last two use $k=m+2,m$). All leave at least $p$ coordinates.

**Positive fractional tolerance.** Let $h=m/2$, $Q=2^h$, hence $p=Q^2$. Pad $r\le3m+11\le9h$ bits into nine coefficients over $\mathbb F_Q$, in a fixed binary basis, and evaluate the corresponding polynomial of degree at most eight at all $Q$ field elements. For each value $v$ write the $Q$ binary inner products $\langle v,u\rangle\bmod2$ over all $h$-bit $u$. Distinct payloads have distance at least $(Q-8)Q/2\ge3p/8>2t_{\max}$ by the polynomial root bound and the balanced nonzero linear function. This closes all finite and infinite family claims. The finite-field and coding arguments are written, not Lean instantiations.

### 5. Decoder versus existence

Enumeration of all syndromes is a valid finite proof but is not used to decode the 41-bit example. **audit.py** uses the following bounded-distance procedure on $y\oplus z$.

* For the small instances enumerate the received payload and its one-bit changes; this covers every possible payload at distance $\le1$.
* For the scaled instances, find the nearest binary inner word at each of the $Q$ points, breaking ties by symbol index. If its distance is $d_i$, assign reliability $w_i=\max(0,1-4d_i/Q)$. Erase positions with $w_i\le\theta$ for each distinct $0\le\theta<1$ occurring among these reliabilities, also trying zero.
* To see why one trial succeeds when the payload is close, consider $\theta$ uniform on $[0,1)$. If the nearest symbol is correct, its expected contribution to erasures plus twice unerased errors is $1-w_i$; if wrong it is $1+w_i$. Both are at most $4e_i/Q$ for true inner distance $e_i$: in the wrong case $e_i\ge\max(d_i,Q/2-d_i)$. The expected total is at most $4t/Q\le Q/2<Q-8$. A tried threshold therefore allows correction of errors and erasures.
* On $R\ge9$ retained points solve for a monic polynomial $E$ of degree $u=\lfloor(R-9)/2\rfloor$ and a polynomial $N$ of degree at most $u+8$ with $N(a)=v_a E(a)$ at all retained points. With at most $u$ incorrect symbols a locator exists (multiply by an arbitrary monic extra factor if needed). Every solution gives $N=fE$ because this equality holds at $R-u>u+8$ points. Require exact division, valid zero padding and the **full** Hamming distance test. Then still check the private addresses. Neither candidate decoding nor the full distance test alone is sufficient.

The code keeps integer reliabilities and uses polynomial-basis arithmetic, no float tolerances. Decoder workspace, field operations and latency are not optimized in the memory frontier.

### 6. Adversarially imperfect lineage and first-order savings

This section is a **written** extension except for the formal clean-depth reduction for lies and a separate small symbol-code check. Allow $k$ wrong binary replies and $e$ flagged erasures in up to $q$ attempts, both worst-case. Repeated requests are allowed; budgets count replies, **not** permanent missing coordinates or a corrupted tag. Put $h=(q-2k-e)_+$.

**Clean-prefix bound.** Erase the first $\min(e,q)$ calls. Then answer the next $h$ calls truthfully. If two possible old words with the same tag and the same current transcript require opposite decisions, at most $2k$ calls remain. Couple the continuations: answer the first at most $k$ of them using the first word and the rest using the second word. The same replies are consistent with both worlds, each with at most $k$ lies, even for adaptive calls. This contradicts correctness. Hence the answer is already a function of the clean prefix. Erasures in this proof can be supplied as internal constants; a depth-$h$ clean decision tree suffices. All converses therefore apply with $h$ in place of $q$. If $h=0$, exactly $n$ bits are necessary. For $q=2k+e+1$, repeat the single selected lookup and take a majority of the nonerased answers. This transfers the exact one-call costs to that endpoint.

**Asymptotic matching construction.** Fix $0\le\rho<1/4$, $t\le\rho n$, $1\le q=o(n)$. Then for clean or imperfect replies the minimum bits are
$$
n-h\log_2(n/q)+O_\rho(q).
$$

For the lower bound use $V(n,h)\le(\mathrm e n/h)^h$ for $1\le h\le n$, obtained by weighting the binomial expansion at $h/n$, and $h\log_2(q/h)=O(q)$. For $h=0$ the exact result above applies.

For the upper bound choose a fixed $0<c<1-4\rho$, $a=\lfloor\log_2(cn/q)\rfloor$ (positive for large $n$). Allocate $q$ address blocks of $2^a$ positions, leaving $L\ge(1-c)n$ payload positions. Let $d_0=2k+e<q$. We construct a binary linear map from $r'=\max(0,ha-q)$ bits to $q$ blocks of $a$ bits in which every nonzero codeword differs from zero in at least $d_0+1$ blocks. Indeed at most $2^q 2^{a d_0}$ words have at most $d_0$ nonzero blocks. A random binary check map of $q+a d_0$ rows kills each nonzero word with probability $2^{-q-a d_0}$, so the expected number of bad nonzero kernel words is **strictly** below one (zero is excluded). Use any $r'$-dimensional subspace of a good kernel; if $r'=0$ simply store $x$.

For each syndrome use its codeword as a list of one address per block. Define the binary syndrome columns by embedding the $a$-bit address in its own block, zeros elsewhere, then applying a fixed linear left inverse of the code encoder. The selected columns XOR to the desired syndrome. Give the leaders binary payloads of distance $>2t$. To see these exist, $2t/L\le 2\rho/(1-c)<1/2$, and greedily deleting one ball of radius $2t$ per chosen word leaves capacity at least $2^L/V(L,2t)=2^{\Omega_\rho(n)}$. Here $V(L,2t)\le 2^{L H_2(2t/L)}$ follows by weighting the binomial sum at success probability $2t/L$ (at zero it is one), and $r'=o(n)$. Use the same canonical tag and candidate test as before. On the candidate's $q$ markers accept at most $k$ nonerased disagreements. A true candidate always passes; a false one has at least $2k+e+1$ discrepant markers before corruption and at least $k+1$ left after corruption. Thus $n-r'$ bits suffice. Since $a=\log_2(n/q)+O_\rho(1)$, this proves the formula. The asymptotic code is an existence result, not an efficiency assertion or the decoder of §5.

### 7. Failure controls and interpretation

* The volume converse alone need **not** be tight. Exhaustive decision-tree feasibility followed by exact partition search on $n=4,q=1$ gives four cells, two bits for $t=0$, but six cells, three bits for $t=1$. The same odd-mask lower bound in both cases is two bits. For $n=4,q=2,t=1$ the optimum is three cells, two bits (largest cell six, versus volume eleven). The small oracle permits repeated reads; a useless query can be deleted.
* The affine obstruction does not extend unchanged to even masks. For $n=3,t=1$ retain $x_1\oplus x_2$. The tag and $y$ tell whether the first two mismatch bits agree. If they agree, read the first position to decide the majority; if they disagree, read the third. One bit and one late lookup suffice, versus two retained bits for a precommitted lookup. The exhaustive oracle confirms optimality.
* Without paired lookup access and without an informative tag, even complete early/late marginal reports leave the parity failure unresolved. Conversely these budgets do **not** imply a linear lower bound for ordinary statistical estimation: for a fixed pair independent of a public random seed, a random binary linear hash of $x$ with $\lceil\log_2(V(n,t)/\delta)\rceil$ bits lets a decoder compare against all near words of $y$. There is no false negative and a far pair has a false-positive probability at most $\delta$ by a union bound. This random guarantee is not simultaneous in adaptive choices of $y$ after seeing the hash. Exact matched-record certification is the object proved here.

### 8. Verification map and reproduction

| Component | Evidence and limit |
|---|---|
| Odd-mask convolution and lower bound | **Lineage.lean**: `delta`, `all_fit`, `reads_poly`, `cell_bound`, `audit_lower`, `audit_bits`. Explicit enumeration of a polynomial family proves its cardinality bound; there is no rank assumption. |
| Hamming specialization | `ball_spec`, `ball_length`, `ball_nd`, `hamming_spec`, `vol_odd_dyadic`, `small_windows`, `scaled_windows`, `hamming_lower`, `dyadic_converse`. The dyadic converse covers all $t<2^m$, not an upper bound over this larger interval. |
| Matching upper | `audit_upper`, `exact_witness`, `weight_separated`, `hamming_optimal` prove sufficiency/optimality **conditional** on offset code, bit range, distance and private markers. The field dictionaries, systematic minor, marker and payload instantiations are written + CPU, not a fully formal existence proof of every code. |
| Timing and affinity | `transcript_injective`, `affine_fibre` for odd masks. The elementary linear-algebra reduction to an affine fibre and the all-threshold early argument are written. |
| Robustness | `couple`, `robust_to_clean`, `corrupt_lower` for $k$ lies on binary replies. Flagged erasures, the majority endpoint, real Walsh rank and asymptotic coding are written, not kernel claims. |
| Scope of verification | 79 named Lean statements, Lean 4.36.0 / Std only. **verify.py** checks pinned binaries and source exclusions, compiles at trust zero, checks declaration dependencies against only standard axioms, runs normal and fresh kernel replay. **kernel.log** is the observed status and dependency record. |
| CPU | **audit.py** requires only Python, tested with CPython 3.12.16. **audit.json** is the deterministic result. Exact combinatorial and field operations; seeded test vectors are coverage, not new sampled observations. |

From this directory with the official Linux x86-64 Lean 4.36.0 binaries first on PATH:

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py > /tmp/lineage-audit.replayed.json
cmp audit.json /tmp/lineage-audit.replayed.json
python3 -B verify.py > /tmp/lineage-kernel.replayed.log
cmp kernel.log /tmp/lineage-kernel.replayed.log
```

**Observed CPU controls.** Five exhaustive small decision/partition searches. Eight constructed parameter cells; 646 end-to-end verifier invocations, 400 accepts and 246 rejects; 164 of the rejects would have been falsely accepted by trusting the candidate alone. These counts are deliberately constructed tests, **not frequencies**. The $n=124$ cases check all leaders (64, 4096) and all 8,388,576 within-design unordered pairs; both minimum distances equal three. Large dictionaries are checked by seed coverage, slope-basis inversion, rank, payload and end-to-end probes, not exhaustive traversal of $2^{41}$ leaders. The Walsh check covers all 666 thresholds for $1\le n\le36$ including 3,586 direct character sums for $n\le8$. A separate five-call, one-lie, one-erasure symbol marker test over 16 symbols runs 7,936 difference/corruption combinations; it is not an exhaustive test of the asymptotic construction.

**Background.** For the classical Golay code family see the [Sage coding reference](https://doc.sagemath.org/html/en/reference/coding/sage/coding/golay_code.html) and [GUAVA coding reference](https://gap-packages.github.io/guava/doc/chap5_mj.html). For the related private-subcube combinatorics see [Ellis, *Irredundant Families of Subcubes*](https://arxiv.org/abs/1003.2960). The displayed finite seed is checked directly; the results above use no unverified classification or external optimality table. A full prior-art survey is outside this package.
