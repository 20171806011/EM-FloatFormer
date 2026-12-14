# Compiling quadratic packets: cut rank, live workspace, and counted passes

## 1. The resource model

A packet consists of independent uniform bits $Z=(Z_i)_{i=1}^N$. Its public descriptor is a simple undirected graph $G$ on labeled vertices with lexicographically listed edges and a public vector $\lambda\in\mathbb F_2^N$. The nominal predicate is the parity of active edges, with an optional affine part,
$$
 f_G(Z)=\bigoplus_{\{i,j\}\in E(G)}Z_iZ_j \oplus \lambda\cdot Z.
$$
A hidden independent $\mathrm{Bernoulli}(\rho)$ bit with $0<\rho<1/2$ is XORed into this predicate to give the queried truth. The complete data reference sees the same packet, not the hidden flip; its Bayes risk is $\rho$. A controller that errs with probability $e$ on the nominal predicate has risk $\rho+(1-2\rho)e$. Thus every nominal error result below transports to a strict noise-floor model.

The packet's order is fixed publicly before data arrive. The *atomic* controller can treat the packet as a whole and seal its exact nominal bit. For nonconstant $f_G$ this one persistent bit is necessary and sufficient at Bayes risk. The question here is implementation of that transition.

In the *implemented* controller the raw input is a read-only serial tape in the declared order, one bit per position. There is a fixed number of complete scans, possibly padding unused scans by inert operations. Rewinds go to the left end; all positions are traversed even if a gate block ignores a bit. No random access to an input bit, compound query about a block, mutation of input, or data-dependent timing conveys information. All data-dependent state crossing any input-bit boundary is limited to $S$ bits. The current input bit is available just while its fixed gate block is being executed; any value retained beyond it counts in $S$. The read position and scan number are deterministic public counters. A uniform driver storing these and its gate pointer explicitly needs $O(\log(Np+2))$ control bits. We distinguish these predictable counters from live data and account separately for bit operations, code size and offline compilation. For a lower bound we allow arbitrary local computation, random transitions and independent public coins. For the upper bounds every operation is explicit.

Neither the graph nor an arbitrary truth table comes as a private packet. The uniform offline compiler takes a canonical graph descriptor and a chosen order; the **size and construction of its read-only code are bounded**. An online graph-learning problem, an adaptive random-access machine and a computation using order/time as mutable state are different models.

## 2. Exact one-pass cut theorem and a uniform compiler

Fix a cut $P\mid F$ with a read prefix $P$ and future $F$. Write the packet as $x,z$, with $x\in\mathbb F_2^{|P|}$ and $z\in\mathbb F_2^{|F|}$. Let $M=G[P,F]$ over $\mathbb F_2$, $r=\mathrm{rank}(M)$, and $B_P$ the polar form of the internal prefix polynomial $q_P$. In this section $q_P(0)=q_F(0)=0$. The residual is
$$
 f(x,z)=q_F(z)\oplus \langle \ell(x),z\rangle\oplus c(x),\qquad
 \ell(x)=x^\top M,\quad c(x)=q_P(x).
$$
The bit $c$ is identified by the zero suffix. Subtracting it off, unit-vector suffixes identify every coefficient of $\ell$. Thus the number of distinct pairs $(\ell,c)$ is the exact number of necessary state labels at the cut. If a pair agrees, every common next bit gives equal successor residuals. Consequently the maximum of these counts over all cuts is achieved **simultaneously** by one controller, not independent optimizations of cuts. Full support of the uniform law implies zero expected nominal error has no exceptional inputs; independent random seeds cannot beat the bound, since almost all fixed seeds must be correct on every word.

**Exact label count.** Let $U=\ker(x\mapsto\ell(x))$. If $B_P|_{U\times U}\ne0$, every fiber of $\ell$ contains both offsets, giving width $2^{r+1}$. In fact
$$
 q_P(x+k)\oplus q_P(x)=q_P(k)\oplus B_P(x,k),\qquad k\in U.
$$
Nonzero polarization on $U$ makes that restriction nonlinear, hence nonconstant, on each translated fiber. Otherwise $q_P|_U$ is linear and $B_P(x,k)$ depends only on $\ell(x)$ for $k\in U$. A linear section $s(\ell)$ computes it, and a fiber has just one offset iff
$$
 B_P(s(\ell),k)=q_P(k) \quad\text{for every basis vector }k \text{ of }U .
$$
These are affine linear constraints on $r$ coordinates. If inconsistent put $D=0$; if consistent of rank $d$ put $D=2^{r-d}$. The exact number of labels is $2^{r+1}-D$. For instance $f(x_1,x_2,z)=x_1 z\oplus x_1x_2$ has rank 1 but exactly three labels at the cut. All quantities are obtained by Gaussian elimination over explicit graph rows. No enumerable family of policies is needed to obtain the count.

**Succinct implementation.** Put $r_*=\max r$ at cuts of the prescribed order. Maintain the $r$ coefficients of $\ell$ in a deterministic row basis (pivots from fixed-order elimination), padded to $r_*$ bits, and the offset $c$. When the bit at vertex $v$ is $a$:
1. Accumulate $c\leftarrow c\oplus a(\ell_v\oplus\lambda_v)$. The value $\ell_v$ is a known linear combination of the old coefficients. Implement this as a sequence of addressed XORs and controlled two-bit products into the **same** offset register.
2. Drop coordinate $v$ from $\ell$ and express the result in the next public row basis. Add $a$ times the public row of $v$ restricted to the remaining suffix.

The latter update is a fixed linear map on the padded coefficient vector followed by a conditional XOR. For an explicit square matrix $A$ (possibly singular), elimination on both sides gives $LAR=D$, where $D=\mathrm{diag}(I_k,0)$ and $L,R$ are products of elementary row/column swaps or binary additions. To evaluate $A$ in place, apply $R^{-1}$, clear the last coordinates, and apply $L^{-1}$. Each linear operation is a swap (three bit XORs), an addressed XOR, or a clear. The elementary columns act with transposed destination/source when evaluated on the live column of coefficients. The construction uses $r_*+1$ live data registers, the current input bit and $O(1)$ scratch gates. Its $O(N(r_*+1)^2)$ elementary instructions can be explicitly listed, with $O(\log(N+2))$ bits per address. Elimination and serialization take polynomial offline time and storage. A deterministic driver counts its counters as above, with ordinary indexed bit registers, or performs deterministic work-tape head travel at a polynomial time overhead. There is no instruction of the form “compute the optimal next state” or “apply this arbitrary matrix in one step.”

Since the exact width at a cut is at least $2^r$, these $r_*+1$ data registers are within one bit of the exact one-pass data-state optimum before fixed-control overhead. An exponential list of labeled residual states is not needed for this compiler. We do not claim every nonlinear residual family admits a succinct encoding.

## 3. A robust converse for counted scans

At a cut of rank $r$, let $H_{x,z}=(-1)^{f(x,z)}$. Its rows for $x,x'$ have inner product zero unless $M^\top(x+x')=0$, by cancellation of a nonzero linear character in $z$. Inside a kernel coset the rows agree up to the prefix signs and have squared norm $2^{|F|}$. Hence $HH^\top$ has rank-one blocks of size $2^{|P|-r}$, with top eigenvalue $2^{N-r}$, and $\|H\|=2^{(N-r)/2}$. In particular, for a rectangle $A\times B$ and a sign function $b:B\to\{-1,1\}$,
$$
 \left|2^{-N}\sum_{x\in A,z\in B} b(z) H_{x,z}\right|
 \le 2^{-r/2}\sqrt{\mu(A\times B)},
 \tag{1}
$$
by the Euclidean norm bound. This accounts for a decoder whose output is **not** constant under a transcript.

Fix all independent policy and decoder randomness. In a $p$-scan streaming program, a party knowing the bits on each side of the cut can run each visit to its side, handing the other the $S$ live bits on exit. There are $p$ forward transfers and $p-1$ returns. Only the finite live data state is passed; the public phase and program are shared and the parties already know their own portions of the input. The final right-side computation reads its own input, so its answer sign is a function of its local input and the transcript. Each transcript cell is a rectangle: once the sequence of messages is fixed, the left constraints depend only on left input and the right constraints only on right input. The number of nonempty rectangles is at most $L=2^{(2p-1)S}$. The partition is disjoint. Summing (1) and using $\sum_{j=1}^L\sqrt{\mu_j}\le\sqrt L$ bounds the observable correlation. The same bound holds averaged over all independent seeds. Thus
$$
 1-2e\le 2^{((2p-1)S-r)/2}.
 \tag{2}
$$
In particular for $e<1/2$ the resource requirement is
$$
 (2p-1)S\ \ge\ r+2\log_2(1-2e).
$$
For an error tolerance $\delta$ over Bayes risk use $e\le\delta/(1-2\rho)$. At fixed advantage the loss in rank is only an additive constant; there is no extra output-bit charge. Letting a party see its full local data is a relaxation, not an oracle used by an implementation. If scans can make uncounted seeks across the cut the conclusion need not hold.

## 4. Two canonical families

### 4.1 Matching: nearly exact space/scan frontier

Use edges $(i,n+i)$, $i=1,\ldots,n$, on the canonical packet $x_1\cdots x_n y_1\cdots y_n$. The nominal predicate is the mod-2 dot product and the middle cut has rank $n$.

Partition the indices in order into $2p-1$ chunks of length at most $b=\lceil n/(2p-1)\rceil$, allowing empty suffix chunks. At half-scan visit $j$ (starting at 1), first combine a retained chunk $j-1$, when present, with the matching bits in this half, XORing the result into a single parity bit. Read in chunk $j$ for the next visit, when present, reusing the work buffer. The incoming chunk is consumed before the outgoing one arrives because chunk indices are in sorted order in both halves. This gives $S\le b+1$ with exact streaming gates and $2np$ input-position visits. For $p=1$, accumulate in the first buffer position as soon as its matching bit is consumed; the exact one-pass bound is $S=n$. The chunk program may store the indices explicitly with $O(\log(np+2))$ counters. Alternatively use a fixed list of update gates, whose indices never depend on data.

Thus at Bayes risk (2) and this program differ by at most one data bit for every $n,p$. At fixed positive advantage, as $n$ grows, they give $S=\Theta(\max\{1,n/p\})$, with slope controlled to additive constants in the $n/p$ regime. Full serial scan time is at least the number of visits, giving a time/workspace obstruction for this tape order. Interleaving the two halves would remove the linear-space requirement. The model does **not** assert that dot product intrinsically requires linear space irrespective of access order.

### 4.2 Grid: a gap under every fixed one-pass order

Use the side-$m$ square grid with its canonical labeled vertex set and nearest-neighbor adjacency; $N=m^2$. Any order has a cut after $\lfloor N/2\rfloor$ positions. Let $k$ rows contain both a prefix and a suffix vertex. If $k\ge m/4$, these rows give at least $m/4$ horizontal crossing edges. If $k<m/4$, each color has a whole row: otherwise one color could have at most $km<N/4$ vertices, contradicting the half split. Every column then crosses between the colors at least once. This gives at least $m$ vertical crossing edges in that case.

In a crossing bipartite graph of maximum degree $\Delta$, greedily keep an edge and delete every remaining edge incident to a neighbor of either endpoint. One kind of deletion costs at most $\Delta^2$ edges on each side. The resulting induced matching therefore has at least $|E_{\mathrm{cut}}|/(2\Delta^2)$ edges. Its endpoints exhibit an identity submatrix of the crossing adjacency, giving rank at least $m/128$ for the grid ($\Delta=4$). Row-major order has at most $m$ prefix vertices incident to any cut (an unfinished row and appropriate vertices of the previous row), so rank at most $m$. From §§2–3, at Bayes risk and even at any fixed positive advantage, the best fixed one-pass order needs $\Theta(m)=\Theta(\sqrt N)$ data bits for a single outgoing bit. This avoids relying on a deliberately bad order or on an incompressible random graph.

## 5. An exact one-bit obstruction even with unlimited fixed rereads

The bound (2) loses force with many access rounds. The matching example retains a stronger exact one-bit obstruction. With $S=1$ and **any** fixed, finite schedule of raw bit reads, the best nominal error on $n$ uniform pairs is
$$
 e_n^{(1)}=\frac12\left(1-\frac{n+1}{2^n}\right),\qquad n\ge0.
 \tag{3}
$$
To prove it, fix independent random choices. At every microstep the update of the work bit for each observed bit value is either a permutation (identity or flip) or a reset (a constant). If there are no possible resets, the output is affine in the input bits. An affine output on $\mathrm{IP}_n$ has correlation at most $2^{-n}$: for any affine masks $u,v$,
$$
 \left|\mathbb E[(-1)^{x\cdot y\oplus u\cdot x\oplus v\cdot y}]\right|
 = 2^{-n}
$$
because summation over $y$ leaves only $x=v$. Allowing a constant output phase changes only the sign.

Otherwise take the last *potential* reset position. On the half of inputs where it does reset, the suffix consists only of permutations, leaving an affine function on that literal slice. This slice removes a matched interaction up to an affine term; the remaining IP on $n-1$ pairs still has uniform independent bits. Conditioning in addition on the unused partner bit cannot improve the affine upper bound $2^{-(n-1)}$. If both possible inputs reset at that step, the same bound applies to both halves. If one value does not reset, condition on the literal and its unused partner on that half: the restricted fixed program still has one bit, and the target is IP on $n-1$ pairs up to an affine term. Appending fixed toggles implements an affine adjustment in a single bit, so the best achievable correlation is at most $a_{n-1}$ for the smaller challenge. Therefore on all inputs the correlation is at most $a_n=(2^{-(n-1)}+a_{n-1})/2$, with $a_0=1$. This also bounds the no-reset case, and averaging over seeds preserves it.

For equality, set $s=0$ and for each $i=1,\dots,n$ first read $y_i$ and update $s\leftarrow s\oplus y_i$, then read $x_i$ and update $s\leftarrow s\wedge x_i$. On $x_i=0$ it outputs zero, with correlation $2^{-(i-1)}$ against the remaining true dot product, and on $x_i=1$ the new $y_i$ term cancels in the correlation, giving $a_{i-1}$. This realizes the recurrence and solves to $a_n=(n+1)2^{-n}$. On canonical sequential scans it can be performed by ignoring intervening bits and using at most $n+1$ full scans (consume $y_i$ in scan $i$, then $x_i$ in scan $i+1$). This is an unrestricted-reread optimum; it is not claimed to attain (3) at every prescribed smaller pass count. A bit of free scratch surviving from read to read, adaptive input addresses, or a timing choice carrying data would leave the model and invalidate the one-bit converse.

## 6. Generalizable inference, and its boundary

The whole-packet seal optimizes persistent information but leaves a computational assumption uncharged. In this model, **the geometry of restrictions is also the geometry of implementation**: exact suffix polynomials give the minimal cut labels; linear coordinates and a bounded-degree update make them polynomially compilable; and the same crossing rank controls robust correlation for limited access passes. This is a concrete sufficient condition for a nearly state-optimal, explicitly executable transition.

The rank obstruction depends on the actual access interface. It is not a complexity lower bound on unrestricted RAM, nor a proof that all near-optimal finite controllers have succinct transitions. More general response books may lack a compact parameterization, efficient update, or a cut spectral certificate. A genuinely broader theorem would relate canonical residual representations to efficient **update maps**, including their access cost, and prove a comparable bound in a specified uniform machine family. Counting latent states or giving an exponential transition table alone does neither. The packet model is synthetic; no physical measurements were made.
