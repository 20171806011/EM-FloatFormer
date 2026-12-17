# When one structural bit is allowed to be wrong: sharp read, address and upload scales

**Scope.** This is the stochastic successor of the one-target structural-oracle experiment. Error is measured separately for every fixed input, randomisation uses ordinary local/private coins, and costs are worst-case. The structure device never sees or reports the missing data bit. The point of the model is to distinguish three different deficits that look identical when a device simply displays one reply bit.

Let \(q\) go through the integers, \(N=q(q-1)\), \(g=q-1\), and keep \(0<\varepsilon<1/2\) fixed. Write
\[
  \delta=1-2\varepsilon,\qquad c_\varepsilon=-\tfrac12\ln\delta.
\]
Assume at most **one** structure bit. With the other budgets relaxed in each row, the optimal hard resource expenditures are
\[
\begin{array}{rll}
\text{live reads }r_*&=N-(2c_\varepsilon+o(1))q,&
  \text{arbitrary structural predicate; post-reply reads permitted},\\
\text{address occurrences }A_*&=N/2-(c_\varepsilon+o(1))q,&
  \text{parity-subset oracle, full reads allowed},\\
\text{uploaded bits }b_*&=N-(c_\varepsilon+o(1))q\log_2q,&
  \text{arbitrary structural predicate, full reads allowed}.
\end{array}
\]
A single explicit protocol achieves the three **orders of savings simultaneously** with the narrower parity-subset interface. These separate leading constants are not asserted to be jointly achievable. The upload result concerns an explicit description in bits, not an uncharged set selector: even fixed positive error saves only a sublinear part of the upload needed by a one-reply protocol. Its sharp constant permits a large fixed public codebook; we also give a simple charged-seed code achieving the same order without that codebook.

## 1. Task and cost model

A fixed stored group parity is \(m_0\in\{0,1\}\). The structure device knows an arbitrary \(g\)-element mate set \(S\subseteq[N]\). The reader can inspect an arbitrary live vector \(x\in\{0,1\}^N\) only by actual reads. The target is
\[
  y=m_0\oplus\bigoplus_{j\in S}x_j.
\]
This is the fixed-archive \(q\)-group family: given the other erased bits, every pair \(S,x\) can coexist with the same complete vector of stored group parities. Slot identification is public/fixed, and any separate metadata cost remains outside this result. In a parity-subset query on \(U\), the device returns \(|S\cap U|\bmod2\); the broader interface permits any one Boolean predicate of \(S\), given a chosen descriptor. It has no direct access to \(x,y,m_0\). The reader may inspect live bits before and/or after the sole reply. Repeated actual reads can use cached values and do not help. Address occurrences \(A\) upper-bound \(|U|\) for the single parity action. Uploaded description \(b\) bounds the bits arriving at the structure device before its reply. With hard budget \(b\), framing allows at most \(2^b\) distinguishable packets; an input-dependent delay, response suppression or packet length is not a free symbol. A chosen payload-independent codebook or Hamming check matrix is installed in advance, not a random transcript shared at no cost. We do not assume a compressed descriptor is the default on an interface that requires a literal address list.

The error requirement is \(\Pr(\hat y\ne y\mid x,S)\le\varepsilon\) for **every** fixed \(x,S\); it is not Bayesian. The lower bounds use legitimate averages against arbitrary fixed-input guarantees. The structure reply itself is noiseless unless the policy chooses to randomise it. An external sensor that emits a noisy copy of the actual lost data bit is a different experiment.

Use \(\chi_x(S)=(-1)^{\sum_{j\in S}x_j}\) after removing the known \(m_0\). A success probability \(\ge1-\varepsilon\) is sign correlation \(\ge\delta\). Constants and bits are counted as stated even if the reader needs no reply on some private histories; those histories can be represented by a dummy constant reply.

## 2. Two finite mathematical identities

For \(S\) uniform among \(k\)-subsets of a size-\(u\) universe and a fixed difference set of size \(d\), define
\[
 K_{u,k}(d)=\mathbf E(-1)^{|S\cap D|}
     =\binom uk^{-1}\sum_j(-1)^j\binom dj\binom{u-d}{k-j}.
 \tag{1}
\]
In particular \(K_{N,g}(N-d)=(-1)^g K_{N,g}(d)\). This is a normalised binary Krawtchouk value.

**Uniform rare intersection.** If \(u=\Theta(q^2)\), \(d,k=O(q)\) and \(u\) is bounded below by a fixed multiple of \(q^2\), then
\[
 K_{u,k}(d)=e^{-2kd/u}+o(1)
 \tag{2}
\]
uniformly in these ranges. Indeed the binomial expansion of \((-1)^H=(1-2)^H\) for the hypergeometric count \(H\) gives \(\sum_{\ell\ge0}(-2)^\ell (k)_\ell(d)_\ell/(\ell!(u)_\ell)\), where the parentheses are falling factorials. For each fixed \(\ell\) the coefficient differs uniformly by \(o(1)\) from \((-2kd/u)^\ell/\ell!\): expand fixed falling factorials after normalising \(k,d\) by \(q\) and \(u\) by \(q^2\). All terms are bounded by \(C^\ell/\ell!\) for a fixed \(C\), including the tails, since for nonzero terms \(\ell\le\min(k,d)=O(q)\). This proves (2) without assuming \(k,d\to\infty\) individually.

**Large folded distances.** Take \(d\le N/2\). Generate a uniform \(g\)-set by starting with \(g\) random disjoint pairs (a uniform permutation supplies the pairs) and choosing one point from each with independent fair bits. Conditional on the pairs, the product has mean zero if any pair has one point in \(D\) and the other outside. If \(d>2g\) and \(N-d>2g\), every step, regardless of earlier pairs, has mixed probability at least \(2(d-2g)(N-d-2g)/N^2\). Thus the absolute value in (1) is at most \(\exp[-2g(d-2g)(N-d-2g)/N^2]\). In particular for \(Cq\le d\le \eta N\) it is at most
\[
 \exp[-2(1-2/C)(1-\eta-o(1))d/q],
 \tag{3}
\]
and for \(\eta N\le d\le N/2\) at most \(\exp[-\gamma_\eta g]\) for some constant \(\gamma_\eta>0\). Here \(g/N=1/q\) exactly. Formula (2) governs \(d/q\) on every fixed compact interval. To bound a supremum over all folded distances, take \(C\) sufficiently large and then use (3) and the final bound; no monotonicity of the signed polynomial is assumed.

## 3. How much reading can one reply prevent?

**Converse with adaptive after-reads.** Sample \(X\) uniformly and \(S\) uniformly and independently. Fix the reader's coin tape for analysis and condition on its entire prefix up to the sole reply. The predicate packet is now fixed; any remaining \(X_T\) is still uniform and independent of \(S\), with \(T\) the coordinates not actually read. Indeed decisions and stopping in this prefix use only previously read values and the tape, and its inverse image is exactly a cylinder. This is why no pre-read location assigned by the policy constitutes a free observation of \(S\).

For this prefix, even granting all of \(X_T\) after the reply, the two possible deterministic outputs define functions \(D_0,D_1:\{0,1\}^{T}\to\{-1,1\}\). The policy's choice of which bits to read after seeing the reply is included in these functions. Conditional on each \(S\), the reply may choose between these functions, but cannot depend on \(X_T\). With \(J=S\cap T\), expected sign correlation has magnitude at most \(|\widehat D_0(J)|+|\widehat D_1(J)|\); the already known \(X\) coordinates contribute only a sign. The empty-\(J\) contribution is at most its probability, and for \(J\ne\varnothing\) each exact intersection has probability at most \(g/N\) (choose any element of \(J\)). By orthogonality of cube characters and Parseval, \(\sum_J\widehat D_b(J)^2=1\) for both output functions. Cauchy–Schwarz gives the bound
\[
 \delta\ \le\ \frac{\binom rg}{\binom Ng}+2\sqrt{g/N}
 \tag{4}
\]
after averaging over prefixes/private coins. A two-branch choice can still help at finite \(q\); (4) does not assume it away. Note the averaging over live strings is only for this converse, not the achievement criterion.

**Direct protocol.** Uniformly skip \(t\) coordinates, actually read the remaining \(N-t\), and give each skipped value an independent private fair guess. Ask the parity query indexed by the approximate live ones. For every fixed \(x,S\), the answer is exact when \(S\) avoids the skipped set and is fair when it does not. Hence its pointwise correlation is exactly \(\binom{N-t}{g}/\binom Ng\). The seed for those guesses is not sent free: the sent predicate can be explicitly described by its mask, cost relaxed in this row. For \(t=O(q)\) the ratio is \(e^{-t/q}+o(1)\) uniformly on compact \(t/q\), by taking logs of the product over \(i=0,\ldots,g-1\) of \(1-t/(N-i)\). In the converse the same product is at most \(e^{-t/q}\), first giving \(t=O(q)\) at fixed \(\delta\). Then (4) matches the protocol to first order: \((N-r_*)/q\to-\ln\delta\).

## 4. How many actual addresses must a parity predicate touch?

**Converse.** Fix a balanced live vector \(x\), and grant it in full. With a chosen parity query \(U\), once the reader's tape is fixed its answer is either a constant sign, the reply, or its negation. Over uniform \(S\), its correlation in absolute value is at most \(|K_{N,g}(d)|\), where \(d\) is the folded Hamming distance between \(x\) and \(1_U\); the constant options correspond to \(U=\varnothing\). If \(|U|\le A=N/2-a\), then both the distance to \(x\) and to its complement are \(\ge a\). An average of such options cannot exceed the biggest absolute value. Equations (2)–(3) imply, for each fixed \(a/q\to\lambda\ge0\),
\[
 \limsup_{q\to\infty}\max_{a\le d\le N/2}|K_{N,g}(d)|\le e^{-2\lambda}.
\]
They also rule out \(a/q\to\infty\): first handle all \(d\ge Cq\) by (3) with \(C\) arbitrarily large. Thus any achieved hard saving must obey \(\limsup a/q\le c_\varepsilon\).

**Matching two-colour controller.** Let \(w_0=N/2-s,w_1=N/2+s\) be the sizes of the two live-value classes (in either order). If \(w_0\le A\), send the smaller class exactly, interpreting a zero-class reply via the known parity of \(g\). Otherwise \(0\le s<a\); from a chosen class \(i\) uniformly delete \(h_i=w_i-A>0\) locations, then send the remainder. Choose the two classes with probabilities \(p_i\) so that \(p_0h_0/w_0=p_1h_1/w_1=\alpha\), i.e.
\[
  \alpha=\frac{a^2-s^2}{aN-2s^2}\le a/N .
\]
Writing \(g_i=|S\cap{\rm class}\ i|\), the conditional correlation is \(K_{w_i,g_i}(h_i)\). By (2) it is \(e^{-2g_i h_i/w_i}+o(1)\) uniformly over all fixed \(x,S\) when \(a=O(q)\). Averaging over the two colours and applying convexity of the exponential gives correlation at least \(e^{-2\alpha(g_0+g_1)}-o(1)\ge e^{-2a/q}-o(1)\). Take \(a/q<c_\varepsilon\) with a fixed margin, then let the margin shrink after the limit. Always choosing one orientation merely because it is smaller misses this sharp constant around balanced inputs. Actual selection instructions can take a full mask here; uploaded cost is relaxed only in this row.

## 5. Sharp lower bound on the uploaded packet

Grant the full \(x\) and arbitrary predicates of \(S\); a lower bound here applies to parity-only actions and costly live reads too. A message \(j\) fixes a response bias \(h_j(S)=\mathbf E[(-1)^{\rm reply}\mid j,S]\) with \(|h_j(S)|\le1\). For a known \(x\) and message, a reader can respond with either signed reply, a constant sign, or a mixture of these. This remains true conditioned on \(x,j\) for fresh/private reader coins: the response distribution depends solely on \(j,S\) and the device's independent randomness. After averaging over uniform \(S\), each \(x\) must therefore correlate by at least \(\delta\) in absolute value with some \(h_j\) or with the constant function. Define
\[
 f_h(x)=\binom Ng^{-1}\sum_{|S|=g}h(S)\chi_x(S).
\]

**Even-moment domination.** For any positive integer \(\ell\),
\[
 \sum_{x\in\{0,1\}^{N}} f_h(x)^{2\ell}
 \ \le\  \sum_{x\in\{0,1\}^{N}} |K_{N,g}(|x|)|^{2\ell}
 \ =:\ Z_\ell .
 \tag{5}
\]
Expand the left in \(2\ell\) mate-set indices. Summing the product of their characters over \(x\) cancels the term unless each coordinate occurs an even number of times; on each surviving term the coefficient, a product of numbers in \([-1,1]\), is at most 1. Setting all \(h(S)=1\) attains the right hand side. This rules out concentrating a random response's large correlations much more efficiently than the all-plus polynomial. It is stronger in this sparse regime than applying only the second moment to the communication matrix.

**The needed high moment.** Fix \(\kappa>0\), take \(\ell=\lceil(1+\kappa)q\ln q/4\rceil\), and write \(d=\min(|x|,N-|x|)\). Then \(Z_\ell=\exp[o(q\ln q)]\). Here are details of the split, so the result does not extrapolate a fixed-\(d\) approximation across the whole cube:
1. For \(d\le Cq\), (2) gives \(\ln|K_{N,g}(d)|\le-2d/q+o(1)\) uniformly for fixed \(C\). Also \(\ln\binom Nd\le d\ln q+O(q)\) uniformly in this region, by the bound \(d\ln(eN/d)\) and \(d\ln(q/d)\le q/e\). The log of each weighted shell is at most \(-\kappa d\ln q+o(q\ln q)\), uniformly including \(d=0\); summing \(O(q)\) shells preserves the bound.
2. For \(Cq\le d\le\eta N\), choose \(C\) large and then \(\eta>0\) small enough that \((1+\kappa)(1-2/C)(1-\eta)>1\). Now (3) gives a strict margin beating \(\ln\binom Nd\le d(\ln q+O(1))\). This range adds at most \(\exp[o(q\ln q)]\).
3. For \(\eta N\le d\le N/2\), the bound \(e^{-\gamma_\eta g}\) raised to \(2\ell\) beats the full \(2^N\) multiplicity, since \(g\ell=\Theta(N\ln q)\). Folding doubles multiplicity at most. The \(x=0\) term is 1.

Consequently each packet response bias, including the constant option, covers at most
\[
  \#\{x:|f_h(x)|\ge\delta\}
   \le \delta^{-2\ell}Z_\ell
   =\exp\big[(1+\kappa)c_\varepsilon q\ln q+o(q\ln q)\big].
\]
The at most \(2^b\) upload labels and one constant option cover all \(2^N\) payloads. Letting \(\kappa\downarrow0\) via the resulting limsup bound proves \(\limsup (N-b_*)/(q\log_2q)\le c_\varepsilon\). No free codebook permutations or receiver-visible random tape are needed in the actual construction. As a check on the lower argument, even allowing a public random tape would not improve this leading term: choose a tape giving at least the average correlation on uniform \((x,S)\) (or arbitrarily close), then a constant fraction of \(x\)'s attains correlation at least any fixed \(\delta'<\delta\) for that tape. Apply the same bound to this fraction and let \(\delta'\uparrow\delta\). The stated protocol model uses private coins.

## 6. Matching upload upper, and an explicitly efficient alternative

**Sharp coefficient with an installed codebook.** Fix \(0<\eta<c_\varepsilon\) and Hamming radius \(t=\lfloor(c_\varepsilon-\eta)q\rfloor\). For a word \(z\) uniform on the size-\(V=\sum_{j=0}^t\binom Nj\) ball about any \(x\), and every fixed \(S\), the incidence of erroneous parity is at most \(\varepsilon-\gamma\) for a constant \(\gamma>0\) and sufficiently large \(q\). This is (2) applied to each possible difference weight \(d\le t\). Select a list of \(M=\lceil K_\gamma N 2^{N}/V\rceil\) independent uniform words for the public codebook. For each \(x\), the number of list entries in its ball is binomial of mean at least \(K_\gamma N\). Given which entries lie in the ball, they are independent uniform there. A binomial lower-tail bound for the nearby count and the conditional Hoeffding bound for the bad fraction show that the chance that any fixed pair \(x,S\) has no neighbours or more than an \(\varepsilon\)-fraction of bad neighbours is \(e^{-\Omega_\gamma(K_\gamma N)}\). There are at most \(2^{2N}\) pairs. For sufficiently large fixed \(K_\gamma\) a single list is simultaneously good for all pairs, by a union bound. This list is fixed once, not re-sampled or charged as a private tape.
 
Now use private coins to pick one nearby entry uniformly and send its index. The device evaluates the parity of that entry on \(S\), not the target data bit. This is a parity-subset action on the entry's live ones, with address budget relaxed. The hard upload is at most \(\lceil\log_2 M\rceil=N-\log_2 V+O_\gamma(\log N)\). Since \(t=\Theta(q)\), \(\log_2 V=t\log_2q+O_\eta(q)\) by bounding from the largest binomial term, with an extra at most \(t+1\) terms. Letting \(\eta\downarrow0\) proves the coefficient. This achievability statement optimises upload bits only: storing and searching the codebook is generally expensive. It is not a claim about optimal compute or working memory.

**No giant codebook, still the same order.** Select the least positive \(m\) with \(2^m\ge g/\varepsilon_0\) for some fixed \(\varepsilon_0>0\), set \(L=2^m-1\), and use \(k=\lfloor N/L\rfloor\) complete blocks, with leftover bits copied unchanged. Declare the check matrix with columns all nonzero \(m\)-bit vectors; basis-vector columns are the omitted check positions. The reader samples a uniformly random \(m\)-bit syndrome \(\sigma\) once. In each block flip the position indexed by old syndrome XOR \(\sigma\), if nonzero. Upload \(\sigma\) **once**, the \(L-m\) free bits per complete block, and the leftover bits. The device reconstructs each compressed block from its free bits and syndrome and computes one parity on \(S\). Each given coordinate within a block is flipped with probability exactly \(2^{-m}\); independence across blocks is unnecessary for the pointwise union bound. Error is at most \(g2^{-m}\le\varepsilon_0\), and \(\le k\) coordinates are ever changed. With at least one complete block the hard upload is \(N-(k-1)m\). For large \(q\), \(k=\Theta_{\varepsilon_0}(q)\), \(m=\Theta(\log q)\), and the saving is \(\Theta_{\varepsilon_0}(q\log q)\). This uses standard perfect Hamming-block geometry, with one charged syndrome reused across blocks, and does not claim the sharp coefficient.

## 7. Simultaneous achievable savings, endpoints and limitations

To implement all three orders at once, take \(t_r=t_a=\lfloor\varepsilon q/32\rfloor\), \(A=N/2-t_a\), and choose the compressed block encoder with \(\varepsilon_0=\varepsilon/16\). Actually read \(N-t_r\) coordinates selected uniformly and fill the others with zeros; for any fixed \(S\), this changes the desired parity with probability at most \(g t_r/N\). Switch to the smaller colour of this approximation if needed and record the known complement-parity correction locally. If its weight exceeds \(A-k\), uniformly delete ones down to \(A-k\), leaving space for the encoder's at most \(k\) flips. For large \(q\), \(k\le\varepsilon q/15\); if deletion occurs, the initial smaller weight is \(>A-k\ge N/3\), and at most \(t_a+k\) are deleted. Thus deletion hits \(S\) with probability at most \(3g(t_a+k)/N\). Apply the paid-seed encoder to that resulting vector; its added error is at most \(\varepsilon/16\) for each possible prior state. The summed pointwise error is strictly below \(\varepsilon\). The reconstructed word's ones form the actual advertised parity set of size \(\le A\); the device has no additional payload information. In this protocol actual reads save \(t_r\), addresses save \(t_a\), and upload saves \((k-1)m\). The three constants in the table are separate optima, and an address interface that insists on writing each raw address would have different upload accounting.

At \(q=2\), the single pre-agreed membership/size-one parity test identifies the mate; one true read after it and zero upload are enough at zero error. With \(\varepsilon<1/2\), no strategy without any actual read can learn an arbitrary mate bit, and without any structural information a differing two-bit payload leaves two opposite answers possible. No extrapolation of the fixed-\(\varepsilon\) asymptotics to \(\varepsilon=\varepsilon(q)\) is claimed. More replies can drastically change the picture: the exact support ordinal protocol from the deterministic model still uses \(\lceil\log_2\binom Ng\rceil\) structure bits and only \(g\) actual reads. Our results are not a universal five-resource characterisation, nor do they apply unchanged to correlated RF errors, public uncontrolled environment randomness, expected budgets, or an action that returns a noisy actual data value.

## 8. Independent arithmetic and replay

Run the standard-library finite audit and Lean 4.19.0:
~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 action_error_audit.py > replay.json
cmp action_error_audit.json replay.json
lean -t 0 ActionError.lean
~~~

The preregistration is in **ACTION_ERROR_PREDICTIONS.md**. The audit cross-checks an exact weight recurrence against signed hypergeometric sums; enumerates all 32,768 sign predicates for the \(q=3\) even-moment tests plus small biased fixtures; certifies the exact \(q=3\) address risk values \(1/2,1/2,1/3,0\) at caps 0,1,2,3; and tests the explicit 228-bit packet versus the 240-bit raw block on 12 payloads, 50 supports, all 64 seeds. The 6-bit seed is part of 228; 222 is the erroneous free-seed count. For \(\varepsilon=0.2\) at \(q=128\), the exact skip-and-guess scheme saves 65 reads; its Fourier converse only rules out savings above 109 at this size. An address cap saving 30 addresses achieves a worst-case risk about 0.18880; saving 38 would force risk at least about 0.22555 on the balanced-payload mixture. The terminal \(q=192\) logarithmic moment proxy fell to about 0.01362. These are exact/synthetic checks or labelled numerical proxies, not fitted evidence for the asymptotic proof, and no reception, training or hardware experiment was run. Lean formalises four local algebra steps: bounded signed products, termwise filtering, fair-guess parity, and the fixed packet charge. It does not formalise the full probability, Fourier or asymptotic arguments.

Relation to prior work: the binary Krawtchouk identity and level orthogonality are standard coding-theory tools (MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, ch. 5). The explicit order-optimal alternative uses [Hamming's classical codes](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x). The direction and one-bit response restriction differ from generic communication comparisons, e.g. [Nisan and Wigderson, *Rounds in Communication Complexity Revisited*](https://doi.org/10.1137/0222016). Here the specific claim is the three sharp constants in the fixed one-target resource experiment and the joint-order controller, not newness of its individual Fourier, coding-theory or concentration tools.

