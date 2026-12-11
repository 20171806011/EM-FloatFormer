# When every one-coordinate audit passes: the physical stream and its proxy

**Q11/Q12, synthetic diagnostic.** Five physical bits and five aligned proxy bits
feed an unknown monotone reader. It correctly reports the physical majority on
**all 192 packets** where the streams differ in at most one position. On an
independent fair stress test, one fixed passing reader can still be wrong on
**372 of 1,024 packets**. No passing reader can do worse. Counting all packets
on which *some* reader can fail would give 432, not 372. Conditional on the
832 unaudited packets alone, the sharp rate is 372/832 (44.71%).

There is a second surprise: **20 deliberately chosen packets** suffice for exact
certification in this example, provided three pairs can be varied independently
at once. Test diversity, not just test count, matters.

## What the audit can claim

Write the physical and proxy ones as subsets $x,y$ of $[n]$. The specified answer
is $f(x)=1\{|x|\ge t\}$, $1\le t\le n$. The reader $F(x,y)$ is deterministic,
Boolean and nondecreasing in **all** bits under componentwise inclusion. This
is a structural assumption on the full product, not something inferred from
passing the audit. A source-only change can choose any diagonal input $(x,x)$.
An independent fixture can additionally break up to $w$ aligned pairs, in
either direction. Passing means exact agreement on the *entire* menu
$D_w=\{(x,y):|x\triangle y|\le w\}$. Width is simultaneous discordance, not
the number of changed bits across a succession of packets.

We test functional equality to $f(x)$, not which wires a circuit internally
reads. The product domain describes a declared synthetic interface. A real
fixture with coupled states needs its own feasible menu and a defensible target
domain; no assertion is made that an arbitrary off-diagonal input is a physical
waveform. If the only deployment inputs are diagonal, error there is already
zero. This is not a measurement of a neural host.

## 1. Exact certification and the two envelopes

For **any** menu, the necessary and sufficient packets are

* $(x,\varnothing)$ for every $|x|=t$;
* $(x,[n])$ for every $|x|=t-1$.

These are the minimal true and maximal false vectors. Every positive lies
above a required one and every negative below a required zero. Omitting even
one permits flipping just that answer while preserving monotonicity. Thus,
on the all-correct transcript, not even adaptive exact testing can omit any of
the $\binom nt+\binom n{t-1}=\binom{n+1}t$ packets. The diagonal supplies none.
The sharp full-product width is $\max(t,n+1-t)$. This uses the classical
[boundary viewpoint for monotone functions](https://repub.eur.nl/pub/55247);
the risk question below is different from enumerating a boundary.

Set $a=|x\cap y|$, $d=|x^c\cap y^c|$. Under $D_w$ the least and greatest
passing readers are

$$
L=1\{|x|\ge t,\ a+w\ge t\},\qquad
U=1-1\{|x|<t,\ d+w\ge n+1-t\}.
$$

Indeed a positive subpacket needs at least $\max(0,t-a)$ nonshared physical ones.
When feasible, take the common ones and add only the requisite physical ones,
leaving the proxy on the common set. Complementation proves the dual claim.
Both formulas are monotone and pass. In particular, a single clipped reader

$$
G=L\lor (f(y)\land U)
$$

also passes. It follows the proxy only where the menu has not settled the
answer. It need not be the unique optimizer.

## 2. The sharp risk of one reader, not many

**Theorem.** Let $n=2t-1$, $X$ uniform on the cube, and $Y$ independent of
$X$ with *any* law. For every fixed $y$ put $m=\min(|y|,n-|y|)$. The same
reader $G$ maximizes the number of errors on **each** fiber $y$. The count is

$$
C(n,m,w)=\sum_{a=0}^{\min(m,t-w-1)}
\binom ma\sum_{j=t-a}^{n-m}\binom{n-m}{j},
$$

with empty sums zero. Hence the worst risk over passing readers is
$2^{-n}\mathbb E[C(n,\min(|Y|,n-|Y|),w)]$. The law is a stress test, not
an assumption about field data.

**Proof.** First take $|y|=m<t$, so $G=L$ on this fiber. Its errors are
precisely positive $x$ with $a+w<t$, giving the stated count. To see why
a reader that also makes false positives cannot improve on it, split the
coordinates into $A=y$, a set $B$ of $m$ outside coordinates, and the remaining
$r=n-2m$ coordinates $C$. Let $b$ be the number of **zeros** on $B$ and $c$
the number of ones on $C$. Thus $|x|=m-b+a+c$.

A false positive needs $d+w<t$ by $U$. Since both $x,y$ are negative in
this case, $a-d=|x|+|y|-n<0$. Also $b\le d$. Therefore **every** possible
false positive is inside the square $a+w<t,\ b+w<t$. Outside it, $G$ is
already pointwise worst: a correct positive of $G$ is forced, and no
negative can be turned into a false positive.

Inside the square $G=0$. The difference of error counts (errors of $G$
minus errors of $F$) is $+F$ at a positive input and $-F$ at a negative
one. Group count triples by swapping $a,b$ and reflecting $c\mapsto r-c$.
All four entries, counting multiplicities, have equal combinatorial weight
$\binom ma\binom mb\binom rc$. Choose representatives with $a\le b$ and
$c\le r-c$. Use the **same** independent uniform orderings of the three
blocks for all four packets: ones are prefixes on $A,C$ and zeros are a
prefix on $B$. This gives uniform samples in each count class and couples

| counts | output | physical label |
|---|---:|---|
| $(a,b,c)$ | $p$ | 0 |
| $(b,a,c)$ | $q$ | $e$ |
| $(a,b,r-c)$ | $s$ | $1-e$ |
| $(b,a,r-c)$ | $z$ | 1 |

The opposite cardinalities sum to odd $n$, and $p\le q,s\le z$ by inclusion.
The total signed difference is either $(q-p)+(z-s)$ or $(s-p)+(z-q)$, both
nonnegative. Average over orderings and sum the orbits (when $a=b$, divide
the duplicated sum by two). This proves the fiber bound with **no symmetry
assumption on the reader**. For $|y|\ge t$ complement both streams and negate
the output: the class is preserved and $G$ is self-dual. This finishes the proof.

For independent fair streams the exact risks are:

| pairs | width 0 | width 1 | width 2 | width 3 | first zero |
|---:|---:|---:|---:|---:|---:|
| 3 | 1/2 | 7/32 | 0 | 0 | 2 |
| 5 | 1/2 | 93/256 | 51/512 | 0 | 3 |
| 9 | 1/2 | 30815/65536 | 21869/65536 | 8747/65536 | 5 |

For five pairs at width one, $C$ is 16, 16 and 9 for $m=0,1,2$.
Thus $2(16+5\cdot16+10\cdot9)=372$. At fixed $y=0$ the risk remains
$1/2$ for every $w<t$: the distribution of the proxy matters.

## 3. Scale and limits of extrapolation

For independent fair streams the exact formula is equivalently
$2\Pr(|X|\ge t,|Y|<t,a<t-w)$. Since $a$ is binomial with parameters
$(n,1/4)$, the risk tends to $1/2$ for $w/n\to\rho<1/4$ and to zero for
$\rho>1/4$, although exact certification still requires about $n/2$.
At $w=n/4+s\sqrt n+o(\sqrt n)$, it tends to

$$
2\Pr(Z_1>0,Z_2<0,Z_1+Z_2+Z_3<-4s)
$$

for independent standard normals. Indeed the three per-position signs
$2X_i-1,2Y_i-1,(2X_i-1)(2Y_i-1)$ have mean zero and identity covariance.
Apply the multivariate central limit theorem to their normalized sums;
four times $a-n/4$ is the sum of these signs. The limiting boundaries have
zero mass. At $s=0$ the limit is **1/4** by the symmetry
$(Z_1,Z_2,Z_3)\mapsto(-Z_2,-Z_1,-Z_3)$ inside the quadrant.

**Dependence breaks the finite optimizer.** If $Y$ independently flips each
bit of fair $X$ with probability $1/10$, the replay gives, at $n=63,w=1$,
risks $0.211585\ldots$ for $L$ and $0.194050\ldots$ for $G$. Both pass.
Do not use the independent-fiber optimum here.

There is still a sharp asymptotic split for fixed flip probability
$0<q\le1/2$. Common ones and common zeros each have mean $n(1-q)/2$
and binomial marginals. For $w/n\to\rho>q/2$ the two envelope tails
both vanish. For $\rho<q/2$, $L$ misses almost all positives. No increasing
reader can exceed risk $1/2$: conditionally on $X$, generate $Y_i$ by
thresholding independent uniforms with success probability $q+(1-2q)X_i$.
With the uniforms fixed, $F$ is increasing in $X$. Its mean across a uniform
layer of given $|X|$ is nondecreasing by the random-prefix coupling. Hence
its mean on the positive half is at least its mean on the negative half,
proving the bound. The correlated critical window is not resolved here.

## 4. Arbitrary finite menus and independent checks

For a known monotone target, remove proposed errors that individually
contradict the audited labels under order propagation. Join a remaining
potential false positive to a remaining potential false negative whenever
the former packet is below the latter. Simultaneous errors are possible on
a proposed subset iff it is independent in this bipartite graph. Indeed,
put the audited labels and the requested wrong labels together. If no prescribed
1 lies below a prescribed 0, the upward closure of the ones works; otherwise no
monotone completion exists. Thus nonnegative weighted worst risk is the
maximum independent-set weight, not total unresolved mass. This is a
constrained use of the standard [violation-graph idea, Theorem 2.1](https://arxiv.org/pdf/1204.0849),
not a novelty claim for graph duality.

For each fixed proxy, the replay computes an upper bound by unit-weight
bipartite matching: each disjoint conflicting pair costs at least one error
opportunity. The proposed global reader meets it on all 1,252 tested fibers.
The program separately branches over **all** monotone completions through
three pairs, including 1,225 passing readers at $n=3,w=1$. It checks 78
threshold/width cases (167,784 packets) by cube propagation, not by a sample.
Exact larger entries in [EXACT.json](EXACT.json) use the derived formula,
not exhaustive enumeration.

## 5. Relation to prior project questions

The [Stage 10 donor audit](https://github.com/20171806011/EM-FloatFormer/blob/4de215cb4fa461aedec3ce6b8e84b3edea78d9f0/research/dec09_q11_stage10_archive/README.md)
showed why holding one status bit need not isolate a physical edit. The
[fixed-width evidence-set study](https://github.com/20171806011/EM-FloatFormer/blob/ccaa19676b4827e374c8c6fcf0ea5a73c36bf87b/research/dec09_evidence_sets/README.md)
identifies sufficient subsets through a joint bit; the
[matched-view study](https://github.com/20171806011/EM-FloatFormer/blob/657ab9e81e986ffc7218c430d0fbcb8235f159ff/research/dec09_crossview_evidence_localization/README.md)
concerns unknown physical transfer. Here the labels are specified; the unknown
is the reader on redundant streams. Neither
[phase memory for coherent edits](https://github.com/20171806011/EM-FloatFormer/blob/271468b0faf3fcb4a65ef06c835cc70650bd3082/research/coherent-value-edit-frontier/README.md)
nor [missing paired truth for calibrated revisions](https://github.com/20171806011/EM-FloatFormer/blob/83f26f7de44c9dcf6d52bd14ca0ed214504c5fdc/research/calibrated-edit-audit/README.md)
is assumed missing here.

## Reproduction and proof boundary

Python 3.12.16, standard library. Lean 4.36.0 (611c117), mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run from this directory with
the matching prebuilt mathlib and its dependencies on `LEAN_PATH`, and that
Lean toolchain on `PATH`:

```sh
sha256sum -c SHA256SUMS
python3 replay.py > actual.json && cmp actual.json EXACT.json
lean --trust=0 -DwarningAsError=true -o Audit.olean Audit.lean > actual-axioms.txt
cmp actual-axioms.txt LEAN.txt
LEAN_PATH=".:$LEAN_PATH" leanchecker Audit
```

[Audit.lean](Audit.lean) and [LEAN.txt](LEAN.txt) cover 21 kernel-checked
declarations: simultaneous partial labels, the exact arbitrary-menu boundary,
the width equivalence, upper and lower envelopes, clipped reader and its
error regions, complement symmetry, the outside-square comparison and the
actual four-packet error inequality under the stated nesting and size
assumptions. Only standard Lean axioms occur. The permutation coupling,
orbit averaging, binomial counts, adaptive transcript consequence, graph
optimization, probability limits and software correctness are written or
computational arguments, **not** an end-to-end Lean proof.
