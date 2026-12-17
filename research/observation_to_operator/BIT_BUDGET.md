# How many bits have to travel from observation to execution?

Consider the noiseless, fully excited circular model of [theory](THEORY.md). The individual query arrives after writing and can be any complex spectrum of Euclidean norm at most one. The output is its complex response in spectral coordinates. The encoder emits a fixed-length bit string. The public codebook, pilot and decoder carry no channel-specific data. All sample-specific information, including the choice of a patch, passes through that bit string. The error guarantee is uniform and deterministic.

## A finite amplitude and support alphabet

Let exactly $s$ of $N$ spectral coefficients be active. Each active coefficient takes one of $M$ specified complex values. Suppose zero and all of those values are pairwise more than $2r$ apart. To answer every future unit probe with Euclidean error at most $r$, the **exact** bit budget is

$$
\left\lceil \log_2\left[ {N\choose s}M^s\right]\right\rceil.
$$

For the upper bound, index the support and its ordered active symbols jointly. On read, unpack the index into diagonal weights. For the converse, two distinct physical states disagree on some coordinate by more than $2r$. A later probe supported on that coordinate forces answers more than $2r$ apart. A single message cannot serve both states, even if the decoder predicts each query separately or has unbounded compute. Every state can occur under a fully excited pilot. This is a counting argument, not a claim about the number of trainable network parameters.

## Unknown continuous coefficients

Suppose at most $s$ coefficients can be nonzero and their magnitudes are bounded by one. For $1\le s\le N$ and uniformly for sufficiently small $r>0$, the optimal fixed bit budget is

$$
 b^*(r) = \log_2 {N\choose s} + 2s\log_2(1/r)+O(s).
$$

The constants in $O(s)$ are absolute. For diagonal operators the worst error over unit probes is exactly the largest coefficient error. The upper bound follows by completing each support deterministically to $s$ locations and rounding their real and imaginary parts on a grid of spacing $r$ in the square $[-1,1]^2$. This uses at most $(C/r^2)^s$ states per support. For the lower bound select an alphabet inside the rectangle $[1/2,3/4]+i[0,1/4]$ with grid spacing $3r$. For sufficiently small $r$ it contains at least $c/r^2$ values more than $2r$ from each other and from zero. Use exactly $s$ active positions and apply the finite-alphabet converse. The result applies to a fixed precision guarantee before any later probe is known. Sparsity of the *spectrum* is assumed here; a channel with a few delayed echoes generally has a dense spectrum.

## Executing the finite code

The accompanying check uses $N=8$, $s=2$ and four nonzero symbols. All 448 channel states are written into 9-bit indices. A 9-bit logical index occupies two bytes in the byte-aligned example (seven padding bits). Support and symbol choices are both inside the index. A writer recovers the discrete channel from noiseless time-domain calibration data; a reader receives just the index and new probe. The test enumerates all possible channels, verifies distinct messages and compares the output on basis and dense probes with direct time-domain propagation. The direct test uses no labels from the decoder. With allowed error $r=0.25$, the minimum separation of the alphabet including zero is one, so eight bits cannot suffice. [Executable](verify_bits.py)

## Joint cost of measurement noise and finite writes

There is an exact answer for a real scalar-gain channel $c I$. Normalize $c\in[-1,1]$; the known pilot returns the sufficient scalar reading $y=c+e$, with $|e|\le a$. A deterministic encoder writes one of $M=2^B$ symbols before any future unit probe arrives. No remeasurement is allowed. The minimum worst-case response error is
$$
 R_B=\begin{cases}a+(1-a)/M,&0\le a<1,\\1,&a\ge1.\end{cases}
$$
When $a<1$, project the observation onto $[-1+a,1-a]$, quantize it to the midpoint of one of $M$ equal intervals, and write that scalar as a shared gain. For any feasible pair $(c,y)$, projection is at distance at most $a$ from $c$; quantization adds at most $(1-a)/M$. For the converse, fix a single coordinate unit probe. Every interior reading $y\in[-1+a,1-a]$ admits **both** $c=y-a$ and $c=y+a$. The real part of the corresponding coordinate of the decoder's answer must be within $R-a$ of $y$ to achieve error $R$. Its $M$ possible values must cover the entire interior interval, forcing $M(R-a)\ge1-a$. For $a\ge1$, $c=\pm1$ share the same possible reading zero, and the zero output attains the resulting lower bound. This covers arbitrary deterministic writers and readers, including a gate implemented in a frozen network. More bits buy only the second term; against the first term the useful resource is a better observation.

For a known support of $s\ge1$ independent complex frequency coefficients in the unit disk and all unit spectral probes, the same tradeoff can be bounded simultaneously. Use the joint spectral noise budget of [theory](THEORY.md), and let $d_{\min}>0$ be the least pilot energy on that support. Set $a=\eta/\sqrt{d_{\min}}$ and $p=2^{B/(2s)}$. Then
$$
 \max\{\min(1,a),p^{-1}\}\;\le R_B\le\min\{1,a+4p^{-1}\}.
$$
The lower noise witness uses the two scalar values $\pm\min(1,a)$ on the weakest bin. For the bit lower bound even zero noise is allowed. Decode each coordinate probe under a given message and keep its corresponding output coordinate. Any channel served by that message lies in the product of $s$ disks of radius $R_B$ around those estimates. By $2s$-dimensional volume, covering a product of unit disks by at most $2^B$ such products forces $R_B\ge p^{-1}$. For the upper bound first form the least-squares spectral estimate and project each coordinate to the closed unit disk; its uniform coordinate error is at most $a$. A maximal $\delta$-separated subset of the unit disk is a $\delta$-net of size at most $(1+2/\delta)^2$ by disjoint disks of radius $\delta/2$. For $p\ge2$ take $\delta=2/(p-1)\le4/p$ and encode the product net with at most $2^B$ messages. For $p<2$ use the zero output. This estimate assumes known support and a bounded channel, unlike the unrestricted-channel stability result. The complex bound is a paper proof; the executable exercises the exact real scalar result at its interval extrema.
