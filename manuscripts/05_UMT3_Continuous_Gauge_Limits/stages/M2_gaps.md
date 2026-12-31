### S7. A complete streaming orbit code across silent gaps

The failure at zeros in S6 is a limitation of the triplet, not a universal impossibility for a streaming quotient. Work on one registered clock. Keep the entire **emitted sequence**; it is not summarized by a finite final state. In this section the equivalence is
$$
x_n'\ =\ g_0 e^{i\phi} z^n x_n,\qquad g_0>0,\quad |z|=1,
$$
on a finite record of any length, with no assumption on the pattern of zeros. Corresponding shifts of the record and start mask just translate the code. A time warp, or appending a prefix of previously unknown history, is not such a registration. We give a causal companion to S6.

**Algorithm.** Emit the support bit $1_{\{x_n\ne0\}}$ at every tick. The zero record is handled by this alone. At the first nonzero tick $a$, store $x_a$. At every occupied tick emit the magnitude ratio in bounded form
$$
b_n=\frac{|x_n|}{|x_a|+|x_n|}.
$$
Write $m=n-a$ and $v_m=(x_n/|x_n|)\overline{x_a}/|x_a|$. At the second occupied tick initialize
$$
g=m,\quad d=v_m,\quad s=0 .
$$
The integer $g$ is the greatest common divisor of the positive occupied offsets processed so far. The unit number $d$ has phase weight $g$, i.e. transforms by $z^g$. At each later occupied tick put
$$
h=\gcd(g,m),\qquad u=g/h,\quad v=m/h,\qquad
A u+B v=1 .
$$
Use a deterministic integer solution. For $u=1$ take $(A,B)=(1,0)$; otherwise choose $1\le B<u$ solving $Bv=1\bmod u$ and $A=(1-Bv)/u$. Existence follows by successive Euclidean divisions: the greatest common divisor is unchanged by replacing a number by its remainder, and back substitution expresses the final one as an integer combination. Reducing $B$ modulo $u$ gives the stated solution, with $|A|\le v$. Put $l(q)=\lceil\log_2 q\rceil$ for positive integers. Emit
$$
c_n=2^{-s-l(u+v)}\,v_m^{\,u}\overline d^{\,v};
\qquad
d\leftarrow d^{A}v_m^{B},\quad s\leftarrow s+l(|A|+|B|),\quad g\leftarrow h .
\tag{21b}
$$
Here $v_m$ is the phasor and $v$ is an integer. Negative powers use conjugation. Use zero for unspecified emissions. A support bit, magnitude stream and complex stream are three bounded drives for S1 with unit reference and carrier zero. They can be used in parallel with the faster local features in S6. The attenuator in (21b) reserves a **uniform forward error budget**. It is not needed for exact completeness.

**Theorem S7.** In exact arithmetic the above is a complete invariant on every support, with $O(N)$ total work and a constant number of real and index words of live state in the real-arithmetic and word-RAM convention below. In each support stratum the bound on the individual output perturbations given below is independent of $N$.

**Proof of invariance and completeness.** The ratios $v_m$ transform by $z^m$. In (21b) the character has phase weight $mu-gv=0$ and the updated $d$ has weight $Ag+Bm=h$. The scale factor is determined by support only. To prove the converse, for two equal codes compare magnitudes by recovering $|x_n|/|x_a|=b_n/(1-b_n)$ at every occupied tick. For phases, at each update the unattenuated pair (new $d$, character) is obtained from (old $d$, $v_m$) by the integer matrix with rows $(A,B),(-v,u)$. Its determinant is one, so the inverse matrix has integer entries and inverts the transformation on the unit circles without choosing logarithm branches. For records with at least two occupied ticks choose $z$ so the two **final** values of $d$ agree after applying $z^g$ to one; every point of the circle has a $g$th root. The emitted characters still agree. Reverse every update to get equality of all relative phasors after the same ramp. Align the first by $\phi$. With zero or one occupied tick the support and magnitude statement already suffices. The reverse argument is an existence proof, not an online decoding requirement.

**Work.** If $g$ does not decrease then $u=1$: test divisibility by one remainder and use a running power of $d$, multiplying by $d$ at each multiple of $g$ since the anchor, including at zeros. Thus $d^{m/g}$ is ready. If $h<g$, compute (21b) and the **new** running power $d_{\mathrm{new}}^{m/h}$ by binary squaring. Each decrease at least halves $g$, so there are at most $\lfloor\log_2 N\rfloor$ such events. Each needs $O(\log(2N))$ divisions and multiplications: two successive Euclidean remainders at least halve the larger argument, and repeated squaring uses at most twice the exponent bit length. The coefficients can be kept modulo $u$ when computing the modular inverse, with intermediate products of $O(\log(2N))$ bits. Thus the extra $O(\log^2(2N))$ work is $O(N)$; this is amortized, not a worst-case constant latency per tick. Assume unit-cost arithmetic, square root, modulus and power-of-two scaling on real words, and arithmetic, remainder and bit length on integer words of $O(\log(2N))$ bits. There are only constantly many registers; $s\le\lfloor\log_2 N\rfloor\lceil\log_2(2N)\rceil$. There is no claim of exact unbounded-duration analog phase storage in a fixed finite number of **bits**.

**Forward perturbation and arithmetic.** Suppose support is the same, each occupied reference magnitude is $\ge r_*>0$, and, after removing the common gain and phase ramp, the sample discrepancies are at most $\sigma$. Then $|b'_n-b_n|\le 2\sigma/r_*$ by expanding the fraction using $b'_n\in[0,1]$. This compares exact ratios; a stored ratio requires its own arithmetic charge. Single-sample unit phasors differ by at most $2\sigma/r_*$ by the normalization proof of S6, so relative phasors differ by at most $4\sigma/r_*$. For more general accounting let each materialized $v_m$ have chord error at most $\delta$ from its reference, including input and phase extraction errors. Suppose the phasor arithmetic returns unit representatives with local product chord error at most $\gamma$ (conjugation is exact), and use exact integer control. Then
$$
|\widehat c_n-c_n|\le \delta+\gamma+\gamma_{\mathrm{out}},
\tag{21c}
$$
where $\gamma_{\mathrm{out}}$ bounds final attenuation and output errors. One can use unit directions represented by angles for this model; storage off the circle requires including normalization or amplitude errors, not silently treating every floating number as a unit phasor.

In fact if a phasor has chord error $e$, charge $e+\gamma$. A product's charge is at most the sum of the operand charges by the unit-norm triangle inequality. Thus a nonzero integer power costs at most the absolute exponent times the starting charge, even when subexpressions are shared in binary squaring. Omit exponent-zero factors. Initially $d$ costs at most $\delta+\gamma$. By induction at exponent $s$ it costs at most $2^s(\delta+\gamma)$, since a gcd update costs at most $(|A|+|B|)2^s(\delta+\gamma)$. A running power of exponent $v$ costs at most $v$ times this bound by the same argument, including the reset. The unweighted character therefore costs at most $(u+v)2^s(\delta+\gamma)$. Attenuation proves (21c). With exact work apply this directly with $\delta=4\sigma/r_*$. The output discrepancies feed S2 and S4 **without** a factor proportional to stream length. A changed support invalidates the argument. With known erasure masks one may first force masked entries to zero; otherwise thresholding is a separate decision with its own margin. This finishes the proof. $\square$

**Why a large exponent can be necessary.** On the three occupied ticks $\{0,a,b\}$, $0<a<b$, fix all amplitudes. In a polynomial in samples and their conjugates, a phase-dependent monomial has a nonzero integer vector of net powers $k$. After averaging over the global phase and ramp only terms with $\sum k_j=\sum j k_j=0$ survive: integrate the nonzero harmonics to zero. An invariant polynomial equals its own average. These integer solutions are exactly the multiples of
$$
(b-a,-b,a)/\gcd(a,b).
$$
Indeed the last two coordinates solve $a k_a=-b k_b$, and coprimality after dividing the gcd gives the displayed vector. Thus **any invariant** polynomial distinguishing phases on this support requires total degree at least $2b/\gcd(a,b)$; the corresponding monomial attains this degree for the phase/ramp action. On fixed radii (21b) uses the primitive character, not just one of its powers. A fixed degree-four test cannot cover all gapped streams. This statement is about phase and ramp polynomials, not gain-invariant nonconstant polynomials on a cone. High attenuation, underflow, support mistakes and long reverse recursions can lose distinguishability in finite precision. For example, the amplitude ratios for $(1,2^{54})$ and $(1,2^{55})$ both round to one in the last tick in the binary64 implementation, even though the records are inequivalent. The forward bound is not a uniform inverse guarantee.
