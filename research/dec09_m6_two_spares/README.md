# M6: two local spare bits can lose a read beat at the same storage width

**Decision.** Two redundant linear bits do not improve the optimum worst-case read depth over one for the exact coherent parity family. That unconstrained fact is a classical covering-code value, not a new coding theorem. What changes an implementation is **where the two bits are generated**: two disjoint five-mode local summaries need six serial beats for ten modes, even with nonlinear summaries and adaptive interleaving. Keep the same twelve cache cells and route one measured relative sign into both summaries, and two certified linear summaries give five beats. A 4+6 disjoint rebalance also gives five. The observation values and late query suite never change.

## 1. Same task and bit-probe budget

Keep the [one-spare coherent task](https://github.com/20171806011/EM-FloatFormer/commit/c31738b6f9c9c3a966f5142a0341d0da16086515): n independent binary relative phases of calibrated old component pairs, no fresh receive/reread; the late subset Q asks the exact normalized coherent terminal power $1+\prod_{i\in Q}s_i\in\{0,2\}$. Write $\mathbb F_2$ phase bits $x$ so $s_i=(-1)^{x_i}$. Each beat accesses one addressed frozen bit. Public query/time can choose addresses, including adaptively; arbitrary computation and scratch are allowed for lower bounds. The decoder has no other information about x; its worst-case **cache port reads**, not arithmetic depth, wall time or RF/CPU energy, are charged. The raw n signs are independent in the source family. No decoder can be specialized to only one subset before freezing.

For a *linear* bank of B=n+2 stored phase characters write the cache as $A^\top x$, $A\in\mathbb F_2^{n\times B}$ of rank n. Rank n is forced because singleton answers jointly recover x. The correct minimum read count at query vector q, even for an adaptive/nonlinear decoder of this linear bank, is
$$
      \min\{\operatorname{wt}(v):Av=q\}.
$$
Indeed a path reading cells I restricts x to an affine flat. The target is constant along that path iff q belongs to the column span of $A_I$; otherwise a translation inside the flat changes its sign without changing that path's read responses. Every exact leaf must already span q. Conversely read the cells of a minimum representation and XOR them. Maximizing over q is therefore exactly the covering radius of the **two-dimensional relation code** $H=\ker A\subseteq\mathbb F_2^B$, not the minimum distance of the stored-word code or its error-correcting capability.

## 2. Four relation words: exact radius for each wiring

For a basis of H, classify every cache coordinate by its generator column type $00,10,01,11$, with counts $a_0,a_1,a_2,a_3$. This records how the two redundancies share information. The exact radius is
$$
 R(H)=a_0+\sum_{i=1}^3\lfloor a_i/2\rfloor+
               1[a_1,a_2,a_3\ \text{all odd}].
$$
For verification fix an offset word with $u_i$ ones in type i. The zero-type contribution is $u_0$. The two generators permit exactly the even-parity flip choices across the three nonzero types. If unconstrained each group would choose its cheaper of $u_i,a_i-u_i$ mismatches. If this choice is even (or a tie permits an even choice), that sum is the minimum. If the unique cheap choices are odd, switching the group with smallest $d_i=|a_i-2u_i|$ restores valid parity at cost $m=\min_i d_i$. Compared with the sum of the three floor half-widths, the odd-choice excess is
$$
 m-\tfrac12\sum_i(d_i-(a_i\bmod2))
       \le \tfrac12\left(\sum_i(a_i\bmod2)-m\right).
$$
For odd strict choices $m\ge1$, so this integer excess is at most zero unless all three widths are odd, when it is at most one. Take all zero-type bits equal to 1. If some width is even, take its group exactly balanced and other groups as near-balanced as possible to attain the floor sum. If all widths are odd, take nearest halves with an odd pattern of preferred flips; this attains the one extra mismatch. An empty group causes a valid tie, not a missing allowed codeword. The argument is invariant under the basis's permutation of the three nonzero types.

Minimizing yields $\lfloor(B-1)/2\rfloor=\lceil n/2\rceil$, the **known** exact value $t[B,2]$ in [Graham–Sloane, On the Covering Radius of Codes, Eq. (41)](https://mathweb.ucsd.edu/~ronspubs/85_01_covering_radius.pdf#page=24). Their repetition-plus-one-coordinate construction is equivalent to a usable single parity shortcut plus a second unused relation; nontrivial two-summary layouts can also attain it. We use the actual per-wiring radius to distinguish equal-width designs below, not claim the known unconstrained optimum as our own.

For arbitrary **nonlinear** encoders and adaptive exact readers, only use the valid one-spare paper's dimension bound here:
$$
                     \sum_{i\le T}\binom{n+2}{i}\ge 2^n.
$$
This follows from decision-tree polynomial degree T and orthogonality of the target characters; the linear-span argument above does not transfer to arbitrary nonlinear cells. The bound matches the linear achievable optimum for $1\le n\le6$, but the first arithmetic gap is $n=7$: $B=9$, degree 3 has dimension 130 and is not excluded for 128 targets, while linear depth is 4. This is **not** a nonlinear construction or an impossibility at depth 3. No unrestricted nonlinear optimum is claimed where the bound differs.

## 3. Physical-scope allocation theorem

Freeze n original canonical signs in their own cells. Append one linear product of the signs in S and one of those in T (known old input scopes; no new sensing). Let
$$
 x=|S\setminus T|,\quad y=|T\setminus S|,\quad z=|S\cap T|,\quad k=x+y+z.
$$
The two independent relation vectors are $(1_S,1,0)$ and $(1_T,0,1)$. Hence their column widths are $(n-k,x+1,y+1,z)$. Substitution gives the exact read depth
$$
 n-\lfloor k/2\rfloor+1[x\text{ odd},\ y\text{ odd},\ z\text{ even}].
$$
The explicit parity surcharge is not captured by union cardinality alone. An encoder that only appends linear summaries can use this expression to decide whether a routing or support change actually reduces read beats; if the hardware reports only a fixed certified support for each gate, it must not substitute the optimum for a larger hypothesized scope. The overlap counts old signs used in both write-time products, not a free clock reference or hidden duplicate cache source.

**Disjoint scopes, including nonlinear summaries.** If $S\cap T=\varnothing$, the exact optimum over arbitrary functions of S and T separately (not globally jointly generated) and arbitrary adaptive readers is
$$
      n-k+\lceil x/2\rceil+\lceil y/2\rceil
      =n-\lfloor x/2\rfloor-\lfloor y/2\rfloor.
$$
The product summaries attain it. For necessity fix any two deterministic local encoders. Within each block choose a query whose standalone exact adaptive tree needs at least the one-spare lower, respectively $\lceil x/2\rceil$ and $\lceil y/2\rceil$. Combine both subqueries and all untouched coordinates into one permitted Q. Along a read history the feasible inputs factor into the two blocks and independent untouched cells, even if the next address depends on both blocks' replies. An adversary on a read to one block chooses a feasible response of greatest residual local decision depth. By the tree's Bellman recurrence this can reduce its local residual by at most one from its value before the probe. The other block's residual is unaffected. Untouched signs in Q must each be read (otherwise flip one without changing the report path). A leaf cannot return the overall product while either local parity remains undetermined, as the other factors can be held fixed in the feasible product. Thus the local worst depths add despite adaptive interleaving. Fixed nonlinear spare codebooks are allowed here; nonlinear spare bits with **overlapping** access are not covered by this lower.

**Example and bottleneck.** With n=10 and two fixed disjoint five-mode write scopes, shared canonical signs plus one extra bit per module require six reads even for the just-described nonlinear architecture. A hard limit of five distinct raw signs per module does not evade this in the *linear* append-only bank by choosing overlap: a nontrivial overlap covers at most nine modes, already costing at least six. To reach five at the same twelve-bit output, permit one qualified signed old input from the second block into the first product, so the masks have sizes 6 and 5 with exactly one shared coordinate; the linear formula gives five. Or route the fixed signs into two disjoint even-sized 4+6 modules. These are changes in allowed pre-freeze data dependency or assignment, not added post-freeze sensing, changed task, or excluded hard inputs. This particular five-beat result also meets the **global** nonlinear dimension lower for n=10: the first five layers through degree 4 of the 12-bit cube have size 794, less than 1024.

Predeclare which phase coordinates are jointly available when each spare is written, and price the routing, calibration and parity computation separately. Equal cache width, equal componentwise calibration and a faster count on already easy queries would not verify the worst-case claim; the meaningful comparison includes all exact subset queries and the same port. Neither a single extra input wire nor fewer port beats is a joule or a measured cycle time on a real host.

## 4. Reproduction and limits

~~~sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true TwoSpares.lean | cmp - lean-axioms.txt
! grep -qi sorry lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks ten finite/algebraic statements: the parity relation patterns, the cheapest odd-choice correction, its parity bound, the global two-dimensional radius arithmetic, overlap and disjoint-locality formulas, and additive residual accounting. The affine-flat/covering equivalence, general max-offset argument, preserved product of feasible cells under adaptive reads, and decision-tree dimension comparison are written proofs rather than an end-to-end formal system. Exact replay tests the four-word relation against count-space distance enumeration, all small systematic linear mask pairs, small **nonlinear** disjoint summaries with arbitrary adaptive reads, and the dimension gap arithmetic. No host, real recordings, timing, energy or new hardware result.
