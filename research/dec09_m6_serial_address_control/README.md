# M6: extra time is not a substitute for one missing state bit on a fixed serial bus

**Tight result.** The cache holds the complete, exact finite-word values of two window statistics. To output the sign of their difference with \(n\ge2\) bits per word, a fixed-address single-bit serial reader needs **two writable bits and \(2n\) beats**. With only one writable bit, no number of fixed-address rereads works. But allowing **that same bit** to gate the next read address makes **one bit and \(2n\) beats** sufficient without early stop. This separates time, internal precision and address control even when the observed information is unchanged.

## 1. What is and is not in the machine

Two calibrated window magnitudes (e.g. calibrated finite-word energy totals in a common unit) are exact cached unsigned integers \(X,Y\in[0,2^n-1]\). Cache stores their canonical \(2n\) bits, little-endian per word. The late differential question asks \(g=[X-Y\ge0]\) with a fixed tie rule. The test permits all cached pairs; it does not promise the raw physical amplitudes are separated beyond their earlier quantization. Re-encoding the cache to write a derived comparison bit is a different interface, not this reader.

A beat returns **one addressed cache bit** on a wire, not a whole word. Its value is lost at the edge except through the data register. Each clock may use its own arbitrary Boolean transition (including constants, XOR, nonlinear table entries); the code, n, public clock and question are fixed and carry no input information. The single terminal answer appears only at the fixed horizon, from the register at the last edge (equivalently the last transition may output it directly). No writable RAM, data-dependent program counter, earlier output lock/latch, side buffer or answer encoded as termination time is free. Address selection may be (a) fixed before the cache contents are read, or (b) a combinational function of the public beat and the same already counted data register. In (b) the changing address is an internal wire, **not** an exposed additional output. Re-reading the same address on consecutive beats consumes two port beats, but neither is a new physical RF sample.

A conventional operation that materializes the entire *signed* difference of two unsigned n-bit values needs \(n+1\) signed bits to cover all possible magnitudes; an n-bit modular subtract followed by signed sign-testing can fail, e.g. \(X=2^n-1,Y=0\) wraps to \(-1\). Neither fact prevents a bit-serial exact sign comparison. Our precision count is the writable state **across beats**, not the width of the input code, instantaneous combinational wires, or a claim about generic floating-point formats.

## 2. One bit on fixed addresses: the last possible reset obstruction

Every fixed-address beat reads a scheduled variable \(b\) and applies a Boolean map \(s\mapsto f_t(s,b)\) to its one-bit state. For each fixed b this map is either constant, or a permutation (identity or flip). At a beat that is a permutation for both possible read values, the update is XOR of the current state with a Boolean function of the one scheduled input bit; any such unary function is affine over \(\mathbb F_2\). If never a possible reset occurs, the entire output is affine, no matter how many repeated inputs or time-dependent constants occur.

Otherwise find the **last** beat at which some value of the read bit makes the transition constant. Restrict that one input literal to the resetting value. The state at that beat is now independent of all previous work; every later beat is of the permutation-only kind. Re-reading the restricted address later just supplies a constant. Thus the restricted output is affine in all remaining coordinates. This argument covers arbitrary fixed programs, including orderings with many rereads and with digit-dependent Boolean update tables. It fails if an uncharged data-dependent address, stop or output latch changes the model.

For a concrete obstruction, on two-bit X and Y the comparison function is non-affine on **every** single-input literal restriction. On each of its eight literal-fixed cubes, there exists an XOR-square of four input vectors whose four answers have odd XOR. The verifier and Lean give the eight actual squares. For general \(n\ge2\), given any fixed input coordinate, keep its significance and one other significance in **both** words and fix all remaining bits to zero. Relative comparison depends only on the order of the two kept significances, so the restriction reduces to the two-bit case. Hence no literal restriction in any n is affine (and the full function cannot be affine either). The last-possible-reset lemma rules out one writable bit for **every** number of fixed-address beats.

## 3. Two-bit fixed reader and one-bit adaptive reader

Start with comparison state \(c=1\) for the empty low digit prefix, and process \(i=0,1,\ldots,n-1\) in increasing significance. Let \(a=X_i,b=Y_i\). The desired new state is a if \(a\ne b\), otherwise c. A fixed reader takes one beat to read a and store it in the second bit, then one beat to read b and combine. No arithmetic register needs to materialize \(X-Y\).

For one data bit with address gating, use the **identical combinational rule on both beats of a digit**:

| Beat | Current state | Read address | Store for next edge |
|---|---:|---|---|
| First | old \(c=0\) | \(X_i\) | \(d=a\) |
| First | old \(c=1\) | \(Y_i\) | \(d=\neg b\) |
| Second | intermediate \(d=0\) | \(X_i\) | \(c'=a\) |
| Second | intermediate \(d=1\) | \(Y_i\) | \(c'=\neg b\) |

If c=0, the two steps give \(a\land\neg b\); if c=1, they give \(a\lor\neg b\). These are exactly the lexicographic update, including ties. The one writable bit is overwritten from c to d to \(c'\); the only address control is choosing **X versus Y at the current public i**. There is no hidden register holding both digits, previous comparison, or a data-dependent i. Reads of the same digit twice count separately. No timing, second read port or physical reobservation is used.

**Why \(2n\) beats are necessary even with a deterministic adaptive address.** A deterministic depth-T scalar-bit read tree has a real multilinear polynomial of degree at most T: a queried bit joins the two continuation polynomials with factors \(x_i,1-x_i\), reducing repeated powers by the Boolean identities. The lexicographic recurrence here is
\[
   c'=a-ab+(1-a-b+2ab)c.
\]
At one digit the coefficient of the degree-two monomial ab is 1 (start c=1); adding each higher digit multiplies the previous highest coefficient by 2. Therefore the coefficient of the product of *all* \(2n\) coordinates is \(2^{n-1}\ne0\), forcing T at least \(2n\). This lower bound does not use a state-width restriction. With two input lanes acquired simultaneously it gives \(T\ge n\), matched by the same digit recurrence with one state bit and n paired reads; this is an expressly different bandwidth. At \(n=1\), one serial bit of state and two fixed reads suffice because the answer is simply \(a\lor\neg b\).

## 4. The comparison to measure, and limits

The useful matched control is not merely to vary precision in a software accumulator. Freeze the same exact cache and final accuracy target, count each read beat, and distinguish fixed versus state-gated bit addresses with the same writable-register count. A serial reader with an early result latch could output at the first differing most-significant digit and use stopping as a new resource; the fixed-horizon result deliberately forbids that different interface. Constant-rate reads alone do not make adaptive addresses publicly data-independent.

This resolves a state/beat/control boundary in a **coded pair**, not an analog quantization or noisy-channel lower bound. If original magnitudes were already rounded to the same codes, no later reader can certify a discarded difference without another source of evidence. An independent prior error margin can make the coded sign physically meaningful, but was not estimated here. Neither a bigger combinational gate nor a wider bus is priced as a joule, and the hardware benefits of address gating are unmeasured. The finite-word [M6 ADC frontier](https://github.com/20171806011/EM-FloatFormer/commit/7381b5e2a1a8e77841a83488b09b590ee849a1c8) concerns threshold queries to a held scalar, including early stops; the present raw bit interface asks a joint signed comparison after caching. [Quantized phase cache](https://github.com/20171806011/EM-FloatFormer/commit/174c9eaf9c44b84699a01ad654fc01d8bacd30d1) concerns representational sign margins, not this state/address trade on information-complete bits.

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true DigitComparator.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checks 11 statements, including the all-program last-reset/even-square dichotomy, every two-bit literal witness and complete impossibility for that smallest word, the adaptive digit table and lexicographic arithmetic. The extension to wider words via restrictions and the real polynomial depth lower bound are written proofs; integer replay verifies the highest term for widths 1–8. It also closes the entire reachable truth-table space for the two-bit word with both address modes. No captures, host calls or measurements were used.
