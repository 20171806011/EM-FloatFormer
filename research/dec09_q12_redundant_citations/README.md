# Q12: a single replacement cannot rule out redundant old evidence

**Result.** Replacing either of two old waveform windows individually
can leave a correct answer unchanged, while replacing both forces the
correct answer to change. This does not need independent samples:
the two windows may be exact coherent duplicates. A four-cell
intervention establishes redundancy on the declared alternatives,
but even it cannot identify which window was actually consulted first.

## Matched coherent counterexample

Two nonoverlapping old windows use the same sample coordinate and a
common unknown unit receiver phase \(g\). Let
\[
 p=(1,1,-1,-1),\qquad q=(1,-1,1,-1).
\]
\(p\) is the named pilot signature and \(q\) an equally powered
orthogonal nuisance. At each address a controlled transmitter/replay
constructs \(gp\) when that marker is present and \(gq\) when it is
absent. The question is **“Was this marker present in either old
window?”** A relative/time/frequency coordinate and the signature
are fixed across all cells. In a natural source family the two
coordinates can be entirely dependent, \(a_1=a_2\); the experiment
creates the crossed \(a_1\ne a_2\) inputs by physically or
synthetically controlling the two nonoverlapping windows. It does
not estimate them by pretending they are iid.

The matched reader uses \(s(x)=|\langle p,x\rangle|/4\); the two
values are \(1\) and \(0\). Thus the question's deterministic truth
on these signals is the OR of the two threshold tests \(s>1/2\).
The inserted waveform is nonzero and the same choice \(gq\) is used
in both single and joint interventions.

| Variant from the same base | First | Second | Correct output |
|---|---|---|---:|
| Base | \(gp\) | \(gp\) | 1 |
| Replace first only | \(gq\) | \(gp\) | 1 |
| Replace second only | \(gp\) | \(gq\) | 1 |
| Replace both | \(gq\) | \(gq\) | 0 |
| Joint sham | \(igp\) | \(igp\) | 1 |

Every window has energy 4 and zero DC; both the target and sham
replacements have **the same squared perturbation norm 8** per
window, with the same number of windows altered in the two joint
conditions. The sham preserves the pilot magnitude and its intended
answer. A shortcut that responds NO whenever neither window equals
its original waveform exactly passes all four target cells but
fails the sham. This particular sham tests a correlated replacement
artifact; it does not rule out all waveform shortcuts. In a
bounded-error projection interface, if
\(|\langle p,e\rangle|/4<1/2\) in each window, the two classes remain
separable by that same threshold. The experiment is exact synthetic
evidence, not an inline modification to a recorded RF session.

## Minimal intervention and claim

For a deterministic observed response \(f\), consider the local
claim
\[
 f(11)=f(01)=f(10)\ne f(00)
\]
on **this** choice of matched replacements. The constant YES reader
and the correct redundant reader agree on the base and both single
replacements. Once those three are observed, one extra
predeclared joint replacement is the minimal missing contrast.
To certify the whole pattern from scratch without any assumption on
the reader, all four responses are necessary and sufficient:
after any experiment leaving a cell unseen (even adaptive on
earlier outputs), a reader changing only that cell extends the same
observed transcript but violates the claim. A joint-only experiment
falsifies constant output on this family if it flips, but cannot
show that either original window suffices by itself.

A result `1,1,1,0` with the joint sham still `1` establishes that the
response changes when the pilot is removed from the **combined**
packet, and that neither single deletion is necessary **given the
other witness**. It does not establish how the host internally
represents the pilot. At the base,
\(f(11)-f(01)=0\) for the first window, whereas
\(f(10)-f(00)=1\) when the second witness is removed; the reverse is
symmetric. `1,1,1,1` establishes insensitivity to this declared
contrast, not global non-use of physical evidence.

## What evidence a citation can honestly claim

An independent wave/typed-source checker can verify that either
address is a **sufficient witness** for YES. It cannot turn either
citation into a claim that the named address was uniquely used.
For example, selector A reads A first and falls back to B only
if necessary; selector B does the reverse. Their answers agree
on *all* four interventions, while on the base packet they
consult different first witnesses. Input/output adjudication,
even with the complete lawful factorial and a correct quote,
cannot recover that actual access order without trusted
instrumentation/receipts. Report the interchangeable witness
set or an individual sufficient receipt with that limitation,
rather than inventing unique causal attribution.

For a host experiment freeze the query text, units, receiver
gauge and all exposure/status fields; vary only the declared
signal transformation. Rebuild the pre-query representation
with the identical frozen encoder for each edited signal.
Verify that the independent physical oracle has the four stated
answers and that matches do not alter the observer's available
metadata. Use the same base in all cells, preserve paired parent
groups, account for malformed or missing responses separately,
and include the matched joint sham. If overlapping windows or
a shared device constraint make crossed inputs impossible, or
replacement changes an exposed gate/status, this design does
not identify waveform-only attribution without an additional
valid intervention. For stochastic responses a single draw
cannot establish equality of output laws; the theorem and
fixtures concern deterministic response tables.

## Reproduce and scope

```sh
python -B verify.py | cmp - exact-check.json
lean --version   # 4.19.0 used
lean RedundantCitations.lean | cmp - lean-axioms.txt
```

The exact check enumerates all 16 Boolean tables and 15 proper
observed subsets, verifies 34 fully shared phase settings and
gives five typed I/Q examples. Lean checks nine declarations:
redundancy, single/joint contrasts, the unobserved-cell lower
bound, different access order despite equal answers, exact
energy/projection/sham arithmetic, and the four waveform
answers. No capture, host call or parent evidence-ladder modification
was made. The redundancy distinction is related to the classic
causal overdetermination problem ([Halpern & Pearl, Part I](https://doi.org/10.1093/bjps/axi147));
the contribution here is the exact matched I/Q control and its
testable scope, not a new general theory of causation.
