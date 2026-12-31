# Release audit · proof map, readers and exact execution

**Disposition.** No blocking mismatch between the headline mathematical conclusions and the reviewed statements in the scoped models. I found one real arithmetic-integrity defect in the **checker** and verified its repair. The affected comparison did not alter the analytic conclusion. Two precision and typesetting corrections and two navigation suggestions were sent to the editor. This is a release review, not a claim to have re-proved every technical lemma, verified any external snapshot against a live checkout, or certified an artifact built after the review.

## Snapshot and test boundary

The assembled manuscript under review had SHA-256 prefix `CD619089C131FB56`, the matrix `227882C36BBCFB1D` and the README `9A0A2529B3B199B4`. The review was before addition of the pass-8 index and final replay receipt. Counts below identify the reviewed snapshot, not a required ceiling on later additions. I inspected the English overview, Chinese guide, dependency map, scope and recovery sections, named proof/numbered-display map, acceptance descriptions, publishing and replay programs, and the principal statements underlying the summaries. I did not import repository results or use a new tail. The separate referee reports address the technical subproofs.

* There were 28 manuscript sources, 181 named proof markers, 246 numbered displays and 337 explicit bookmarks. Headings and equation tags may identify the **same** result; the counts are not additive. Normalizing case, dots and trailing plus signs, I found no named proof marker missing from the ledger and no proof-link text pointing at a different ID. A separate uppercase-token scan of the manuscript left only baseline names and excluded tail IDs, plus a typeset product of an indexed variance and an indicator. The ledger also has **R** and **O** rows about rejected or unproved extrapolations. A proof used to disprove such an extrapolation can also have an affirmative row.
* The assembled HTML is a convenience copy with a local table of contents, explicit mark targets, MathML and original TeX annotations. The main copy is UTF-8 Markdown. Its external-source hyperlinks are provenance, not a package load or input channel. The reader check tests source and engine digests, TeX, display numbering, targets and embedded assets. These tests are not a pixel-level browser comparison. In the original Markdown the absolute value in the physical-notation **pipe table** used two literal bars. GFM table parsing can split this cell before inline math is parsed. Use `\lvert w\rvert` or `\vert w\vert` inside the exponent. The HTML builder shields math before parsing the table, so this risk concerns other Markdown readers.
* All 52 check files at the snapshot were mandatory in the runner, not merely covered by a glob. Their imports and those of the builders/packager resolved to Python standard-library modules or siblings under `repro/`. The Python source parsed with a 3.11 grammar on the available 3.12.7 interpreter. This is **not** a test on every future Python version or every OS. The replay children run with active assertions, suppressed site initialization, bytecode files disabled and UTF-8 selected. For regenerating HTML only, Pandoc is an external publishing dependency as stated. A release receipt checks source/printed-output drift, not origin or proof validity. The mutable status file is read by the release gate but is not itself among the runner's source hashes; the package includes it independently. Do not claim a final ZIP or receipt on the basis of this audit.

## Scope challenges

1. **Premature termination versus which plan to execute.** DR4 compares the stop sets of the exact optional problems over all nonnegative prices, with the stated positive price conversion. Their complements mean the existence of a strictly profitable continuation. At a fixed price or for an incomplete interval certificate, the relevant test is only on the trigger set. To guarantee every profitable information plan transfers one needs the stronger witness condition; DR4a violates plan safety despite coinciding stop cones. This distinction is clear in the main text and Chinese guide. Stating “exact stop signs at all prices” in the abstract would make this harder to misread. DR5 fixes initial summary statistics **while optimizing over starting laws**, not a previously fixed experiment. The Chinese special formula inherits the stated positive-information and strict-price hypotheses from DR5. BK9 proves opposite paid signs at matched marginals; the answered-error extremum is a separate theorem rather than an empirical attribution to B73.
2. **What is compressed?** ED0a is an appropriate counterexample to the unrestricted positive-threshold claim: the exact delayed sign-word requirement alone already forces the full count. Neither the independent paid panel nor the later covariant pilot adds a necessary label, although both are used. Conversely the FW8 number concerns a specific fixed allocation in nats per source position, not the endpoint error tolerance of AR1 or the smaller positive-contact increment of SC1. The guide distinguishes both. AR2's explicit bounded remainder is not convergence to a constant, and AR3 compares to the **same** archive at fixed report deadlines.
3. **Simultaneous service and read order.** The SC4 formula presupposes the fixed positive contact, an ordered schedule, sufficient panel lookahead and cap, an invariant symmetric MAP statistic and implementable response disk for the upper bound, and small total price. The deployment reserve matters: FI1's simplification cannot simply be evaluated at zero reserve. ZR1 prices the unnormalized trimmed variance of a *prefix*, not a conditional mean and not a free extra probe. The ratio example is clean-cell and excess-rate only. The pilot-posterior formula used in QC2 requires independent allocation, not an outcome-selected number of pilots in an arbitrary converse.
4. **Locked updates.** SL4a's exact transfer at unit or larger response range must not be generalized to arbitrary frozen heterogeneous site data with smaller range. The construction equalizes acquisition laws over the public tape before the fixed feature directions are installed. Only singleton requests are under the leakage law. UM2 makes this operational with one archive, a single read cap and two orders in the specified fresh-panel model. UM3 adds a leading coefficient with separate caps and negligible primary costs, not an exact interleaved coefficient. In UM2 the sentence “A prior of zero ...” should read **zero prior bias** (fair sign), not zero probability of a sign. FW2 and the actual construction use bias. I also suggested including the UM1–3 links in the opening verdict of the ledger; the specific rows are already present.
5. **Physical and finite scopes.** One-read quotient simulation is conditional on a two-way, local simulation with the allowed seeds. The unknown output frame and the old-window frequency-offset experiment are distinct. The two Chinese numerical intervals for the interior profile agree with CL6a; CL7's conclusion uses that specific geometry and bounded prior. The SF2 value is the number of binary bits, not the cardinality of the label alphabet, not a realizable training budget and not an enumeration of the large codebook. It comes from a separate sign experiment, not addition of an independent constant to a two-bank asymptotic expression.

## Arithmetic challenge and correction

An AST prohibition on floating **literals** does not prevent the integer expression zero divided by two from returning a binary float. I ran a separate in-memory diagnostic on the 50 mathematical check files (all check files except the reader and release gates at the snapshot). I wrapped the result of each ordinary division and exponentiation AST expression at its original line, counted executions, and recorded the type before passing the same value back to the script. No source file was rewritten by the diagnostic. There were 5,737,582 such evaluations. In the initial run the only floating results were **60** executions at line 49 of `repro/check_cushion.py`: `max(0, B-m)/2` selected the integer zero when the bias was at least the panel correlation, including equality. The following subtraction of the strictly positive rational price therefore operated in floating point. The asserted negative sign still follows exactly in that branch, but the implementation did not meet the arithmetic contract.

The editor replaced zero by `F(0)` in that maximum and added an assertion of the result type. Repeating the probe on the repaired checker (SHA-256 prefix `176ABBE5A5628A75`) gave 24,188 evaluations there with **no** floating or complex result and all assertions passing. Separately I reviewed the augmented divisions: each used a rational operand. This is supplemental dynamic evidence for the executed paths, not a proof about unexecuted code, every helper operation, or the analytic theorems.

Here is the probe logic for independent repetition on the local sources. Run as Python from the release directory with the same assertion, bytecode, site and UTF-8 settings as the normal checks. It reports only the instrumented binary expressions **in each entry file**, not recursively imported modules. This audit diagnostic is not a substitute for normal replay of the uninstrumented source and is not needed to validate the receipt.

```python
import ast, collections, contextlib, io, sys
from pathlib import Path
assert __debug__ and not sys.flags.optimize
sys.path.insert(0, "repro")
class Watch(ast.NodeTransformer):
    def visit_BinOp(self, n):
        self.generic_visit(n)
        if isinstance(n.op, (ast.Div, ast.Pow)):
            call = ast.Call(func=ast.Name("__record__", ast.Load()),
                            args=[ast.Constant(n.lineno), n], keywords=[])
            return ast.copy_location(call, n)
        return n

def probe(path):
    tree = Watch().visit(ast.parse(path.read_text("utf8")))
    ast.fix_missing_locations(tree)
    count, events = 0, collections.Counter()
    def record(line, value):
        nonlocal count
        count += 1
        if type(value) in (float, complex):
            events[line] += 1
        return value
    with contextlib.redirect_stdout(io.StringIO()) as output:
        exec(compile(tree, str(path), "exec"),
             {"__name__": "__main__", "__file__": str(path.resolve()),
              "__record__": record})
    assert "PASS" in output.getvalue()
    print(path.name, count, dict(events))
    return count

print(sum(probe(p) for p in sorted(Path("repro").glob("check_*.py"))
          if p.stem not in {"check_integrity", "check_reader"}))
```
