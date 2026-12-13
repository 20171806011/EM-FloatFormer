# When missing receipts make memory a coloring problem

A finite agent remembers one name for a past history. Then it sees a full public price list and may buy observations adaptively or stop and forecast. Different histories can now assign **zero** probability to different receipt labels. No hidden history is disclosed.

For each history group and **every** nonnegative price list, require **one** policy attaining every member's informed optimum. The evaluator can only start at the root. With automatic proofs:

- **At every finite depth, pairwise compatibility suffices.** The policies for different pairs need not be supplied or agree. The proof builds a new policy for the group.
- Compatibility need not be transitive. The exact number of deterministic old names is the chromatic number of the pairwise conflict graph, not generally the size of a canonical quotient.
- An impossible receipt is not always a wildcard. On an exposed branch absent for one member, every member who can see it must have **zero further free saving** and admit a common immediate stop. Otherwise a later price can reveal the support mismatch.

With a binding proof requirement the exact additional condition is a joint witness at each exposed stop, among just the members that can reach it. Three histories already separate joint from pairwise compatibility.

**Every finite simple graph can occur** with one optional purchase, one unchanged fair bit and automatic proofs. In the restricted model where that one purchase reveals the bit perfectly to the informed observer, the minimum number of physical receipt labels has an exact signed biclique characterization. It is between the ordinary biclique cover number and that number plus two. A matching of $m\ge1$ edges plus an isolated vertex needs **$m+2$ receipt labels**, yet only **two old memory names** (one bit). These are different resources.

[The finite-depth iff and proof](CRITERION.md) · [Graph realization and sharp receipt bounds](TAGS.md) · [Boundary examples](EXAMPLES.md) · [Verification and scope](COVERAGE.md)

## Replay

```sh
bash verify.sh --cpu    # Python 3.10+, standard library, exact integers and fractions
bash verify.sh          # also rebuild and kernel-check the Lean modules
bash verify.sh --fresh  # also replay transitive imports
```

Lean 4.36.0 plus prepared mathlib: set `M2_TOOLS` to the parent directory of `lean-4.36.0-linux` and `mathlib4`, or supply `PATH` and absolute `LEAN_PATH` entries. No network activity or dependency installation.

[EXACT.json](EXACT.json) includes all 1,099 labelled graphs on one to five vertices, 32,767 graph/subset tests and 584 additional group tests over continuous public tariffs. [LEAN.txt](LEAN.txt) records 142 named theorems, including adapted earlier results. [SHA256SUMS](SHA256SUMS) covers the release.

These are exact results for a specified decision contract. They do not make claims about approximate regret, hidden tariffs, hard path budgets, signal acquisition in the field or online realization of multiple memory cuts.
