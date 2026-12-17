# Algebraic query fields: degree changes constants, not the leading cache cost

Fixed input: `2851c353784853215a826609f4ba44516aa5a640`.
New branch: `research/phase2-algebraic-query-fields`.
This is a staged research record, not a paper or a fully formalized coding theorem.

**Now known.** In the original exact-state, late-query, one-Gaussian-read
model with sigma=epsilon^(1/4), every fixed finite real algebraic query
set in[0,1] admits

    b <= (7/8)log2(1/epsilon)+O_Q(log log(1/epsilon)).

If it includes0,1, the inherited unrestricted endpoint lower bound gives
matching coefficient7/8. Without those endpoints, only the upper claim
is made. The proof includes arbitrary fixed common degree and complex
embeddings. Its basic mechanism needs only rounding in a fixed integral
basis and integer norm, not a common real period or a special unit.

**Excluded intuition.** A higher-degree algebraic query, or the appearance
of complex conjugates, does not by itself restore coefficient1. Nor can
question cardinality or coefficient height alone force it: an uncountable
shrinking neighborhood of finitely many easy questions still costs7/8.

**Rethink next.** A fixed separated transcendental question is a cleaner
test than simply adding many nearly identical questions. The bold claim
that all fixed finite REAL query families still have coefficient7/8 is a
conjecture here. A concrete falsifier/stop rule is in NEXT_TASK.md.

| Deliverable | Scope |
|---|---|
| [PROOF.md](PROOF.md) | Complete written fixed-number-field address/offset construction, continuous source, quantifiers, risk and count. |
| [CUBIC.md](CUBIC.md), [check_cubic.py](check_cubic.py) | Explicit cube-root example with a complex pair and actual one-read decoder. |
| [QUOTIENT.md](QUOTIENT.md) | Independently audited beta lattice/quotient construction; denominator charged only on the F side. |
| [CRITICAL_REGIMES.md](CRITICAL_REGIMES.md) | Growing-field-height sufficient condition in fixed degree; shrinking-neighborhood risk theorem. |
| [NEXT_TASK.md](NEXT_TASK.md) | Fixed transcendental query, bold conjecture and stop conditions. |
| [VERIFICATION.md](VERIFICATION.md) | Exact commands, versions, checked scope and all remaining formalization gaps. |
| [SOURCES.md](SOURCES.md) | Pinned project baseline and primary number-field prerequisites. |

Actual kernel run:32 new declarations plus14 inherited Curvature declarations
passed,46 axiom outputs, no `sorryAx` in the successful log. The checked
objects include actual number fields and a genuine probability-space risk
inequality. Operational protocol assembly and the inherited Fourier converse
are still written rather than end-to-end formalized. The cubic entry point
passed2432 guarded decoder checks at152 states, including source/anchor
boundaries. Finite simulation is not used as a substitute for the proof.

```bash
bash research/algebraic_query_fields/check.sh /path/to/pinned/mathlib4
python3 research/algebraic_query_fields/check_cubic.py
(cd research/algebraic_query_fields && sha256sum -c SHA256SUMS)
```

The fixed continuum remains in[7/8,1]. The additive log-log gap is unmatched.
The field-dependent constants can be large; this is not a practical gain
claim at every tested precision or a bounded-computation neural codec.
