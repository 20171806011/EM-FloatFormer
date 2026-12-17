"""Generate kernel checks relating the inner mesh to the actual Lean height tables."""

import argparse
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m2_stein_closure"))
from verify import MESH, exp_bounds


def emit(path, source):
    path.write_bytes(("\n".join(source) + "\n").encode("utf-8"))


def generate(folder, pilot):
    base = [exp_bounds(Fraction(k * k, 2 * MESH**2))[0] for k in range(1, 8 * MESH + 1)]
    header = ["set_option maxRecDepth 65536", "set_option maxHeartbeats 0"]
    content = ["import InnerArithmetic", "namespace M2Inner.Data", *header]
    names = []
    for first in range(0, len(base), 32):
        name = f"base{first}"
        names.append(name)
        values = ", ".join(map(str, base[first : first + 32]))
        content.extend([
            f"def {name} : List Nat := [{values}]",
            f"theorem correct{first} : gaussianBase {first + 1} 32 = {name} := by decide +kernel",
            f"#print axioms correct{first}",
        ])
    content.append("def base : List Nat := List.flatten [" + ", ".join(names) + "]")
    for first in reversed(range(0, len(base), 32)):
        if first == len(base) - 32:
            content.append(f"private def suffix{first} : List Nat := base{first}")
            content.append(f"private theorem tail{first} : gaussianBase {first + 1} 32 = suffix{first} := correct{first}")
        else:
            count = len(base) - first
            content.append(f"private def suffix{first} : List Nat := base{first} ++ suffix{first + 32}")
            content.extend([
                f"private theorem tail{first} : gaussianBase {first + 1} {count} = suffix{first} := by",
                f"  unfold suffix{first}",
                f"  rw [show ({count} : Nat) = 32 + {count - 32} from rfl, gaussianBase_add,",
                f"    show {first + 1} + 32 = {first + 33} from rfl, correct{first}, tail{first + 32}]",
            ])
    content.extend([
        "theorem base_correct : gaussianBase 1 3072 = base :=",
        "  tail0.trans (by decide +kernel : suffix0 = base)",
        "#print axioms base_correct",
    ])
    content.append("end M2Inner.Data")
    emit(folder / "InnerDataBase.lean", content)
    # A definition in a checked numerical certificate is the actual input here.
    # Historical chunks share boundary nodes; checking these twice is harmless.
    datasets = [
        ("HistoricalShell", 257, "1/100000", "171/(50*256)", "1",
         lambda s, n: f"((M2Quadrature.shellNodes[{s // 16}]!).take {n})", 0),
        ("HistoricalTent", 1025, "1/100000", "11/(2*1024)", "1",
         lambda s, n: f"((M2Quadrature.tentNodes[{s // 16}]!).take {n})", 0),
        ("NewShell", 1025, "1/10000000", "171/(50*1024)", "1000000",
         lambda s, n: f"((M2Variation.Nodes.shellHeights.drop {s}).take {n})", 0),
        ("Hybrid", 1024, "1/10000000", "459/(100*1024)", "1000000",
         lambda s, n: f"(((M2Variation.Nodes.hybridRows.drop {s}).take {n}).map M2Variation.Row.height)", 1),
    ]
    for label, size, eta, step, factor, source, shift in datasets:
        firsts = list(range(0, size - (1 if label.startswith("Historical") else 0), 16))
        if pilot:
            firsts = firsts[:1]
        for page in range(0, len(firsts), 8):
            module = f"InnerData{label}{page // 8:02d}"
            lines = ["import InnerDataBase", "import QuadratureNodes", "import VariationNodes",
                     f"namespace M2Inner.Data.{module}", *header]
            for s in firsts[page : page + 8]:
                count = 17 if label.startswith("Historical") else min(16, size - s)
                if pilot:
                    count = 1
                rows = source(s, count)
                name = f"checked{s}"
                lines.extend([
                    f"theorem {name} : ({rows}).length = {count} ∧",
                    f"    audit base {s + shift} ({eta}) ({step}) {factor} {rows} = true := by decide +kernel",
                    f"#print axioms {name}",
                ])
            lines.append(f"end M2Inner.Data.{module}")
            emit(folder / (module + ".lean"), lines)
    if not pilot:
        shell_join(folder)
        ray_integral(folder)
        historical_integrals(folder)
        historical_join(folder, "Shell", 256, "171/(50*256)")
        historical_join(folder, "Tent", 1024, "11/(2*1024)")
    print(f"Wrote inner-mesh {'pilot' if pilot else 'full'} modules to {folder}")


def historical_integrals(folder):
    emit(folder / "InnerDataZZHistorical.lean", [
        "import InnerDataZOldShell", "import InnerDataZOldTent", "import HistoricalClosure",
        "open M2Closure.Historical M2Inner.Data MeasureTheory",
        "namespace M2Closure.Cloud", "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
        "private abbrev ss := OldShellAudit.heights",
        "private abbrev ts := OldTentAudit.heights",
        "private theorem si : ∀ i : Fin 257, 0 < height ss i - shellD^2/4 ∧",
        "  1/(height ss i - shellD^2/4) ≤ shellUp ss i := by decide +kernel",
        "private theorem sc : (∑ j ∈ Finset.range 256, shellD*(shellUp ss j+shellUp ss (j+1))/2) ≤",
        "  224317133072661453965919/12800000000000000000000 := by decide +kernel",
        "private theorem tm : (4273805665871673898407547006718653/527765581332480000000000000000000 : ℚ) ≤",
        "  ∑ j ∈ Finset.range 1024, tentD^4*hats 1024 j (th ts j) (th ts (j+1))/60 := by decide +kernel",
        "private theorem sa : M2Inner.audit base 0 oldEta shellD 1 ss = true := by",
        "  have h1 : (1/100000 : ℚ) = oldEta := rfl",
        "  have h2 : (171/(50*256) : ℚ) = shellD := by unfold shellD; norm_num",
        "  have h := OldShellAudit.all_nodes",
        "  rw [h1, h2] at h",
        "  exact h",
        "private theorem ta : M2Inner.audit base 0 oldEta tentD 1 ts = true := by",
        "  have h1 : (1/100000 : ℚ) = oldEta := rfl",
        "  have h2 : (11/(2*1024) : ℚ) = tentD := by unfold tentD; norm_num",
        "  have h := OldTentAudit.all_nodes",
        "  rw [h1, h2] at h",
        "  exact h",
        "theorem historical_shell_integral : (∫ z in (0:ℝ)..(171/50),",
        "  1/M2Gaussian.overlap (z+1/100000)) ≤ 224317133072661453965919/12800000000000000000000 :=",
        "  shell ss base base_correct OldShellAudit.count sa si sc",
        "theorem historical_tent_integral : 4273805665871673898407547006718653/527765581332480000000000000000000 ≤",
        "  ∫ z in (0:ℝ)..(11/2), (11/2-z)*z^2*M2Gaussian.overlap (z+1/100000) :=",
        "  tent ts base base_correct OldTentAudit.count ta tm",
        "#print axioms historical_shell_integral", "#print axioms historical_tent_integral",
        "end M2Closure.Cloud",
    ])


def shell_join(folder):
    lines = [f"import InnerDataNewShell{i:02d}" for i in range(9)]
    lines.extend(["namespace M2Inner.Data.ShellAudit", "set_option maxRecDepth 65536",
                  "set_option maxHeartbeats 0"])
    args = "(1/10000000) (171/(50*1024)) 1000000"
    hs = "M2Variation.Nodes.shellHeights"
    for s in reversed(range(0, 1025, 16)):
        n = min(16, 1025 - s)
        chunk = f"(({hs}.drop {s}).take {n})"
        cert = f"InnerDataNewShell{s // 128:02d}.checked{s}"
        if s == 1024:
            lines.append(f"private def tail{s} : List Nat := {chunk}")
            lines.append(f"private theorem join{s} : audit base {s} {args} tail{s} = true := {cert}.2")
            continue
        lines.append(f"private def tail{s} : List Nat := {chunk} ++ tail{s + n}")
        lines.extend([
            f"private theorem join{s} : audit base {s} {args} tail{s} = true := by",
            f"  apply join_audits base {chunk} tail{s+n} {s} {s+n} {args}",
            f"  · rw [{cert}.1]",
            f"  · exact {cert}.2",
            f"  · exact join{s+n}",
        ])
    lines.extend([
        f"theorem all_nodes : audit base 0 {args} {hs} = true := by",
        f"  have h : {hs} = tail0 := by decide +kernel",
        "  exact h.symm ▸ join0",
        "#print axioms all_nodes",
        "end M2Inner.Data.ShellAudit",
    ])
    emit(folder / "InnerDataZShell.lean", lines)


def historical_join(folder, label, cells, step):
    pages = (cells + 127) // 128
    lines = [f"import InnerDataHistorical{label}{i:02d}" for i in range(pages)]
    if label == "Tent":
        lines.append("import InnerDataZOldShell")
    lines.extend([f"namespace M2Inner.Data.Old{label}Audit", "set_option maxRecDepth 65536",
                  "set_option maxHeartbeats 0"])
    if label == "Shell":
        lines.extend([
            "theorem take_audit (base xs : List Nat) (offset n : Nat) (eta step : ℚ) (factor : Nat)",
            "    (h : audit base offset eta step factor xs = true) :",
            "    audit base offset eta step factor (xs.take n) = true := by",
            "  have h' : audit base offset eta step factor (xs.take n ++ xs.drop n) = true := by",
            "    simpa only [List.take_append_drop] using h",
            "  rw [audit_append] at h'",
            "  exact (Bool.and_eq_true_iff.mp h').1",
            "#print axioms take_audit",
        ])
    table = f"M2Quadrature.{label.lower()}Nodes"
    args = f"(1/100000) ({step}) 1"
    for s in reversed(range(0, cells, 16)):
        full = f"(({table}[{s // 16}]!).take 17)"
        cert = f"InnerDataHistorical{label}{s // 128:02d}.checked{s}"
        if s == cells - 16:
            lines.append(f"private def tail{s} : List Nat := {full}")
            lines.append(f"private theorem joined{s} : audit base {s} {args} tail{s} = true := {cert}.2")
        else:
            part = f"({full}.take 16)"
            lines.extend([
                f"private def tail{s} : List Nat := {part} ++ tail{s+16}",
                f"private theorem joined{s} : audit base {s} {args} tail{s} = true := by",
                f"  apply join_audits base {part} tail{s+16} {s} {s+16} {args}",
                f"  · simp only [List.length_take, {cert}.1]; decide",
                f"  · exact OldShellAudit.take_audit base {full} {s} 16 {args} {cert}.2",
                f"  · exact joined{s+16}",
            ])
    lines.extend([
        "def heights : List Nat := tail0",
        f"theorem all_nodes : audit base 0 {args} heights = true := joined0",
        f"theorem count : heights.length = {cells+1} := by decide +kernel",
        "#print axioms all_nodes",
        "#print axioms count",
        f"end M2Inner.Data.Old{label}Audit",
    ])
    emit(folder / f"InnerDataZOld{label}.lean", lines)


def ray_integral(folder):
    emit(folder / "InnerDataZZRay.lean", [
        "import InnerDataZShell", "import AuditedShell",
        "open M2Closure M2Inner.Data MeasureTheory",
        "namespace M2Closure.Cloud",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
        "private abbrev hs := M2Variation.Nodes.shellHeights",
        "private theorem inverses : ∀ i : Fin 1025,",
        "    0 < low hs i - corr ∧ 1 / (low hs i - corr) ≤ upper hs i := by decide +kernel",
        "private theorem cost : (∑ j ∈ Finset.range 1024,",
        "    shellStep * (upper hs j + upper hs (j+1))/2) ≤ ceilingCost := by decide +kernel",
        "private theorem sa : M2Inner.audit base 0 (1/10000000) shellStep 1000000 hs = true := by",
        "  unfold shellStep",
        "  exact ShellAudit.all_nodes",
        "theorem actual_integral :",
        "    (∫ z in (0:ℝ)..(171/50), 1/M2Gaussian.overlap (z+1/10000000)) ≤",
        "      224242185950591247/12800000000000000 :=",
        "  audited_shell hs base base_correct (by decide +kernel) sa inverses cost",
        "theorem actual_strict_margin :",
        "    6*(∫ z in (0:ℝ)..(171/50), 1/M2Gaussian.overlap (z+1/10000000)) <",
        "      (1621026597/1000000000 : ℝ)^2*(171/50)^3 :=",
        "  (mul_le_mul_of_nonneg_left actual_integral (by norm_num : (0:ℝ) ≤ 6)).trans_lt (by norm_num)",
        "#print axioms actual_integral", "#print axioms actual_strict_margin",
        "end M2Closure.Cloud",
    ])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-dir", type=Path, required=True)
    parser.add_argument("--pilot", action="store_true")
    opts = parser.parse_args()
    generate(opts.emit_dir, opts.pilot)
