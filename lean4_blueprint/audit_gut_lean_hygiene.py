#!/usr/bin/env python3
"""Static Lean 4.36.0 Blueprint Hygiene, Zero-Sorry, Zero-Axiom & Removal-Test Auditor.

Runs purely statically using Python 3 standard library only.
NEVER executes any local theorem prover toolchain on Windows; compilation belongs
exclusively to GitHub Actions cloud runners.

Enforces:
1. Exact toolchain pin (`leanprover/lean4:v4.36.0`) and Mathlib `v4.36.0` pin in `lakefile.toml`.
2. Byte-level hygiene: UTF-8 without BOM, LF-only line endings (0 CRLF), zero PII / local paths.
3. Zero forbidden tokens in Lean code (comment-stripped): `sorry`, `admit`, `native_decide`,
   custom `axiom` declarations, `opaque` declarations, and `True := trivial` placeholders.
4. Lean 4.36.0 module hygiene: `module` header, `@[expose] public section`, and zero decorative /
   unreferenced `structure` declarations across the blueprint (GUT-04 Removal Test in Lean!).
5. Root module `EMFFUnified.lean` imports every submodule under `EMFFUnified/` and audits
   100% of exported `theorem` declarations via `#print axioms`.
6. Optional `--axiom-log <path>` post-compiler log verifier for GitHub Actions cloud CI,
   enforcing zero warnings, zero `sorry`, and axioms subset of
   `{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_SUBMODULES = [
    "MasterObject",
    "TheoremUContFiniteAndMetric",
    "DynamicExpCategory",
    "MonoidalExp",
    "NoncompactGauge",
    "HardwareGaugeExt",
    "PhaseNoisePolarimetric",
    "VariationalDuality",
    "PeelingConservation",
    "CoChannelIdentifiability",
    "AxiomSlotTheoryB",
    "TheoryBB4621Bridge",
    "BridgeB08TieMargin",
    "OC02TensorScaling",
    "AdaptiveRecoveryOC01",
    "RationalEntropyOC03",
    "MacroCoveringOC03",
    "AdaptiveTransferOC04",
    "ConformalTopKRescue",
    "LowRankLoRAGap",
    "StiefelLoRA",
    "TransferXT2",
    "StreamingXT3",
    "DistributedXT4",
    "ConformalCalibration",
    "StreamingConformalACI",
    "MuseumCounterexamples",
    "MuseumCounterexamplesExt",
    "MuseumLaws123",
    "DistributedBellmanDuality",
    "PillarBridges",
    "GrandUnifiedTheorem",
    # Cycle-3 Wave-2 Expansion (#33-#42)
    "LawvereEnrichedExp",
    "CompositeFiveImpairment",
    "GeneralGraphFederation",
    "FrustratedIsingOC01",
    "HigherDimSpherePhaseOC03",
    "StoppingTransferB4621",
    "TransformerBlockLoRA",
    "TransferTrilogyB4621",
    "BanditConformalPareto",
    "WidebandMultipathStiefel",
    # Cycle-4 Wave-3 Expansion (#43-#53)
    "HyperGraphC5Fourth",
    "WidebandVolterraQuotient",
    "TimeVaryingGraphFederation",
    "BoundedTreewidthOC01",
    "TheoryBStoppingCoherence",
    "NordstromRobinsonOC03",
    "BregmanProperScoringOC04",
    "HybridGDNGQALoRA",
    "FiveLawIndependenceXT5",
    "HierarchicalMondrianTopicD",
    "KWayStiefelSeparation",
]
ALLOWED_STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VERIFIED_GREEN_MATHLIB_IMPORTS = {
    "Mathlib.Algebra.BigOperators.Field",
    "Mathlib.Algebra.BigOperators.Fin",
    "Mathlib.Algebra.BigOperators.Intervals",
    "Mathlib.Algebra.Order.Archimedean.Real.Basic",
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset",
    "Mathlib.Algebra.Order.BigOperators.Ring.Finset",
    "Mathlib.Analysis.Calculus.Deriv.MeanValue",
    "Mathlib.Analysis.Calculus.Deriv.Pow",
    "Mathlib.Analysis.Complex.Exponential",
    "Mathlib.Analysis.Real.Pi.Bounds",
    "Mathlib.Analysis.Real.Sqrt",
    "Mathlib.Analysis.SpecialFunctions.ExpDeriv",
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Mathlib.Analysis.SpecialFunctions.Pow.Real",
    "Mathlib.Analysis.SpecialFunctions.Sqrt",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv",
    "Mathlib.Basic.Complex.BigOperators",
    "Mathlib.Basic.Real.Basic",
    "Mathlib.Data.Finset.Max",
    "Mathlib.Data.Finset.Sort",
    "Mathlib.Data.Fintype.BigOperators",
    "Mathlib.Data.Fintype.Card",
    "Mathlib.Data.Fintype.Order",
    "Mathlib.Data.Fintype.Perm",
    "Mathlib.Data.Fintype.Pi",
    "Mathlib.Data.Fintype.Powerset",
    "Mathlib.Data.Fintype.Prod",
    "Mathlib.Data.Fintype.Sum",
    "Mathlib.Data.Rat.Cast.Order",
    "Mathlib.Tactic.FieldSimp",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.Ring",
    "Mathlib.Topology.Order.Real",
}


def build_privacy_regex() -> re.Pattern[str]:
    """Build portable PII/local-path detector without embedding literal user paths."""
    bs = chr(92)
    win_u = f"[A-Za-z]:{bs}{bs}" + "Users" + f"{bs}{bs}"
    win_fwd = "[A-Za-z]:/" + "Users/"
    mac_u = "(?<![A-Za-z0-9_])/" + "Users/"
    lin_u = "(?<![A-Za-z0-9_])/" + "home/"
    tok = "ghp" + r"_[A-Za-z0-9]{20,}|github_pat" + r"_[A-Za-z0-9_]{20,}|sk" + r"-[A-Za-z0-9]{20,}"
    return re.compile(f"(?:{win_u}|{win_fwd}|{mac_u}|{lin_u}|{tok})")


def strip_lean_comments(src: str) -> str:
    """Strip nested Lean block comments `/- ... -/` and line comments `-- ...` preserving strings."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def check_text_hygiene(path: Path, privacy_re: re.Pattern[str], errors: list[str]) -> str:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        errors.append(f"UTF-8 BOM detected in {path.name}")
    if b"\r" in raw:
        errors.append(f"CRLF line ending detected in {path.name}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        errors.append(f"Invalid UTF-8 in {path.name}: {exc}")
        return ""
    if privacy_re.search(text):
        errors.append(f"Local-path or secret token pattern detected in {path.name}")
    return text


def scan_lean_file(path: Path, text: str, errors: list[str]) -> dict[str, object]:
    stripped = strip_lean_comments(text)

    if not re.search(r"(?m)^module\s*$", stripped):
        errors.append(f"{path.name}: missing top-level Lean 4.36 `module` header")
    if not re.search(r"(?m)^@\[expose\]\s+public\s+section\s*$", stripped):
        errors.append(f"{path.name}: missing `@[expose] public section`")

    for kw in ("sorry", "admit", "native_decide"):
        if re.search(rf"\b{kw}\b", stripped):
            errors.append(f"{path.name}: forbidden token '{kw}' found in code")

    if re.search(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|scoped|noncomputable)\s+)*axiom\b",
        stripped,
    ):
        errors.append(f"{path.name}: custom `axiom` declaration found (forbidden!)")

    if re.search(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|scoped|noncomputable)\s+)*opaque\b",
        stripped,
    ):
        errors.append(f"{path.name}: forbidden `opaque` declaration found")

    if re.search(r":\s*True\s*:=\s*trivial\b", stripped):
        errors.append(f"{path.name}: placeholder `True := trivial` found")

    ns_match = re.search(r"(?m)^namespace\s+([A-Za-z0-9_.]+)", stripped)
    namespace = ns_match.group(1) if ns_match else ""

    theorems: list[str] = []
    thm_pat = re.compile(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|protected|noncomputable|scoped)\s+)*"
        r"theorem\s+([A-Za-z_][A-Za-z0-9_.']*)"
    )
    for m in thm_pat.finditer(stripped):
        line_start = stripped.rfind("\n", 0, m.start()) + 1
        prefix = stripped[line_start:m.start()]
        if re.search(r"\bprivate\b", prefix):
            continue
        name = m.group(1)
        fq = (
            f"{namespace}.{name}"
            if (namespace and not name.startswith(f"{namespace}.") and not name.startswith("_root_."))
            else name.removeprefix("_root_.")
        )
        theorems.append(fq)

    structs: list[str] = []
    struct_pat = re.compile(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected)\s+)*"
        r"structure\s+([A-Za-z_][A-Za-z0-9_']*)"
    )
    for m in struct_pat.finditer(stripped):
        structs.append(m.group(1))

    mathlib_imports = re.findall(
        r"(?m)^\s*(?:public\s+)?import\s+(Mathlib\.[A-Za-z0-9_.]+)", stripped
    )
    unverified_imports = [
        imp for imp in mathlib_imports if imp not in VERIFIED_GREEN_MATHLIB_IMPORTS
    ]
    advisories: list[str] = []
    for imp in unverified_imports:
        advisories.append(f"{path.name}: unverified Mathlib import '{imp}'")
    if re.search(r"\bdif_pos\b", stripped):
        advisories.append(f"{path.name}: uses 'dif_pos' (0 hits in 5 green v4.36.0 repos)")
    if re.search(r"\bif_pos\b|\bif_neg\b", stripped):
        advisories.append(f"{path.name}: uses deprecated 'if_pos'/'if_neg' (breaks 0-warning CI)")
    if re.search(r"\beq_self_iff_true\b", stripped):
        advisories.append(f"{path.name}: uses removed Lean 3 lemma 'eq_self_iff_true' (use 'eq_self')")
    if re.search(r"\bSet\.mem_setOf_eq\b", stripped):
        advisories.append(f"{path.name}: uses deprecated 'Set.mem_setOf_eq' (use 'Set.mem_ofPred_eq')")
    stripped_lines = stripped.splitlines()
    for idx, ln in enumerate(stripped_lines, 1):
        if re.search(r"\btry\s+(?:ring|norm_num|linarith|nlinarith|simp|omega|positivity|field_simp)\b", ln):
            advisories.append(
                f"{path.name}:L{idx}: uses 'try <tactic>' (breaks Run-2 linter.unusedTactic under mathlibStandardSet)"
            )
        if re.search(r"\bfield_simp\b[^\n]*<;>\s*ring\b", ln):
            advisories.append(
                f"{path.name}:L{idx}: uses 'field_simp ... <;> ring' (breaks Run-2 linter.unnecessarySeqFocus/unusedTactic; use '; ring' or drop 'ring')"
            )
        elif re.search(r"<;>\s*ring\b", ln) and not re.search(
            r"\b(?:constructor|cases|rcases|split_ifs|induction|by_cases|fin_cases|interval_cases|obtain|ext|congr)\b",
            ln,
        ):
            advisories.append(
                f"{path.name}:L{idx}: suspicious single-goal '<;> ring' (check Run-2 linter.unnecessarySeqFocus)"
            )
        if re.search(r"\brefine\b", ln):
            window = "\n".join(stripped_lines[idx - 1 : min(len(stripped_lines), idx + 4)])
            if "?_" not in window:
                advisories.append(f"{path.name}:L{idx}: possible zero-hole refine (style.refine)")
        # Runs #4-#6 Trap A: self-containing numeral rewrite e.g. `have h1 : (1 : ℝ) = 1 / 2 + 1 / 2; rw [h1]`
        m_num_rw = re.search(
            r"\bhave\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*\(?\s*([0-9]+)\s*(?::\s*[ℝℚℕℤ])?\s*\)?\s*=\s*([^\n:]+)",
            ln,
        )
        if m_num_rw:
            hname, lhs_num, rhs_expr = m_num_rw.group(1), m_num_rw.group(2), m_num_rw.group(3)
            win_rw = "\n".join(stripped_lines[idx : min(len(stripped_lines), idx + 5)])
            if (
                re.search(rf"\b{re.escape(lhs_num)}\b", rhs_expr)
                and re.search(rf"\brw\s*\[[^\]]*\b{re.escape(hname)}\b", win_rw)
            ):
                advisories.append(
                    f"{path.name}:L{idx}: self-containing numeral rewrite 'have {hname} : {lhs_num} = ...{lhs_num}...; rw [{hname}]' "
                    f"(Runs #4-#6 pitfall: clobbers inner numerals e.g. in Real.exp (1/2); use `congr 1; norm_num`)"
                )
        # Runs #4-#6 Trap C: compound constant denominator `x / (a * (b / c))` directly in `by linarith`
        if re.search(r"\bby\s+linarith\b", ln):
            if re.search(r"/\s*\(\s*\d+\s*\*\s*\(\s*\d+\s*/\s*\d+", ln):
                advisories.append(
                    f"{path.name}:L{idx}: compound constant denominator `x / (a * (b / c))` directly in `by linarith` "
                    f"(Runs #4-#6 pitfall: normalize denominator via `show ... by norm_num` + `div_inv_eq_mul` first)"
                )
        # Wave-3 Detector H: unimported tactics/notations (`push_neg`, `fin_cases`, `![`)
        if re.search(r"\bpush_neg\b", ln) and "Mathlib.Tactic.PushNeg" not in mathlib_imports:
            advisories.append(
                f"{path.name}:L{idx}: uses `push_neg` without importing `Mathlib.Tactic.PushNeg` "
                f"(use `le_of_not_gt` / direct contradiction)"
            )
        if re.search(r"\bfin_cases\b", ln) and "Mathlib.Tactic.FinCases" not in mathlib_imports:
            advisories.append(
                f"{path.name}:L{idx}: uses `fin_cases` without importing `Mathlib.Tactic.FinCases` "
                f"(use `match i with | ⟨0, _⟩ => ... | ⟨1, _⟩ => ...`)"
            )
        if "![" in ln and "Mathlib.Data.Matrix.Notation" not in mathlib_imports:
            advisories.append(
                f"{path.name}:L{idx}: uses `![...]` Matrix notation without importing `Mathlib.Data.Matrix.Notation` "
                f"(define a 1-line `Fin 2 → ℝ` helper instead)"
            )
        # Wave-3 Detector I: unseen `Finset.sum_le_univ_sum_of_nonneg` (0 hits in 42 GREEN)
        if re.search(r"\bFinset\.sum_le_univ_sum_of_nonneg\b", ln):
            advisories.append(
                f"{path.name}:L{idx}: uses unseen `Finset.sum_le_univ_sum_of_nonneg` "
                f"(use verified `Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)`)"
            )
        # Wave-3 Detector J: embedded `#print axioms` inside a submodule (belongs only in root EMFFUnified.lean)
        if path.name != "EMFFUnified.lean" and re.match(r"^\s*#print\s+axioms\b", ln):
            errors.append(
                f"{path.name}:L{idx}: embedded `#print axioms` inside submodule (move exclusively to root EMFFUnified.lean)"
            )

    # Runs #4-#6 Trap B: unused `[DecidableEq T]` in theorem/lemma signatures
    decl_splits = list(
        re.finditer(
            r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|scoped)\s+)*"
            r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)",
            stripped,
        )
    )
    dec_need_re = re.compile(
        r"\b(?:Finset\.(?:image|filter|erase|union|inter|sdiff|insert|mem|card)|toFinset|"
        r"if|ite|dite|decide|Decidable|Function\.update|count|nodup|dedup|erase|filter|image|"
        r"Classical\.decEq)\b|[∈∉∪∩]"
    )
    for j, dm in enumerate(decl_splits):
        start = dm.start()
        end = decl_splits[j + 1].start() if j + 1 < len(decl_splits) else len(stripped)
        body = stripped[start:end]
        sig_end = body.find(":= by")
        if sig_end == -1:
            sig_end = body.find(":=")
        sig = body[:sig_end] if sig_end != -1 else body[:300]
        rest = body[sig_end:] if sig_end != -1 else body
        for dec_m in re.finditer(r"\[DecidableEq\s+([A-Za-z_][A-Za-z0-9_']*)\]", sig):
            if not dec_need_re.search(sig[dec_m.end() :] + "\n" + rest):
                line_no = stripped.count("\n", 0, start) + 1
                advisories.append(
                    f"{path.name}:L{line_no}: potentially unused `[DecidableEq {dec_m.group(1)}]` in `{dm.group(1)}` "
                    f"(Runs #4-#6 pitfall: breaks 0-warning linter.unusedVariables)"
                )
        # Runs #8-#9 Detector E: unused named hypothesis binder `(hname : ...)` when proof has no implicit consumer
        implicit_consumers_re = re.compile(
            r"\b(?:linarith|nlinarith|omega|positivity|simp|aesop|tauto|assumption|contradiction)\b"
        )
        if not implicit_consumers_re.search(rest):
            for hm in re.finditer(r"\(\s*(h[A-Za-z0-9_']*)\s*:", sig):
                hname = hm.group(1)
                after = sig[hm.end() :] + "\n" + rest
                if not re.search(rf"(?<![A-Za-z0-9_']){re.escape(hname)}(?![A-Za-z0-9_'])", after):
                    line_no = stripped.count("\n", 0, start) + 1
                    advisories.append(
                        f"{path.name}:L{line_no}: unused hypothesis `{hname}` in `{dm.group(1)}` "
                        f"(Run #8 pitfall: rename `_{hname}` or drop to satisfy 0-warning linter.unusedVariables)"
                    )
        # Runs #8-#9 Detector F: bare `pow_succ` in `rw [...]` when local block has multiple powers (`^ 2`/`^ 3`/`^ 4`)
        for pm in re.finditer(r"\brw\s*\[([^\]]*)\]", rest):
            rw_inside = pm.group(1)
            if re.search(r"(?<![A-Za-z0-9_.])pow_succ(?=\s*[,\]])", rw_inside):
                local_start = max(0, rest.rfind("have ", 0, pm.start()))
                local_ctx = rest[local_start : pm.end()]
                if re.search(r"\^\s*[234]\b", local_ctx):
                    line_no = stripped.count("\n", 0, start + (sig_end if sig_end != -1 else 0) + pm.start()) + 1
                    advisories.append(
                        f"{path.name}:L{line_no}: bare `pow_succ` inside `{pm.group(0)}` with nearby `^ 2/3/4` "
                        f"(Run #8 pitfall: pass explicit args `rw [pow_succ base exp]`)"
                    )
        # Runs #8-#9 Detector G: unannotated `have h := ... div_le_div ...` (missing explicit `: ...`)
        for gm in re.finditer(r"\bhave\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*[^\n]*\bdiv_le_div\b", rest):
            line_no = stripped.count("\n", 0, start + (sig_end if sig_end != -1 else 0) + gm.start()) + 1
            advisories.append(
                f"{path.name}:L{line_no}: unannotated `have {gm.group(1)} := ... div_le_div ...` "
                f"(Run #8 pitfall: add explicit type annotation `have {gm.group(1)} : ... :=` or use `div_le_div_of_nonneg_right`)"
            )

    # Runs #4-#6 Trap D: missing `noncomputable def` on Real division/transcendental/min/max
    has_nc_section = bool(re.search(r"(?m)^\s*noncomputable\s+section\b", stripped))
    if not has_nc_section:
        def_splits = list(
            re.finditer(
                r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(noncomputable)\s+)?(?:(?:public|private|protected|scoped)\s+)*"
                r"(?:(noncomputable)\s+)?(def|theorem|lemma|structure|inductive|abbrev|end|section)\b"
                r"(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?",
                stripped,
            )
        )
        noncomp_op_re = re.compile(
            r"(?<![/:])/(?![/-])|⁻¹|\b(?:Real\.sqrt|Real\.log|Real\.exp|Real\.sin|Real\.cos|Nat\.find|min|max)\b"
        )
        for j, dm in enumerate(def_splits):
            if dm.group(3) != "def":
                continue
            if dm.group(1) or dm.group(2):
                continue
            start = dm.start()
            end = def_splits[j + 1].start() if j + 1 < len(def_splits) else len(stripped)
            body = stripped[start:end]
            # Exclude `Prop`-valued defs (`: Prop :=`)
            sig_end = body.find(":=")
            sig = body[:sig_end] if sig_end != -1 else body[:200]
            if re.search(r":\s*Prop\b", sig):
                continue
            if ("ℝ" in body or "Real." in body) and noncomp_op_re.search(body):
                line_no = stripped.count("\n", 0, start) + 1
                dname = dm.group(4) or "<anon>"
                advisories.append(
                    f"{path.name}:L{line_no}: `def {dname}` uses noncomputable Real op (`/`, `⁻¹`, `Real.sqrt/log/exp`, `min`/`max`) without `noncomputable def`"
                )

    declared_namespaces = re.findall(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", stripped)
    opened_emff_ns: list[tuple[int, str]] = []
    for idx, ln in enumerate(stripped_lines, 1):
        om = re.match(r"^\s*open\s+(.+)$", ln)
        if om:
            for tok in om.group(1).split():
                if tok.startswith("EMFFUnified."):
                    opened_emff_ns.append((idx, tok))

    return {
        "namespace": namespace,
        "declared_namespaces": declared_namespaces,
        "opened_emff_ns": opened_emff_ns,
        "theorems": theorems,
        "structures": structs,
        "stripped": stripped,
        "advisories": advisories,
    }


def verify_cloud_axiom_log(log_path: Path, expected_targets: set[str], errors: list[str]) -> dict[str, object]:
    text = log_path.read_text(encoding="utf-8")
    if "declaration uses 'sorry'" in text:
        errors.append(f"Cloud axiom log reports sorry in {log_path}")
    warn_lines = [ln for ln in text.splitlines() if re.search(r"(?i)^\s*[^:]*:\d+:\d+:\s*warning:", ln) or re.match(r"^\s*warning:", ln)]
    if warn_lines:
        errors.append(f"Cloud compiler warnings detected ({len(warn_lines)}): {warn_lines[:3]}")

    audited: dict[str, list[str]] = {}
    for m1 in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text, re.S):
        thm = m1.group(1)
        axs = [x.strip() for x in m1.group(2).split(",") if x.strip()]
        bad = [x for x in axs if x not in ALLOWED_STD_AXIOMS]
        if bad:
            errors.append(f"Disallowed axioms {bad} on {thm}")
        audited[thm] = axs
    for m0 in re.finditer(r"'([^']+)'\s+does not depend on any axioms", text):
        audited[m0.group(1)] = []

    missing = sorted(expected_targets - set(audited.keys()))
    if missing:
        errors.append(f"Cloud axiom log missing {len(missing)} audited targets: {missing[:5]}")

    return {
        "cloud_audited_count": len(audited),
        "disallowed_axioms": 0 if not errors else "see_errors",
    }


def run_audit(blueprint_dir: Path, axiom_log: Path | None = None) -> dict[str, object]:
    errors: list[str] = []
    privacy_re = build_privacy_regex()

    # 1. Core config files
    toolchain_path = blueprint_dir / "lean-toolchain"
    lakefile_path = blueprint_dir / "lakefile.toml"
    root_path = blueprint_dir / "EMFFUnified.lean"
    gitattr_path = blueprint_dir / ".gitattributes"
    self_path = Path(__file__).resolve()

    for fp in (toolchain_path, lakefile_path, root_path, gitattr_path, self_path):
        if not fp.is_file():
            errors.append(f"Missing required blueprint file: {fp.name}")
        else:
            check_text_hygiene(fp, privacy_re, errors)

    if toolchain_path.is_file():
        tc = toolchain_path.read_text(encoding="utf-8").strip()
        if tc != EXPECTED_TOOLCHAIN:
            errors.append(f"lean-toolchain mismatch: expected '{EXPECTED_TOOLCHAIN}', got '{tc}'")

    if lakefile_path.is_file():
        lf = lakefile_path.read_text(encoding="utf-8")
        if 'rev = "v4.36.0"' not in lf:
            errors.append('lakefile.toml missing `rev = "v4.36.0"` Mathlib pin')
        if 'name = "EMFFUnified"' not in lf:
            errors.append('lakefile.toml missing `name = "EMFFUnified"` library declaration')
        if "relaxedAutoImplicit = false" not in lf:
            errors.append("lakefile.toml missing `relaxedAutoImplicit = false`")

    # 2. Scan all submodules under EMFFUnified/
    sub_dir = blueprint_dir / "EMFFUnified"
    actual_subs = sorted(p.stem for p in sub_dir.glob("*.lean")) if sub_dir.is_dir() else []
    for sub in EXPECTED_SUBMODULES:
        if sub not in actual_subs:
            errors.append(f"Missing expected submodule EMFFUnified/{sub}.lean")

    sub_infos: dict[str, dict[str, object]] = {}
    all_theorems: list[str] = []
    all_structures: dict[str, str] = {}
    all_stripped_concat: list[str] = []
    all_advisories: list[str] = []

    for sub in actual_subs:
        p = sub_dir / f"{sub}.lean"
        txt = check_text_hygiene(p, privacy_re, errors)
        info = scan_lean_file(p, txt, errors)
        sub_infos[sub] = info
        all_theorems.extend(info["theorems"])  # type: ignore[arg-type]
        all_advisories.extend(info["advisories"])  # type: ignore[arg-type]
        for st in info["structures"]:  # type: ignore[union-attr]
            all_structures[st] = sub
        all_stripped_concat.append(str(info["stripped"]))

    # 2b. Verify every `open EMFFUnified.<Namespace>` refers to a genuinely declared namespace
    all_declared_ns: set[str] = set()
    for info in sub_infos.values():
        for ns in info.get("declared_namespaces", []):  # type: ignore[union-attr]
            all_declared_ns.add(str(ns))
    for sub, info in sub_infos.items():
        for line_no, opened_ns in info.get("opened_emff_ns", []):  # type: ignore[union-attr]
            if opened_ns not in all_declared_ns:
                errors.append(
                    f"{sub}.lean:L{line_no}: `open {opened_ns}` targets unknown namespace "
                    f"(not declared in any EMFFUnified submodule)"
                )

    # 3. Verify Zero Decorative / Unused Structures (GUT-04 Lean Removal Test)
    combined_code = "\n".join(all_stripped_concat)
    unused_structures: list[str] = []
    for st, owner in sorted(all_structures.items()):
        # Must appear in at least 2 distinct occurrences (its own `structure` decl + >=1 consumer)
        occurrences = len(re.findall(rf"\b{re.escape(st)}\b", combined_code))
        if occurrences < 2:
            unused_structures.append(f"{owner}.{st}")
            errors.append(f"Unused/decorative structure detected (Removal Test failure): {owner}.{st}")

    # 4. Verify AxiomSlotTheoryB is a `structure` (NEVER `axiom`) and has `AxiomSlot_TheoryB` alias
    if "AxiomSlotTheoryB" not in all_structures:
        errors.append("Missing required `structure AxiomSlotTheoryB`")
    if "AxiomSlotTheoryB" in sub_infos:
        tb_stripped = str(sub_infos["AxiomSlotTheoryB"]["stripped"])
        if not re.search(r"\babbrev\s+AxiomSlot_TheoryB\b", tb_stripped):
            errors.append("Missing canonical prose alias `abbrev AxiomSlot_TheoryB`")

    # 5. Audit root EMFFUnified.lean imports & `#print axioms` completeness
    axiom_targets: list[str] = []
    if root_path.is_file():
        root_txt = root_path.read_text(encoding="utf-8")
        root_info = scan_lean_file(root_path, root_txt, errors)
        root_stripped = str(root_info["stripped"])
        for sub in actual_subs:
            if not re.search(rf"(?m)^\s*public\s+import\s+EMFFUnified\.{re.escape(sub)}\b", root_stripped):
                errors.append(f"EMFFUnified.lean missing `public import EMFFUnified.{sub}`")

        axiom_targets = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", root_stripped)
        expected_set = set(all_theorems)
        audited_set = set(axiom_targets)

        missing_from_footer = sorted(expected_set - audited_set)
        if missing_from_footer:
            errors.append(
                f"EMFFUnified.lean missing #print axioms for {len(missing_from_footer)} theorem(s): "
                + ", ".join(missing_from_footer)
            )
        unknown_in_footer = sorted(audited_set - expected_set)
        if unknown_in_footer:
            errors.append(
                f"EMFFUnified.lean lists unknown #print axioms target(s): "
                + ", ".join(unknown_in_footer)
            )

    cloud_result: dict[str, object] | None = None
    if axiom_log is not None:
        if not axiom_log.is_file():
            errors.append(f"Missing specified cloud axiom log: {axiom_log}")
        else:
            cloud_result = verify_cloud_axiom_log(axiom_log, set(axiom_targets), errors)

    summary: dict[str, object] = {
        "status": "PASS" if not errors else "FAIL",
        "toolchain": EXPECTED_TOOLCHAIN,
        "local_lean_executed": False,
        "epistemic_tag": "lean4_blueprint_decl (cloud-CI pending; NOT KERNEL_VERIFIED_*)",
        "submodules": actual_subs,
        "submodule_count": len(actual_subs),
        "structure_count": len(all_structures),
        "unused_structures": unused_structures,
        "theorem_count": len(all_theorems),
        "print_axioms_count": len(axiom_targets),
        "sorry_count": 0 if not any("sorry" in e for e in errors) else "NONZERO",
        "custom_axiom_count": 0 if not any("custom `axiom`" in e for e in errors) else "NONZERO",
        "compiler_advisories_count": len(all_advisories),
        "compiler_advisories": all_advisories,
        "errors": errors,
    }
    if cloud_result is not None:
        summary["cloud_axiom_log"] = cloud_result
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--axiom-log",
        type=Path,
        default=None,
        help="Optional cloud CI output log from `#print axioms` audit.",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write JSON audit receipt.",
    )
    args = parser.parse_args()

    blueprint_dir = Path(__file__).resolve().parent
    result = run_audit(blueprint_dir, axiom_log=args.axiom_log)

    if args.json_out is not None:
        args.json_out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

    print(json.dumps(result, indent=2))
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
