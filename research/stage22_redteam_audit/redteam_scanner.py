"""Deterministic static, AST, prose, CRLF, and semantic red-team scanner for Stage 22 v2.

Simulates a combined NeurIPS/ICML Senior Area Chair + Astra 6.3 Persistent pre-flight
reviewer hunting Dot2API #59-class defects across all 15 Stage 22 v2 packages plus
CRLF checkout brittleness across all `research/stage22_*/tests/*.py` (and reporting
`publication/stage22_*/tests/*.py` separately).

Pure Python standard library only. Strictly read-only on audited targets.
Never runs `lean`, `lake`, or `elan`, never opens `blind64`, never touches GPU/network.
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import sys
from typing import Any, Iterable, Mapping

AUDIT_SCHEMA_ID = "stage22_redteam_findings_v1"

TARGET_PACKAGES: tuple[str, ...] = (
    "research/stage22_host_1a_v2",
    "research/stage22_codecs_v2",
    "research/stage22_phys_1b_v2",
    "research/stage22_stats_v2",
    "research/stage22_parity_strict",
    "research/stage22_glrt_calib",
    "research/stage22_ticket_v2",
    "research/stage22_r2_audit",
    "research/stage22_bcont_1c_v2",
    "research/stage22_l4_engine",
    "research/stage22_formal_sync",
    "publication/stage22_main_ml_v2",
    "publication/stage22_paper_a_v2",
    "publication/stage22_paper_b_v2",
    "publication/stage22_companion_note",
)

_BS = chr(92)
_CR = chr(13)
_LF = chr(10)
_ESCAPED_CR = re.escape(_BS) + "r"
_ESCAPED_CRLF = re.escape(_BS) + "r" + re.escape(_BS) + "n"
_LITERAL_CR = _BS + "r"
_LITERAL_CRLF = _BS + "r" + _BS + "n"

_SEVERITY_RANK = {"P0": 0, "P1": 1, "P2": 2}

_CP_FN_RE = re.compile(r"(?:clopper_pearson|cp_upper|cp_ub|cp_zero)", re.I)
_CTRL_KEY_RE = re.compile(r"(?:power_?68|null_?68)", re.I)
_PVAL_CONTEXT_RE = re.compile(
    r"(?:^|_)(?:p_?vals?|p_?value|raw_p|p_?raw|p_?map|holm|bonf|fdr|pval)", re.I
)
_HOLM_FN_RE = re.compile(r"(?:holm|bonferroni|fwer|adjust_p|stepdown)", re.I)
_FALLBACK_LITERALS = frozenset({"BATCHED_CACHED", "base352", "base_352", "legacy_352"})
_CODEC_DRIFT_TOKENS = ("base352", "base_352", "legacy_352")

_A_ALIAS_TARGET_RE = re.compile(r"(?:^|_)(?:a_exact|u_gt_v_err_a|err_a)(?:$|_)", re.I)
_FULL_ROOT_SRC_RE = re.compile(
    r"(?:full_root|strict_roots?|strict_acc|b2_comp_strict|all_root_strict|root_strict)", re.I
)
_CF64_RE = re.compile(r"(?:^|_)cf64(?:$|_)", re.I)
_T12_RE = re.compile(r"(?:^|_)t12(?:$|_)", re.I)

_RECEIPT_GUARD_RE = re.compile(
    r"(?:receipt|sha256|verify_|load_verified|hmac|signature|digest|checksum|status)", re.I
)
_NEGATED_PROSE_RE = re.compile(
    r"(?:not|never|no|forbid|forbidden|ban|banned|prohibit|prohibited|must\s+not|do\s+not|don't|cannot|can't|reject|avoid|exclude|excluding|without|zero|false)\b",
    re.I,
)

# Prose patterns: (rule_id, severity, regex, allow_negation_guard, message, fix)
_PROSE_RULES: tuple[tuple[str, str, re.Pattern[str], bool, str, str], ...] = (
    (
        "RT07_PROSE_193_NEW",
        "P0",
        re.compile(r"\b193\s+new\s+(?:theorems?|declarations?|lemmas?|propositions?)\b", re.I),
        True,
        "Overclaims 193 as new theorems; actual breakdown is 177 frozen baseline + 16 new public declarations = 193.",
        "Replace '193 new theorems' with '177 frozen + 16 additive = 193 total public Lean declarations (190 theorem, 1 lemma, 2 demoted propositions by paper role)'.",
    ),
    (
        "RT07_PROSE_STAGE10_PROVED_16",
        "P0",
        re.compile(r"stage\s*10.{0,45}(?:proved?|certified?|source\s+of).{0,30}\b16\b", re.I),
        True,
        "Misattributes the 16 Stage22_CFO_Unwrap declarations to Stage 10 CI (Run 50447271747); proof source is Unwrap Run 50444329180.",
        "Attribute the 16 public declarations solely to Unwrap Actions Run 50444329180, not Stage 10 CI Run 50447271747.",
    ),
    (
        "RT07_PROSE_CRT_30DB_LEAN",
        "P0",
        re.compile(r"crt.{0,65}30\s*(?:" + _BS + r",)?\s*d?b.{0,55}(?:formally\s+proved?|proved?\s+in\s+lean|lean\s+proved?|machine[\s\-]*checked)", re.I),
        True,
        "Conflates noiseless algebraic CRT(256,255) Lean uniqueness with empirical >= 30 dB AWGN reliability.",
        "Separate noiseless coprime CRT(256,255) Lean uniqueness from the empirical >= 30 dB AWGN hypothesis (NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS).",
    ),
    (
        "RT07_PROSE_REAL_RF_VERIFIED",
        "P1",
        re.compile(r"real[\s\-]*rf[\s\-]*(?:verified|validated|certified|confirmed)", re.I),
        True,
        "Claims real-RF verification where live 4 GB IQ cache may be absent (CACHE_ABSENT) or offline archive replay only.",
        "Label as 'HISTORICAL_OFFLINE_ARCHIVE replay' or 'CACHE_ABSENT (pending fresh RF capture)' instead of 'real-RF verified'.",
    ),
    (
        "RT07_PROSE_GPU_VERIFIED",
        "P1",
        re.compile(r"\bgpu[\s\-]*(?:verified|certified|proven|proved)\b", re.I),
        True,
        "Claims GPU verification in text that must distinguish mock/CPU diagnostics from live L4 receipts.",
        "Cite exact SHA-256-verified live L4 receipt ID or state 'pending live L4 receipt'.",
    ),
    (
        "RT07_PROSE_177_TO_185",
        "P2",
        re.compile(r"177\s*(?:->|→|" + re.escape(_BS) + r"to)\s*185"),
        True,
        "References superseded 177 -> 185 headline count rather than landed 177 + 16 = 193.",
        "Update to '177 frozen + 16 Stage22_CFO_Unwrap = 193 total public declarations (per Dot #59 Clause #6)'.",
    ),
)


@dataclass(frozen=True)
class Finding:
    rule_id: str
    category: str
    severity: str
    path: str
    line: int
    snippet: str
    message: str
    fix: str

    def sort_key(self) -> tuple[int, str, str, int, str]:
        return (
            _SEVERITY_RANK.get(self.severity, 9),
            self.rule_id,
            self.path,
            self.line,
            self.message,
        )

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _trim(line: str, limit: int = 180) -> str:
    s = line.strip()
    # Replace raw escape sequences so emitted JSON contains zero backslashes
    # (CI hygiene replaces backslash with slash, colliding with network-share regex).
    s = s.replace(_LITERAL_CRLF, "<CRLF>").replace(_LITERAL_CR, "<CR>").replace(_BS + "n", "<LF>")
    s = s.replace(_BS, "<BS>")
    return s if len(s) <= limit else s[: limit - 3] + "..."


def _line_of(lines: list[str], lineno: int) -> str:
    if 1 <= lineno <= len(lines):
        return _trim(lines[lineno - 1])
    return ""


def _call_name(node: ast.Call) -> str:
    if isinstance(node.func, ast.Name):
        return node.func.id
    if isinstance(node.func, ast.Attribute):
        return node.func.attr
    return ""


def _is_int_zero(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and type(node.value) is int and node.value == 0


def _is_bool_to_float_ifexp(node: ast.AST) -> bool:
    if not isinstance(node, ast.IfExp):
        return False
    if not (isinstance(node.body, ast.Constant) and isinstance(node.orelse, ast.Constant)):
        return False
    if type(node.body.value) is float and type(node.orelse.value) is float:
        return {node.body.value, node.orelse.value} == {0.0, 1.0}
    return False


def _is_float_of_bool_call(node: ast.AST) -> bool:
    if not (isinstance(node, ast.Call) and _call_name(node) == "float" and len(node.args) == 1):
        return False
    arg = node.args[0]
    return isinstance(arg, (ast.Compare, ast.BoolOp, ast.UnaryOp)) or (
        isinstance(arg, ast.Call) and _call_name(arg) == "bool"
    )


def _expr_contains_bool_to_float(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if _is_bool_to_float_ifexp(sub) or _is_float_of_bool_call(sub):
            return True
    return False


def _is_fraction_reconstruction_binop(node: ast.BinOp) -> bool:
    if not isinstance(node.op, ast.Mult):
        return False
    for side_list, side_cnt in ((node.left, node.right), (node.right, node.left)):
        if (
            isinstance(side_list, ast.List)
            and len(side_list.elts) == 1
            and isinstance(side_list.elts[0], ast.Constant)
            and side_list.elts[0].value in (0, 1, True, False)
        ):
            for sub in ast.walk(side_cnt):
                if isinstance(sub, ast.Call) and _call_name(sub) in ("round", "int", "ceil", "floor"):
                    return True
    return False


def _is_exists_call(node: ast.AST) -> bool:
    if not isinstance(node, ast.Call):
        return False
    if isinstance(node.func, ast.Attribute) and node.func.attr in ("exists", "is_file"):
        return True
    return False


def _test_has_exists_check(test: ast.AST) -> bool:
    return any(_is_exists_call(sub) for sub in ast.walk(test))


def _target_names(target: ast.AST) -> list[str]:
    names: list[str] = []
    for sub in ast.walk(target):
        if isinstance(sub, ast.Name):
            names.append(sub.id)
        elif isinstance(sub, ast.Attribute):
            names.append(sub.attr)
    return names


def _build_parent_map(tree: ast.AST) -> dict[ast.AST, ast.AST]:
    parents: dict[ast.AST, ast.AST] = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parents[child] = parent
    return parents


def _enclosing_func_name(node: ast.AST, parents: Mapping[ast.AST, ast.AST]) -> str:
    cur: ast.AST | None = node
    while cur is not None:
        if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef)):
            return cur.name
        cur = parents.get(cur)
    return ""


def _is_in_main_guard(node: ast.AST, parents: Mapping[ast.AST, ast.AST]) -> bool:
    cur: ast.AST | None = node
    while cur is not None:
        if isinstance(cur, ast.If):
            txt = ast.unparse(cur.test)
            if "__name__" in txt and "__main__" in txt:
                return True
        cur = parents.get(cur)
    return False


def _contains_negative_guard(line: str, match_start: int, match_end: int) -> bool:
    prefix = line[:match_start]
    window = prefix[-55:]
    matched = line[match_start:match_end]
    return bool(_NEGATED_PROSE_RE.search(window) or _NEGATED_PROSE_RE.search(matched))


def scan_python_source(
    source: str,
    rel_path: str = "<synthetic>.py",
    *,
    is_test: bool = False,
) -> list[Finding]:
    """Run AST + static Dot #59-class detectors on a Python source string."""
    findings: list[Finding] = []
    lines = source.splitlines()
    try:
        tree = ast.parse(source, filename=rel_path)
    except SyntaxError as exc:
        return [
            Finding(
                rule_id="RT00_SYNTAX_ERROR",
                category="syntax",
                severity="P1",
                path=rel_path,
                line=int(exc.lineno or 1),
                snippet=_line_of(lines, int(exc.lineno or 1)),
                message=f"Python syntax error prevents AST inspection: {exc.msg}",
                fix="Fix syntax error so AST red-team verification can run cleanly.",
            )
        ]

    if is_test:
        return findings

    parents = _build_parent_map(tree)
    bool_float_vars: set[str] = set()

    # First pass: track variables assigned directly from bool-to-float expressions.
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and _expr_contains_bool_to_float(node.value):
            for t in node.targets:
                for nm in _target_names(t):
                    bool_float_vars.add(nm)
        elif isinstance(node, ast.AnnAssign) and node.value is not None and _expr_contains_bool_to_float(node.value):
            for nm in _target_names(node.target):
                bool_float_vars.add(nm)

    # Track functions whose names look like live pipeline / CLI / loader entrypoints.
    live_fn_re = re.compile(r"^(?:cmd_|run_|eval_|evaluate_|train_|load_|build_)", re.I)

    for node in ast.walk(tree):
        fn_name = _enclosing_func_name(node, parents)
        in_cli = fn_name in ("_cli", "main") or _is_in_main_guard(node, parents)
        in_fixture_builder = fn_name.startswith("make_valid_") or "poison_pill" in rel_path

        # RT01: Hardcoded 0 in Clopper-Pearson call or control-event counter dict
        if isinstance(node, ast.Call):
            cname = _call_name(node)
            if _CP_FN_RE.search(cname):
                hardcoded_zero = False
                if node.args and _is_int_zero(node.args[0]):
                    hardcoded_zero = True
                for kw in node.keywords:
                    if kw.arg in ("k", "k_events", "hits", "events") and _is_int_zero(kw.value):
                        hardcoded_zero = True
                if hardcoded_zero:
                    is_helper_or_ref = (
                        fn_name == "clopper_pearson_zero_upper_1s"
                        or in_cli
                        or "reference" in fn_name.lower()
                        or "table" in fn_name.lower()
                        or "power_sim" in rel_path
                    )
                    sev = "P2" if is_helper_or_ref else "P0"
                    findings.append(
                        Finding(
                            rule_id="RT01_HARDCODED_CP_ZERO",
                            category="hardcoded_cp_zero",
                            severity=sev,
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Call to `{cname}` passes literal integer `0` as event count.",
                            fix="Pass the observed deduplicated event count `k_events` (including any false admission), never literal `0`.",
                        )
                    )

            # RT02 (direct call): bool-to-float expression passed into Holm / Bonferroni adjuster
            if _HOLM_FN_RE.search(cname):
                all_arg_nodes = list(node.args) + [kw.value for kw in node.keywords]
                bad_direct = any(_expr_contains_bool_to_float(a) for a in all_arg_nodes)
                bad_var = any(
                    isinstance(sub, ast.Name) and sub.id in bool_float_vars
                    for a in all_arg_nodes
                    for sub in ast.walk(a)
                )
                if bad_direct or bad_var:
                    findings.append(
                        Finding(
                            rule_id="RT02_BOOL_TO_PVALUE_HOLM",
                            category="bool_to_pvalue_holm",
                            severity="P0",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Boolean-to-float (0.0/1.0) indicator feeds statistical adjuster `{cname}`.",
                            fix="Compute real root-level paired p-values (e.g., exact unconditional / Tango score inversion) before Holm/Bonferroni adjustment.",
                        )
                    )

            # RT04: `.get(key, fallback)` with silent fallback literal
            if (
                isinstance(node.func, ast.Attribute)
                and node.func.attr == "get"
                and len(node.args) >= 2
                and isinstance(node.args[1], ast.Constant)
                and isinstance(node.args[1].value, str)
                and node.args[1].value in _FALLBACK_LITERALS
            ):
                val = node.args[1].value
                findings.append(
                    Finding(
                        rule_id="RT04_SILENT_LIVE_FALLBACK",
                        category="silent_live_fallback",
                        severity="P0" if val == "BATCHED_CACHED" else "P1",
                        path=rel_path,
                        line=int(node.lineno),
                        snippet=_line_of(lines, node.lineno),
                        message=f"Silent `.get()` fallback to `{val!r}`.",
                        fix=f"Fail closed with `KeyError`/`ValueError` when missing instead of defaulting to `{val!r}`.",
                    )
                )

            # RT05 (call kwargs): CF64 <-> T12 or a_exact/err_a <-> full_root/strict
            for kw in node.keywords:
                if not kw.arg:
                    continue
                rhs_txt = ast.unparse(kw.value)
                if _CF64_RE.search(kw.arg) and _T12_RE.search(rhs_txt):
                    findings.append(
                        Finding(
                            rule_id="RT05_METRIC_ALIASING",
                            category="metric_aliasing",
                            severity="P0",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Keyword `{kw.arg}` aliases CF64 metric from T12 expression `{_trim(rhs_txt, 80)}`.",
                            fix="Evaluate and pass dedicated CF64 results separately from T12 double-flip results.",
                        )
                    )
                elif _T12_RE.search(kw.arg) and _CF64_RE.search(rhs_txt):
                    findings.append(
                        Finding(
                            rule_id="RT05_METRIC_ALIASING",
                            category="metric_aliasing",
                            severity="P0",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Keyword `{kw.arg}` aliases T12 metric from CF64 expression `{_trim(rhs_txt, 80)}`.",
                            fix="Pass independent T12 evaluator counts (`t12_strict / 16`), never CF64 counts.",
                        )
                    )

        # RT01 (dict): power_68 / null_68 hardcoded to 0 outside threshold specs & fixture builders
        if isinstance(node, ast.Dict) and not in_fixture_builder:
            for k, v in zip(node.keys, node.values):
                if (
                    isinstance(k, ast.Constant)
                    and isinstance(k.value, str)
                    and _CTRL_KEY_RE.search(k.value)
                    and _is_int_zero(v)
                ):
                    kl = k.value.lower()
                    if any(w in kl for w in ("max", "thresh", "limit", "expected", "target")):
                        continue
                    findings.append(
                        Finding(
                            rule_id="RT01_HARDCODED_CTRL_ZERO",
                            category="hardcoded_cp_zero",
                            severity="P0",
                            path=rel_path,
                            line=int(k.lineno),
                            snippet=_line_of(lines, k.lineno),
                            message=f"Control-event counter `{k.value}` is hardcoded to literal `0`.",
                            fix=f"Populate `{k.value}` from actual observed control-panel hits across B1, B_ABST, B2-jump, and B2-comp.",
                        )
                    )
                # RT05 (dict): CF64 <-> T12 and a_exact/u_gt_v_err_a <-> full_root/strict
                if isinstance(k, ast.Constant) and isinstance(k.value, str):
                    kstr = k.value
                    rhs_txt = ast.unparse(v)
                    if (_CF64_RE.search(kstr) and _T12_RE.search(rhs_txt)) or (
                        _T12_RE.search(kstr) and _CF64_RE.search(rhs_txt)
                    ):
                        findings.append(
                            Finding(
                                rule_id="RT05_METRIC_ALIASING",
                                category="metric_aliasing",
                                severity="P0",
                                path=rel_path,
                                line=int(k.lineno),
                                snippet=_line_of(lines, k.lineno),
                                message=f"Dict key `{kstr}` aliases CF64/T12 across `{_trim(rhs_txt, 80)}`.",
                                fix="Bind each key strictly to its own independent evaluator output.",
                            )
                        )
                    if _A_ALIAS_TARGET_RE.search(kstr) and _FULL_ROOT_SRC_RE.search(rhs_txt):
                        # Ignore benign exact-field lookups referencing `a_exact` itself
                        if "a_exact" not in rhs_txt.lower() and "ok_a" not in rhs_txt.lower() and "a_hit" not in rhs_txt.lower():
                            findings.append(
                                Finding(
                                    rule_id="RT05_METRIC_ALIASING",
                                    category="metric_aliasing",
                                    severity="P0",
                                    path=rel_path,
                                    line=int(k.lineno),
                                    snippet=_line_of(lines, k.lineno),
                                    message=f"Field metric `{kstr}` appears aliased from full-root strict expression `{_trim(rhs_txt, 80)}`.",
                                    fix="Compute `A_exact` and `u>v ERR_A` strictly from per-root slot-A predictions and `u>v` subset filtering.",
                                )
                            )

        # RT02 (assignment / dict): bool-to-float assigned to p-value / Holm / Bonferroni variable or dict entry
        if isinstance(node, ast.Assign):
            targets_txt = " ".join(_target_names(t)[0] for t in node.targets if _target_names(t))
            if _PVAL_CONTEXT_RE.search(targets_txt) and _expr_contains_bool_to_float(node.value):
                # Exclude scalar point-mass boundary branches (delta0 >= +/-1 or obs_se == 0.0)
                is_boundary_branch = False
                cur_n: ast.AST | None = node
                while cur_n is not None:
                    par = parents.get(cur_n)
                    if isinstance(par, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        break
                    if isinstance(par, ast.If):
                        cond_txt = ast.unparse(par.test)
                        if ("d0" in cond_txt and ("1.0" in cond_txt or "-1.0" in cond_txt)) or ("obs_se == 0" in cond_txt):
                            is_boundary_branch = True
                            break
                    cur_n = par
                if not is_boundary_branch:
                    findings.append(
                        Finding(
                            rule_id="RT02_BOOL_TO_PVALUE_HOLM",
                            category="bool_to_pvalue_holm",
                            severity="P0",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Boolean-to-float (0.0/1.0) expression assigned to statistical variable `{targets_txt}`.",
                            fix="Replace boolean-to-float indicator with a real exact/calibrated p-value from per-root paired outcomes.",
                        )
                    )
            # RT05 (assignment): CF64 <-> T12 and a_exact/u_gt_v_err_a <-> full_root
            rhs_txt = ast.unparse(node.value)
            if (_CF64_RE.search(targets_txt) and _T12_RE.search(rhs_txt)) or (
                _T12_RE.search(targets_txt) and _CF64_RE.search(rhs_txt)
            ):
                findings.append(
                    Finding(
                        rule_id="RT05_METRIC_ALIASING",
                        category="metric_aliasing",
                        severity="P0",
                        path=rel_path,
                        line=int(node.lineno),
                        snippet=_line_of(lines, node.lineno),
                        message=f"Assignment `{targets_txt}` aliases CF64 and T12 via `{_trim(rhs_txt, 80)}`.",
                        fix="Keep CF64 and T12 counts sourced from separate, independent evaluators.",
                    )
                )
            if _A_ALIAS_TARGET_RE.search(targets_txt) and _FULL_ROOT_SRC_RE.search(rhs_txt):
                if "a_exact" not in rhs_txt.lower() and "ok_a" not in rhs_txt.lower() and "a_hit" not in rhs_txt.lower():
                    findings.append(
                        Finding(
                            rule_id="RT05_METRIC_ALIASING",
                            category="metric_aliasing",
                            severity="P0",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Assignment `{targets_txt}` aliases field-level metric from full-root expression `{_trim(rhs_txt, 80)}`.",
                            fix="Compute `A_exact` and `u>v ERR_A` directly from per-root slot-A fields and `u>v` mask.",
                        )
                    )

        # RT03: Summary-fraction reconstruction `[1] * round(acc * n)`
        if isinstance(node, ast.BinOp) and _is_fraction_reconstruction_binop(node):
            if not in_cli:
                findings.append(
                    Finding(
                        rule_id="RT03_FRACTION_RECONSTRUCTION",
                        category="fraction_reconstruction",
                        severity="P0",
                        path=rel_path,
                        line=int(node.lineno),
                        snippet=_line_of(lines, node.lineno),
                        message="Binary per-root vector reconstructed via `[1]/[0] * round/int(...)` instead of raw per-root outcomes.",
                        fix="Persist and consume raw per-root 0/1 arrays (`root_id`-aligned) instead of reconstructing from summary rates.",
                    )
                )

        # RT04: `x or "base352"` / `x or "BATCHED_CACHED"` / `x or "legacy_352"`
        if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.Or):
            for val_node in node.values[1:]:
                if isinstance(val_node, ast.Constant) and val_node.value in _FALLBACK_LITERALS:
                    lit = str(val_node.value)
                    findings.append(
                        Finding(
                            rule_id="RT04_SILENT_LIVE_FALLBACK",
                            category="silent_live_fallback",
                            severity="P0" if lit == "BATCHED_CACHED" else "P1",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Silent `or {lit!r}` fallback substitutes default execution mode/codec on empty input.",
                            fix=f"Require explicit validated mode/codec and raise `ValueError` instead of falling back to `{lit!r}`.",
                        )
                    )

        # RT04: `except` handler silently returning/assigning fallback literals or mock=True
        if isinstance(node, ast.ExceptHandler):
            for sub in ast.walk(node):
                if isinstance(sub, ast.Constant) and isinstance(sub.value, str) and sub.value in _FALLBACK_LITERALS:
                    lit = sub.value
                    findings.append(
                        Finding(
                            rule_id="RT04_SILENT_LIVE_FALLBACK",
                            category="silent_live_fallback",
                            severity="P0",
                            path=rel_path,
                            line=int(sub.lineno),
                            snippet=_line_of(lines, sub.lineno),
                            message=f"Exception handler falls back to `{lit!r}` instead of failing closed.",
                            fix="Re-raise or fail closed; allow serial fallback only when explicitly verified.",
                        )
                    )
                if (
                    isinstance(sub, ast.keyword)
                    and sub.arg == "mock"
                    and isinstance(sub.value, ast.Constant)
                    and sub.value.value is True
                ):
                    findings.append(
                        Finding(
                            rule_id="RT04_SILENT_LIVE_FALLBACK",
                            category="silent_live_fallback",
                            severity="P0",
                            path=rel_path,
                            line=int(sub.lineno),
                            snippet=_line_of(lines, sub.lineno),
                            message="Exception handler silently falls back to `mock=True`.",
                            fix="Fail closed instead of switching to mock mode on error.",
                        )
                    )

        # RT04: `mock: bool = True` default in live function signatures
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and live_fn_re.search(node.name):
            all_args = list(node.args.args)
            pos_defaults = [None] * (len(all_args) - len(node.args.defaults)) + list(node.args.defaults)
            for arg, dflt in zip(all_args, pos_defaults):
                if arg.arg == "mock" and isinstance(dflt, ast.Constant) and dflt.value is True:
                    findings.append(
                        Finding(
                            rule_id="RT04_DEFAULT_MOCK_TRUE",
                            category="silent_live_fallback",
                            severity="P1",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Live entrypoint `{node.name}` defaults `mock=True`; callers omitting `mock=False` silently run mock mode.",
                            fix="Default `mock: bool = False` so mock execution requires explicit opt-in.",
                        )
                    )
            for arg, dflt in zip(node.args.kwonlyargs, node.args.kw_defaults):
                if arg.arg == "mock" and isinstance(dflt, ast.Constant) and dflt.value is True:
                    findings.append(
                        Finding(
                            rule_id="RT04_DEFAULT_MOCK_TRUE",
                            category="silent_live_fallback",
                            severity="P1",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message=f"Live entrypoint `{node.name}` defaults keyword-only `mock=True`; callers omitting `mock=False` silently run mock mode.",
                            fix="Default `mock: bool = False` so live execution is the default and mock is explicit.",
                        )
                    )

        # RT06: File-existence shortcut bypassing receipt/qualification checks
        if isinstance(node, ast.If) and _test_has_exists_check(node.test):
            # Ignore fail-closed `if not p.exists():` or `if p is None or not p.is_file():`
            def _is_negated_exists(test_expr: ast.AST) -> bool:
                if isinstance(test_expr, ast.UnaryOp) and isinstance(test_expr.op, ast.Not) and _test_has_exists_check(test_expr.operand):
                    return True
                if isinstance(test_expr, ast.BoolOp) and isinstance(test_expr.op, ast.Or):
                    return any(_is_negated_exists(v) for v in test_expr.values)
                return False

            if not _is_negated_exists(node.test):
                body_src = "\n".join(ast.unparse(stmt) for stmt in node.body)
                has_bypass_action = any(isinstance(s, (ast.Continue, ast.Return)) for stmt in node.body for s in ast.walk(stmt)) or (
                    "torch.load" in body_src
                )
                has_receipt_guard = bool(_RECEIPT_GUARD_RE.search(body_src))
                # Unlink/cleanup (`unlink()`) is benign house-keeping, not qualification bypass
                is_cleanup_only = all(
                    isinstance(stmt, ast.Expr) and "unlink(" in ast.unparse(stmt)
                    for stmt in node.body
                )
                if has_bypass_action and (not has_receipt_guard) and (not is_cleanup_only):
                    findings.append(
                        Finding(
                            rule_id="RT06_FILE_EXISTENCE_BYPASS",
                            category="file_existence_bypass",
                            severity="P0",
                            path=rel_path,
                            line=int(node.lineno),
                            snippet=_line_of(lines, node.lineno),
                            message="Positive `.exists()` / `.is_file()` branch skips work or loads weights without verifying receipt/SHA-256 qualification.",
                            fix="Validate matching receipt status, codec_name, and SHA-256 before resuming or skipping any stage.",
                        )
                    )

        # RT04 (conditional): `if ... "BATCHED_CACHED" else "SERIAL_B1_UNCACHED"` check — info/note only when unconditional
        if isinstance(node, ast.IfExp):
            body_val = node.body.value if isinstance(node.body, ast.Constant) else None
            else_val = node.orelse.value if isinstance(node.orelse, ast.Constant) else None
            if else_val == "BATCHED_CACHED":
                findings.append(
                    Finding(
                        rule_id="RT04_SILENT_LIVE_FALLBACK",
                        category="silent_live_fallback",
                        severity="P0",
                        path=rel_path,
                        line=int(node.lineno),
                        snippet=_line_of(lines, node.lineno),
                        message="Ternary `else 'BATCHED_CACHED'` defaults to cached batched mode on failure/absence.",
                        fix="Default the false/missing branch to fail-closed error or verified `SERIAL_B1_UNCACHED`.",
                    )
                )
            elif body_val == "BATCHED_CACHED" and else_val != "SERIAL_B1_UNCACHED":
                findings.append(
                    Finding(
                        rule_id="RT04_SILENT_LIVE_FALLBACK",
                        category="silent_live_fallback",
                        severity="P1",
                        path=rel_path,
                        line=int(node.lineno),
                        snippet=_line_of(lines, node.lineno),
                        message="Conditional selects `BATCHED_CACHED` without explicit `SERIAL_B1_UNCACHED` fallback.",
                        fix="Restrict `BATCHED_CACHED` strictly to parity-certified receipts and fall back to verified `SERIAL_B1_UNCACHED` or raise.",
                    )
                )

    return findings


def scan_prose_text(text: str, rel_path: str = "<synthetic>.md") -> list[Finding]:
    """Scan prose, LaTeX, JSON, or docstrings for Dot #59-prohibited overclaims."""
    findings: list[Finding] = []
    lines = text.splitlines()
    for lineno, line in enumerate(lines, 1):
        for rule_id, sev, rx, allow_neg, msg, fix in _PROSE_RULES:
            m = rx.search(line)
            if not m:
                continue
            if allow_neg and _contains_negative_guard(line, m.start(), m.end()):
                continue
            findings.append(
                Finding(
                    rule_id=rule_id,
                    category="prose_overclaims",
                    severity=sev,
                    path=rel_path,
                    line=lineno,
                    snippet=_trim(line),
                    message=msg,
                    fix=fix,
                )
            )
    return findings


def scan_crlf_test_source(
    source: str,
    rel_path: str = "research/stage22_demo/tests/test_demo.py",
) -> list[Finding]:
    """Detect raw-byte CRLF/CR assertions in test files that break under Windows `.gitattributes`."""
    findings: list[Finding] = []
    lines = source.splitlines()
    has_git_eol_guard = (
        "check-attr" in source
        or "_git_eol_is_crlf" in source
        or "is_clean_git_lf_checkout" in source
    )
    in_publication = rel_path.startswith("publication/")

    # Build match patterns without writing literal double backslashes or raw CR/LF bytes.
    cr_assert_re = re.compile(
        r"assertNotIn\s*\(\s*b?['\"](?:" + _ESCAPED_CRLF + "|" + _ESCAPED_CR + r")['\"]",
        re.I,
    )
    cr_in_re = re.compile(
        r"b?['\"](?:" + _ESCAPED_CRLF + "|" + _ESCAPED_CR + r")['\"]\s+(?:not\s+)?in\s+",
        re.I,
    )

    for lineno, line in enumerate(lines, 1):
        stripped = line.strip()
        if stripped.startswith("#"):
            continue
        is_hit = bool(cr_assert_re.search(line) or cr_in_re.search(line))
        if not is_hit:
            continue
        # Classify generated/temp-file checks, guarded checks, vs unguarded tracked-file checks.
        is_temp_var = bool(re.search(r"\b(?:encoded|p_crlf|bad_crlf|td|tmp|payload|out_file|s2_json_path)\b", line))
        is_index_var = bool(re.search(r"\b(?:idx_raw|blob\.stdout)\b", line))
        local_ctx = "\n".join(lines[max(0, lineno - 6) : lineno])
        has_local_os_guard = 'os.name != "nt"' in local_ctx or "os.name != 'nt'" in local_ctx or "skip_wt_crlf" in local_ctx
        if in_publication:
            msg = "[PUBLICATION_EXEMPT] Raw CR/CRLF byte check in publication test (protected by `/publication/** -text !eol`, brittle if copied to `research/**`)."
            sev = "P2"
        elif is_index_var:
            msg = "[GUARDED_GIT_INDEX] Raw CRLF check targets git index blob (safe across Windows `.gitattributes` checkouts)."
            sev = "P2"
        elif has_local_os_guard or (has_git_eol_guard and "assertNotIn" not in line):
            msg = "[GUARDED_OS_OR_GIT] Raw CR/CRLF check is guarded by `os.name != 'nt'` or `git check-attr` (low Windows brittleness)."
            sev = "P2"
        elif is_temp_var:
            msg = "[GENERATED_TMP] Raw CR/CRLF check targets generated/temp buffer (low checkout brittleness; enforces LF on writer output)."
            sev = "P2"
        else:
            msg = "[UNGUARDED_TRACKED] Brittle raw CR/CRLF byte check on tracked `research/stage22_*` file; `.gitattributes` enforces `* text=auto eol=crlf` on Windows checkouts."
            sev = "P2"
        findings.append(
            Finding(
                rule_id="RT08_CRLF_TEST_BRITTLENESS",
                category="crlf_test_brittleness",
                severity=sev,
                path=rel_path,
                line=lineno,
                snippet=_trim(line),
                message=msg,
                fix="Check git index blob (`git show :<path>`) or exempt clean `eol=crlf` checkouts via `git check-attr eol`, or add `/research/stage22_*/** -text !eol` (repo owner).",
            )
        )
    return findings


def _find_line(lines: list[str], needle: str, start: int = 1) -> int:
    for idx in range(max(1, start), len(lines) + 1):
        if needle in lines[idx - 1]:
            return idx
    return 0


def _read_lines(root: Path, rel: str) -> list[str]:
    p = root / rel
    if not p.is_file():
        return []
    return p.read_text(encoding="utf-8", errors="replace").splitlines()


def scan_cross_package_semantics(repo_root: Path) -> list[Finding]:
    """Run targeted cross-package semantic checks derived from Stage 22 v2 / Dot #59 audit."""
    findings: list[Finding] = []

    # RT09: Cross-package Ruling H6 flag contradiction
    host_rel = "research/stage22_host_1a_v2/train_eval_s22a_v2.py"
    c1_rel = "research/stage22_bcont_1c_v2/runner_1c_v2.py"
    l4_rel = "research/stage22_l4_engine/l4_accel_primitives.py"
    host_lines = _read_lines(repo_root, host_rel)
    c1_lines = _read_lines(repo_root, c1_rel)
    l4_lines = _read_lines(repo_root, l4_rel)
    host_req_true = any("p0_act_active_q_only=True requires isolate_q_gate=True" in ln for ln in host_lines)
    c1_req_true = any("compact_q_only=True requires isolate_q_gate=True" in ln for ln in c1_lines)
    l4_forbids_both = any("compact_q_only and isolate_q_gate are mutually exclusive" in ln for ln in l4_lines)
    if (host_req_true or c1_req_true) and l4_forbids_both:
        ln_h = _find_line(host_lines, "def validate_q_gate_flags")
        ln_c = _find_line(c1_lines, "def validate_h6_lora_flags")
        ln_l = _find_line(l4_lines, "def validate_qproj_flags")
        findings.append(
            Finding(
                rule_id="RT09_H6_FLAG_CONTRADICTION",
                category="semantic_cross_package",
                severity="P0",
                path=l4_rel,
                line=ln_l,
                snippet=_line_of(l4_lines, ln_l),
                message=(
                    f"Ruling H6 flag contradiction: `{host_rel}:{ln_h}` and `{c1_rel}:{ln_c}` require "
                    "`(compact/p0_act=True, isolate_q_gate=True)`, whereas `l4_accel_primitives.validate_qproj_flags` "
                    "rejects `(True, True)` and requires `(True, False)`."
                ),
                fix="Harmonize all three validators onto one canonical `(active_q_only, isolate_q_gate)` contract with shared cross-package test.",
            )
        )

    # RT10: Control counter omissions in train_eval_s22a_v2.py
    if host_lines:
        ln_sum = _find_line(host_lines, "total_hits = b1_hits + ab_hits + b2_comp_hits")
        if ln_sum > 0:
            findings.append(
                Finding(
                    rule_id="RT10_CONTROL_COUNTER_OMISSION",
                    category="semantic_control_counter",
                    severity="P0",
                    path=host_rel,
                    line=ln_sum,
                    snippet=_line_of(host_lines, ln_sum),
                    message="`_summarize_control_panel_hits` omits `b2_jump_hits` from `total_hits`; B2-jump false admissions on power_68/null_68 report 0.",
                    fix="Change to `total_hits = b1_hits + ab_hits + b2_comp_hits + b2_jump_hits` (and track deduplicated root IDs).",
                )
            )
        ln_p68 = _find_line(host_lines, '"power_68_count": ev_p68["B2"]["comp_strict_roots"]')
        if ln_p68 > 0:
            findings.append(
                Finding(
                    rule_id="RT10_CONTROL_COUNTER_OMISSION",
                    category="semantic_control_counter",
                    severity="P0",
                    path=host_rel,
                    line=ln_p68,
                    snippet=_line_of(host_lines, ln_p68),
                    message="`cmd_run_a_d0r_v2` passes only `B2.comp_strict_roots` for `power_68_count`/`null_68_count`, ignoring B1, B_ABST, and B2-jump.",
                    fix='Use `_summarize_control_panel_hits(ev_p68, count_key="power_68_count")["hit_count"]` (including `b2_jump_hits`) and same for `ev_n68`.',
                )
            )

        # RT11: Checkpoint missing codec_name & unreceipted A-S1 resume
        ln_save = _find_line(host_lines, "def save_verified_v2_checkpoint")
        ln_load = _find_line(host_lines, "def load_verified_v2_checkpoint")
        save_block = "\n".join(host_lines[ln_save - 1 : ln_save + 35])
        load_block = "\n".join(host_lines[ln_load - 1 : ln_load + 30])
        if "codec_name" not in save_block or "codec_name" not in load_block:
            findings.append(
                Finding(
                    rule_id="RT11_UNRECEIPTED_CKPT_NO_CODEC",
                    category="file_existence_bypass",
                    severity="P0",
                    path=host_rel,
                    line=ln_load,
                    snippet=_line_of(host_lines, ln_load),
                    message="`save_verified_v2_checkpoint` / `load_verified_v2_checkpoint` do not store or validate `codec_name`, enabling silent cross-codec checkpoint resume.",
                    fix="Persist `codec_name` in checkpoint payload and require `expected_codec_name` match inside `load_verified_v2_checkpoint`.",
                )
            )
        ln_d0r_load = _find_line(host_lines, 's1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"')
        d0r_block = "\n".join(host_lines[max(0, ln_d0r_load - 5) : ln_d0r_load + 20])
        if ln_d0r_load > 0 and "a_s1_v2_receipt" not in d0r_block and "PASS_SIGNAL_GROUNDED" not in d0r_block:
            findings.append(
                Finding(
                    rule_id="RT11_UNRECEIPTED_CKPT_NO_CODEC",
                    category="file_existence_bypass",
                    severity="P0",
                    path=host_rel,
                    line=ln_d0r_load,
                    snippet=_line_of(host_lines, ln_d0r_load),
                    message="`cmd_run_a_d0r_v2` loads `a_s1_final.pt` without verifying `a_s1_v2_receipt.json` (`PASS_SIGNAL_GROUNDED`, matching `codec_name` and SHA-256).",
                    fix="Verify `a_s1_v2_receipt.json` status, `codec_name`, and `checkpoint_lora_sha256` before loading `a_s1_final.pt`.",
                )
            )
        ln_s2_load = _find_line(host_lines, "s1_ckpt_path = source_ckpt if source_ckpt is not None")
        s2_block = "\n".join(host_lines[max(0, ln_s2_load - 5) : ln_s2_load + 20])
        if ln_s2_load > 0 and "a_s1_v2_receipt" not in s2_block and "PASS_SIGNAL_GROUNDED" not in s2_block:
            findings.append(
                Finding(
                    rule_id="RT11_UNRECEIPTED_CKPT_NO_CODEC",
                    category="file_existence_bypass",
                    severity="P0",
                    path=host_rel,
                    line=ln_s2_load,
                    snippet=_line_of(host_lines, ln_s2_load),
                    message="`cmd_run_a_s2_v2` loads `a_s1_final.pt` without verifying `a_s1_v2_receipt.json` (`PASS_SIGNAL_GROUNDED`, matching `codec_name` and SHA-256).",
                    fix="Verify `a_s1_v2_receipt.json` status, `codec_name`, and `checkpoint_lora_sha256` before launching A-S2.",
                )
            )

        # RT15: Fail-open defaults, scaling denominators, mock PASS, clamp fallbacks
        ln_cls = _find_line(host_lines, 'cache_ok = bool(impl_checks.get("cache_intact_all", True))')
        if ln_cls > 1:
            findings.append(
                Finding(
                    rule_id="RT15_FAIL_OPEN_GATE_DEFAULTS",
                    category="semantic_fail_open",
                    severity="P1",
                    path=host_rel,
                    line=ln_cls,
                    snippet=_line_of(host_lines, ln_cls),
                    message="`classify_a_d0r_stop_status_v2` defaults missing `impl_checks` keys (`cache_intact_all`, `bypass_passed`, `teacher_forcing`, `power_68_count`, `null_68_count`) to passing values.",
                    fix="Require all `impl_checks` keys explicitly and fail closed (`STOP_IMPLEMENTATION`) if any key is missing.",
                )
            )
        ln_scale = _find_line(host_lines, "b2_comp_strict / float(b2_n_i) >= 60.0 / 64.0")
        if ln_scale > 1:
            findings.append(
                Finding(
                    rule_id="RT15_DENOMINATOR_SCALING_BYPASS",
                    category="semantic_fail_open",
                    severity="P1",
                    path=host_rel,
                    line=ln_scale,
                    snippet=_line_of(host_lines, ln_scale),
                    message="`evaluate_a_s2_gate_v2` accepts arbitrary denominators via proportional scaling (e.g., `1/1` passes `60/64`).",
                    fix="Require exact denominators `b2_n == 64`, `nondeg64_n == 64`, and `t12_n == 16` for non-mock gate evaluation.",
                )
            )
        ln_mock_pass = _find_line(host_lines, "elif mock:")
        if ln_mock_pass > 1 and ln_mock_pass < len(host_lines) and 'status = "PASS"' in host_lines[ln_mock_pass]:
            findings.append(
                Finding(
                    rule_id="RT15_MOCK_EMITS_PASS",
                    category="silent_live_fallback",
                    severity="P1",
                    path=host_rel,
                    line=ln_mock_pass + 1,
                    snippet=_line_of(host_lines, ln_mock_pass + 1),
                    message='`cmd_run_a_s2_v2` emits `"status": "PASS"` when `mock=True` instead of a mock-scoped status.',
                    fix='Emit `status = "PASS_MOCK_DIAGNOSTIC"` when `mock=True` (matching `eval_1bt_frozen_host_v2.py`).',
                )
            )
        ln_d0r_pt = _find_line(host_lines, "pass_thresh=(0 if mock else S22A_V2_D0R_PASS_THRESH)")
        if ln_d0r_pt > 1:
            findings.append(
                Finding(
                    rule_id="RT15_MOCK_EMITS_PASS",
                    category="silent_live_fallback",
                    severity="P2",
                    path=host_rel,
                    line=ln_d0r_pt,
                    snippet=_line_of(host_lines, ln_d0r_pt),
                    message="`cmd_run_a_d0r_v2` sets `pass_thresh=0` under `mock=True`, allowing empty/zero mock runs to emit `PASS`.",
                    fix="Keep `S22A_V2_D0R_PASS_THRESH` and emit `PASS_MOCK_DIAGNOSTIC` for mock runs.",
                )
            )
        ln_gold_sub = _find_line(host_lines, "a_for_r3 = gold_a")
        if ln_gold_sub > 1:
            findings.append(
                Finding(
                    rule_id="RT15_DIAGNOSTIC_HYGIENE",
                    category="semantic_hygiene",
                    severity="P2",
                    path=host_rel,
                    line=ln_gold_sub,
                    snippet=_line_of(host_lines, ln_gold_sub),
                    message="`evaluate_s22a_v2_5replay_clamp` substitutes `a_for_r3 = gold_a` when `pred_a_digit is None` (later masked at L1757).",
                    fix="Skip the `free_A_clamp_B` forward call explicitly when `pred_a_digit is None` and record `None` instead of substituting `gold_a`.",
                )
            )
        ln_rescue = _find_line(host_lines, "if c_err_a_free > 0 else 1.0")
        if ln_rescue > 1:
            findings.append(
                Finding(
                    rule_id="RT15_DIAGNOSTIC_HYGIENE",
                    category="semantic_hygiene",
                    severity="P2",
                    path=host_rel,
                    line=ln_rescue,
                    snippet=_line_of(host_lines, ln_rescue),
                    message="`rescue_fraction_clamp_a` returns `1.0` when denominator `c_err_a_free == 0`.",
                    fix="Return `None` (undefined) when `c_err_a_free == 0` rather than `1.0`.",
                )
            )
        ln_pool = _find_line(host_lines, 'man["eval_4view_sum_items"] + man["forced_b2_sum_items"]')
        if ln_pool > 1:
            findings.append(
                Finding(
                    rule_id="RT15_DIAGNOSTIC_HYGIENE",
                    category="semantic_hygiene",
                    severity="P2",
                    path=host_rel,
                    line=ln_pool,
                    snippet=_line_of(host_lines, ln_pool),
                    message="`cmd_run_a_d0r_v2` pools `eval_4view_sum_items + forced_b2_sum_items` in `pv_diag`, mixing forced items into `per_view_b_given_gold_a_acc`.",
                    fix="Gate on `per_view_b_given_gold_a_acc_4view` (or evaluate forced items separately).",
                )
            )

    # RT12: wave_b_l4_plan.py Q6/Q7 requires_e1_signoff=False
    wb_rel = "research/stage22_l4_engine/wave_b_l4_plan.py"
    wb_lines = _read_lines(repo_root, wb_rel)
    if wb_lines:
        q_cur = ""
        for idx, line in enumerate(wb_lines, 1):
            m = re.search(r'"stage_id":\s*"(Q[0-7])"', line)
            if m:
                q_cur = m.group(1)
            if q_cur in ("Q6", "Q7") and '"requires_e1_signoff": False' in line:
                findings.append(
                    Finding(
                        rule_id="RT12_WAVEB_E1_SIGNOFF_FALSE",
                        category="semantic_gate_bypass",
                        severity="P0",
                        path=wb_rel,
                        line=idx,
                        snippet=_trim(line),
                        message=f"Stage `{q_cur}` sets `requires_e1_signoff: False`, contradicting docstring `[E1 SIGN-OFF GATE]` and Dot #59 ruling (no pre-authorization for Q6/Q7).",
                        fix=f'Set `"requires_e1_signoff": True` for `{q_cur}` and enforce it inside `validate_wave_b_manifest`.',
                    )
                )
        if not any("requires_e1_signoff" in ln for ln in wb_lines[285:405]):
            ln_val = _find_line(wb_lines, "def validate_wave_b_manifest")
            findings.append(
                Finding(
                    rule_id="RT12_WAVEB_E1_SIGNOFF_FALSE",
                    category="semantic_gate_bypass",
                    severity="P1",
                    path=wb_rel,
                    line=ln_val,
                    snippet=_line_of(wb_lines, ln_val),
                    message="`validate_wave_b_manifest` never checks `requires_e1_signoff == True` for post-Q5 stages (`Q6`, `Q7`).",
                    fix='Add `if sid in {"Q6", "Q7"} and st.get("requires_e1_signoff") is not True: errors.append(...)`.',
                )
            )
        ln_q6_flag = _find_line(wb_lines, '"compact_q_only": False,')
        if ln_q6_flag > 1:
            findings.append(
                Finding(
                    rule_id="RT09_H6_FLAG_CONTRADICTION",
                    category="semantic_cross_package",
                    severity="P2",
                    path=wb_rel,
                    line=ln_q6_flag,
                    snippet=_line_of(wb_lines, ln_q6_flag),
                    message="Stage `Q6` sets `(compact_q_only=False, isolate_q_gate=False)` while `Q0-Q5, Q7` set `(True, False)`; align with harmonized Ruling H6.",
                    fix="Document arm-specific H6 flags per Q6 sub-arm (`C-QGate-Bal` vs `M2-act`/`M6-act`).",
                )
            )

    # RT13 & RT14: eval_1bt_frozen_host_v2.py defects
    ev_rel = "research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py"
    ev_lines = _read_lines(repo_root, ev_rel)
    if ev_lines:
        ln_nyq = _find_line(ev_lines, "nyq_rej_ok = ")
        if ln_nyq > 0 and "d_host_false_adm" not in ev_lines[ln_nyq - 1]:
            findings.append(
                Finding(
                    rule_id="RT13_NYQUIST_HOST_UNCHECKED",
                    category="semantic_gate_bypass",
                    severity="P0",
                    path=ev_rel,
                    line=ln_nyq,
                    snippet=_line_of(ev_lines, ln_nyq),
                    message="`nyq_rej_ok` checks `d_glrt_rej_ok` and `d_rule_false_adm` but omits `d_host_false_adm`; frozen-host false admissions on `nyquist_1p15pi` do not fail `passed`.",
                    fix="Include `and all(v == 0 for v in d_host_false_adm)` in `nyq_rej_ok`.",
                )
            )
        ln_mc = _find_line(ev_lines, 'deg_res["panels"][p]["paired"]["EM2_vs_B0_PHYS"]["exact_mcnemar_1s_root_strict"]')
        if ln_mc > 1:
            findings.append(
                Finding(
                    rule_id="RT14_ZERO_DIFF_MCNEMAR_NONZERO_MARGIN",
                    category="semantic_stats",
                    severity="P1",
                    path=ev_rel,
                    line=ln_mc,
                    snippet=_line_of(ev_lines, ln_mc),
                    message="`holm_k2_summary` feeds conditional zero-diff McNemar p-values (`delta=0`) into Holm K=2 alongside non-zero margin `lb > +0.20` and percentile bootstrap NI `> -0.05/-0.08`.",
                    fix="Replace with `research.stage22_stats_v2.paired_nonzero_inference.evaluate_primary_k2_family` (exact unconditional / Tango score inversion).",
                )
            )
        ln_cap = _find_line(ev_lines, "max_roots_per_subpanel: int | None = None")
        if ln_cap > 1:
            findings.append(
                Finding(
                    rule_id="RT15_PARTIAL_SUBPANEL_PASS",
                    category="semantic_fail_open",
                    severity="P1",
                    path=ev_rel,
                    line=ln_cap,
                    snippet=_line_of(ev_lines, ln_cap),
                    message="`evaluate_1bt_hol_on_frozen_host_v2` permits `max_roots_per_subpanel` truncation (`na_eval < na_total`) while still returning `passed=True`.",
                    fix="Set `status='PASS_PARTIAL_DIAGNOSTIC'` (never `passed=True` for gating) whenever `max_roots_per_subpanel` caps any subpanel.",
                )
            )
        ln_b0_proxy = _find_line(ev_lines, '"proxy_note": "raw_unfaded_edge_coherence"')
        if ln_b0_proxy > 1:
            findings.append(
                Finding(
                    rule_id="RT15_B0_PROXY_ALIAS",
                    category="metric_aliasing",
                    severity="P1",
                    path=ev_rel,
                    line=ln_b0_proxy,
                    snippet=_line_of(ev_lines, ln_b0_proxy),
                    message="In `evaluate_1bt_hol_on_frozen_host_v2`, `T_B0_PHYS` passes `g_t` (identical to `T_EDGE`, labeled `raw_unfaded_edge_coherence`).",
                    fix="Run the true `T_B0_PHYS` frontend path (or rename key to `T_EDGE_PROXY`) so `T_B0_PHYS` is never silently proxied.",
                )
            )

    # RT15: GLRT CFO safe half-width vs frontend_1bt_v2.py admission bound
    fe_rel = "research/stage22_phys_1b_v2/frontend_1bt_v2.py"
    fe_lines = _read_lines(repo_root, fe_rel)
    if fe_lines:
        ln_cfo = _find_line(fe_lines, "if abs(nu_f) > float(cfo_max_rad):")
        if ln_cfo > 1:
            findings.append(
                Finding(
                    rule_id="RT15_CFO_HALFWIDTH_UNSAFE",
                    category="semantic_physics",
                    severity="P1",
                    path=fe_rel,
                    line=ln_cfo,
                    snippet=_line_of(fe_lines, ln_cfo),
                    message="`abs(nu_f) > 0.05` permits 4.0744x the alias-free safe half-width `pi/256 = 0.012272 rad/sample` (2.0372 alias periods); GLRT table marks operating points `UNCERTIFIED`.",
                    fix="Tighten admission to `|nu_f| < pi/256` or pair with full-burst matched-filter unwrapping and keep GLRT labeled `UNCERTIFIED`.",
                )
            )

    # RT15: Codec naming 3-way drift
    codec_hits: list[str] = []
    for rel, lines_list in (
        ("research/stage22_codecs_v2/__init__.py", _read_lines(repo_root, "research/stage22_codecs_v2/__init__.py")),
        ("research/stage22_phys_1b_v2/frontend_1bt_v2.py", fe_lines),
        (wb_rel, wb_lines),
    ):
        for tok in _CODEC_DRIFT_TOKENS:
            if any(f'"{tok}"' in ln for ln in lines_list):
                codec_hits.append(f"{rel}:{tok}")
    if len({h.split(":")[1] for h in codec_hits}) >= 3:
        findings.append(
            Finding(
                rule_id="RT15_CODEC_NAMING_DRIFT",
                category="silent_live_fallback",
                severity="P1",
                path=wb_rel,
                line=_find_line(wb_lines, '"base_352"'),
                snippet=_line_of(wb_lines, _find_line(wb_lines, '"base_352"')),
                message=f"3-way baseline codec naming drift detected across packages: {', '.join(codec_hits)}.",
                fix="Standardize on one canonical baseline codec ID (`base352`) with strict rejection of unknown aliases.",
            )
        )

    # RT15: paired_nonzero_inference.py certified_global_supremum unconditionally True
    st_rel = "research/stage22_stats_v2/paired_nonzero_inference.py"
    st_lines = _read_lines(repo_root, st_rel)
    ln_cert = _find_line(st_lines, '"certified_global_supremum": True,')
    if ln_cert > 1:
        findings.append(
            Finding(
                rule_id="RT15_DIAGNOSTIC_HYGIENE",
                category="semantic_stats",
                severity="P2",
                path=st_rel,
                line=ln_cert,
                snippet=_line_of(st_lines, ln_cert),
                message='`"certified_global_supremum": True` is set unconditionally even when `bnb_converged` is `False` (still an outward enclosure UB, but label misleads readers).',
                fix='Set `"certified_global_supremum": bool(converged)` (and expose `"valid_outer_upper_bound": True` separately).',
            )
        )

    # RT15: Formal sync & Paper A v2 internal status staleness after Run 50444329180
    fmap_rel = "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json"
    fmap_p = repo_root / fmap_rel
    if fmap_p.is_file():
        fmap_lines = _read_lines(repo_root, fmap_rel)
        fmap = json.loads("\n".join(fmap_lines))
        acc = fmap.get("accounting", {})
        ci_gate = fmap.get("ci_gate_status", "")
        if ci_gate == "UPGRADED_WITH_CLOUD_CI_RECEIPT" and int(acc.get("verified_public_declarations_count", 0)) == 193:
            note = str(acc.get("dot58_note", ""))
            if "stays strictly at 177" in note:
                ln_note = _find_line(fmap_lines, "stays strictly at 177")
                findings.append(
                    Finding(
                        rule_id="RT07_FORMAL_STATUS_STALE",
                        category="prose_overclaims",
                        severity="P1",
                        path=fmap_rel,
                        line=ln_note,
                        snippet=_line_of(fmap_lines, ln_note),
                        message="Internal contradiction in `FORMAL_THEOREM_MAP_V2.json`: `ci_gate_status` is `UPGRADED_WITH_CLOUD_CI_RECEIPT` (193), yet `dot58_note` says count stays strictly at 177.",
                        fix="Update `dot58_note` to record the completed Run 50444329180 upgrade (177 frozen + 16 additive = 193).",
                    )
                )
            for stale_rel, needle in (
                ("research/stage22_formal_sync/README.md", "All `16` remain `PENDING_CLOUD_CI`"),
                ("research/stage22_formal_sync/README.md", "`92` private helper lemmas"),
                ("publication/stage22_main_ml_v2/ARTIFACT_PROVENANCE.md", "Planned additive `Stage22_CFO_Unwrap.lean`"),
                ("publication/stage22_paper_a_v2/README.md", "PENDING_CLOUD_CI_RUN"),
                ("publication/stage22_paper_a_v2/main.tex", f"PENDING{_BS}_CLOUD{_BS}_CI{_BS}_RUN"),
            ):
                s_lines = _read_lines(repo_root, stale_rel)
                for i, sl in enumerate(s_lines, 1):
                    if needle in sl:
                        needle_clean = needle.replace(_BS, "")
                        findings.append(
                            Finding(
                                rule_id="RT07_FORMAL_STATUS_STALE",
                                category="prose_overclaims",
                                severity="P2",
                                path=stale_rel,
                                line=i,
                                snippet=_trim(sl),
                                message=f"Stale formal-status text `{needle_clean}` lags `FORMAL_THEOREM_MAP_V2.json` (`UPGRADED_WITH_CLOUD_CI_RECEIPT`, 193, 109 private helpers in Unwrap).",
                                fix="Synchronize doc/manuscript status to Dot #59 Clause #6 (Unwrap Run 50444329180; 177 frozen + 16 additive = 193; 109 private helpers).",
                            )
                        )
                        if stale_rel.endswith(".tex"):
                            break  # Report first occurrence + mention count cleanly via prose scan

    # RT08 (module-level runtime CRLF rejections)
    for mod_rel, needle in (
        ("research/stage22_ticket_v2/build_ticket_v2.py", 'if b"' + _LITERAL_CRLF + '" in raw:'),
        ("research/stage22_r2_audit/c63_negative_control_archive.py", 'if b"' + _LITERAL_CR + '" in b:'),
    ):
        mlines = _read_lines(repo_root, mod_rel)
        ln_m = _find_line(mlines, needle)
        if ln_m > 1:
            findings.append(
                Finding(
                    rule_id="RT08_RUNTIME_CRLF_REJECTION",
                    category="crlf_test_brittleness",
                    severity="P2",
                    path=mod_rel,
                    line=ln_m,
                    snippet=_line_of(mlines, ln_m),
                    message="Runtime loader rejects CRLF bytes on tracked `research/**` JSON files affected by `.gitattributes` `* text=auto eol=crlf`.",
                    fix="Verify pure LF in git index/CI or exempt signed JSON paths from `eol=crlf` in `.gitattributes`.",
                )
            )

    return findings


def _iter_package_files(repo_root: Path, pkg_rel: str) -> Iterable[Path]:
    pkg_dir = repo_root / pkg_rel
    if not pkg_dir.exists():
        return
    for p in sorted(pkg_dir.rglob("*")):
        if not p.is_file():
            continue
        if "__pycache__" in p.parts:
            continue
        yield p


def scan_repository(repo_root: Path) -> dict[str, Any]:
    """Scan all 15 Stage 22 v2 packages and all `stage22_*/tests/*.py` files."""
    all_findings: list[Finding] = []
    scanned_files = 0
    scanned_py = 0
    scanned_prose = 0
    scanned_tests = 0

    for pkg in TARGET_PACKAGES:
        for fp in _iter_package_files(repo_root, pkg):
            rel = fp.relative_to(repo_root).as_posix()
            suffix = fp.suffix.lower()
            if suffix not in {".py", ".md", ".tex", ".json", ".txt"}:
                continue
            scanned_files += 1
            text = fp.read_text(encoding="utf-8", errors="replace")
            is_test = "tests" in fp.parts
            if suffix == ".py":
                scanned_py += 1
                all_findings.extend(scan_python_source(text, rel, is_test=is_test))
                # Also scan Python source docstrings/comments for prohibited prose overclaims
                if not is_test:
                    all_findings.extend(scan_prose_text(text, rel))
            else:
                scanned_prose += 1
                # Avoid noisy matches inside large numeric JSON ledgers except targeted rules
                if suffix == ".json" and fp.stat().st_size > 150000:
                    continue
                all_findings.extend(scan_prose_text(text, rel))

    # Scan ALL research/stage22_*/tests/*.py (and publication/stage22_*/tests/*.py) for CRLF brittleness
    crlf_disk_stats = {"research_crlf_files": 0, "research_lf_files": 0, "publication_crlf_files": 0, "publication_lf_files": 0}
    for base in ("research", "publication"):
        base_dir = repo_root / base
        if not base_dir.exists():
            continue
        for pkg_dir in sorted(base_dir.iterdir()):
            if not pkg_dir.is_dir() or not pkg_dir.name.startswith("stage22"):
                continue
            if base == "research" and pkg_dir.name == "stage22_redteam_audit":
                continue
            tdir = pkg_dir / "tests"
            if not tdir.exists():
                continue
            for tf in sorted(tdir.rglob("*.py")):
                if "__pycache__" in tf.parts:
                    continue
                scanned_tests += 1
                raw = tf.read_bytes()
                has_crlf = (_CR + _LF).encode("ascii") in raw
                key = f"{base}_{'crlf' if has_crlf else 'lf'}_files"
                crlf_disk_stats[key] += 1
                rel = tf.relative_to(repo_root).as_posix()
                all_findings.extend(scan_crlf_test_source(raw.decode("utf-8", errors="replace"), rel))

    all_findings.extend(scan_cross_package_semantics(repo_root))

    # Deduplicate exact (rule_id, path, line) hits preserving richest record
    dedup: dict[tuple[str, str, int], Finding] = {}
    for f in all_findings:
        key = (f.rule_id, f.path, f.line)
        if key not in dedup:
            dedup[key] = f
    ordered = sorted(dedup.values(), key=lambda x: x.sort_key())

    by_sev = {"P0": 0, "P1": 0, "P2": 0}
    by_cat: dict[str, int] = {}
    by_rule: dict[str, int] = {}
    for f in ordered:
        by_sev[f.severity] = by_sev.get(f.severity, 0) + 1
        by_cat[f.category] = by_cat.get(f.category, 0) + 1
        by_rule[f.rule_id] = by_rule.get(f.rule_id, 0) + 1

    gitattributes_path = repo_root / ".gitattributes"
    ga_text = gitattributes_path.read_text(encoding="utf-8", errors="replace") if gitattributes_path.is_file() else ""
    return {
        "schema_id": AUDIT_SCHEMA_ID,
        "audit_scope": {
            "target_packages": list(TARGET_PACKAGES),
            "crlf_test_scan_glob": [
                "research/stage22_*/tests/*.py",
                "publication/stage22_*/tests/*.py",
            ],
            "read_only_repo_audit": True,
            "local_lean_executed": False,
            "blind64_accessed": False,
            "blind128_v2_created": False,
            "waveb_glue_edited": False,
        },
        "gitattributes_summary": {
            "exists": gitattributes_path.is_file(),
            "has_global_eol_crlf": "eol=crlf" in ga_text,
            "publication_excluded": "/publication/** -text !eol" in ga_text,
            "research_excluded": "/research/" in ga_text and "-text !eol" in ga_text,
            "disk_line_ending_counts": crlf_disk_stats,
        },
        "summary": {
            "scanned_package_files": scanned_files,
            "scanned_python_files": scanned_py,
            "scanned_prose_json_files": scanned_prose,
            "scanned_stage22_test_files": scanned_tests,
            "total_findings": len(ordered),
            "by_severity": by_sev,
            "by_category": dict(sorted(by_cat.items())),
            "by_rule": dict(sorted(by_rule.items())),
        },
        "findings": [f.to_dict() for f in ordered],
    }


def write_findings_json(report: dict[str, Any], out_path: Path) -> None:
    """Write strictly finite, pure-LF, UTF-8 (no BOM) sorted JSON findings report."""
    raw_text = json.dumps(report, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=False) + _LF
    raw_bytes = raw_text.encode("utf-8")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(raw_bytes)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage 22 v2 deterministic red-team scanner.")
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[2],
        help="Repository root directory (read-only).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "redteam_findings.json",
        help="Output JSON path (pure LF, finite JSON).",
    )
    args = parser.parse_args(argv)
    report = scan_repository(args.repo_root.resolve())
    write_findings_json(report, args.out.resolve())
    s = report["summary"]
    print(
        f"Scanned {s['scanned_package_files']} package files + {s['scanned_stage22_test_files']} test files -> "
        f"{s['total_findings']} findings (P0={s['by_severity']['P0']}, P1={s['by_severity']['P1']}, P2={s['by_severity']['P2']})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
