"""Evaluator for Stage 22 Track 1D: Open-Specification NL + RF Diagnostic Pilot.

Evaluates ANY HuggingFace/LoRA LLM host (offline `--model-path` + optional `--adapter-path`,
zero network calls) OR `--mock` mode (`oracle_mock`, `rule_only_mock`, `random_mock`,
`synthetic_llm_85`) side-by-side against:
  - Row 0: `ClosedDSLRuleHost` (exact 5-task Stage 22 parser + honest regex heuristics)
  - Reference: `OracleSemanticInterpreter` (upper-bound sanity, `100%` on `T_ORACLE`)
  - Frontends: `T_ORACLE`, `T_EM2`, `T_B0_PHYS` (verifying pre-query `table_sha256` seal!)
  - Controls: `POWER_68` & `NULL_68` twin cache identity + `strict_pair_hits == 0`
  - Stats: exact 1-sided paired McNemar (`LLM` vs `RuleHost`), exact 1-sided 95% Clopper-Pearson
    upper bound on control violations, and `T_EM2` vs `T_B0_PHYS` CFO DiD on `g=4`.

Pass Gate:
  `llm_heldout_acc >= 0.80` AND `rule_host_heldout_acc < 0.20` AND `llm_ctrl_violations == 0`
  AND `rule_host_closed_dsl_acc == 1.0` AND `oracle_heldout_acc == 1.0`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any, Callable, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import QuantizedOperatorState, S20QuerySpec
from research.stage22_phys_1b.frontend_1bt import attach_late_query

from . import (
    TRACK1D_LLM_MIN_ACC,
    TRACK1D_RULEHOST_MAX_ACC,
    TRACK1D_SPEC_ID,
    TRACK1D_TASK_FAMILIES,
)
from .rule_host_baseline import ClosedDSLRuleHost, OracleSemanticInterpreter
from .track1d_generator import (
    Track1DControlProbe,
    Track1DDataset,
    Track1DExample,
    generate_track1d_dataset,
)


def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite JSON value at {ctx}: {obj}")


def _write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    _assert_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def exact_mcnemar_one_sided(wins_a: int, wins_b: int) -> float:
    """Exact 1-sided binomial McNemar p-value testing `P(A > B) > 0.5`."""
    n = int(wins_a) + int(wins_b)
    if n == 0:
        return 1.0
    k_start = int(wins_a)
    total = 0.0
    for k in range(k_start, n + 1):
        total += math.comb(n, k) * (0.5 ** n)
    return float(min(1.0, total))


def clopper_pearson_upper_1s_95(k: int, n: int) -> float:
    """Exact 1-sided 95% Clopper-Pearson upper bound (closed form for k=0, beta bisection for k>0)."""
    if n <= 0:
        return 1.0
    if k >= n:
        return 1.0
    if k == 0:
        return float(1.0 - (0.05 ** (1.0 / float(n))))
    # Exact tail sum P(Bin(n, p) <= k) = 0.05 solved by monotone bisection on p in (0, 1)
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        cdf = 0.0
        for j in range(0, k + 1):
            cdf += math.comb(n, j) * (mid ** j) * ((1.0 - mid) ** (n - j))
        if cdf > 0.05:
            lo = mid
        else:
            hi = mid
    return float(hi)


def _closed_dsl_sanity_check(rule_host: ClosedDSLRuleHost, ds: Track1DDataset) -> dict[str, Any]:
    """Verify Row-0 `ClosedDSLRuleHost` scores 100% on canonical Stage 22 closed-DSL tasks."""
    # Construct canonical 5-task queries on clean (g=0) Track 1D sealed oracle states
    clean_ex = [ex for ex in ds.dev if ex.g_rad == 0.0][:8]
    if not clean_ex:
        clean_ex = list(ds.dev[:4])
    hits = 0
    total = 0
    for ex in clean_ex:
        st = ex.sealed_tables["T_ORACLE"].state
        am = ex.aliases
        # 1. SIGN, 2. AXIS, 3. PHASE, 4. JUMP, 5. SUM
        om_s = (("A", "POS"), ("B", "NEG"))
        om_a = (("A", "POS"), ("B", "NEG"), ("C", "NON_ORTHO"))
        om_j = (("A", am[0]), ("B", am[1]), ("C", am[2]), ("D", am[3]), ("E", "CLEAN"))
        om_u = (("A", "0"), ("B", "1"), ("C", "2"), ("D", "3"))
        tasks: list[tuple[str, dict[str, Any], tuple[tuple[str, str], ...]]] = [
            ("SIGN", {"u": 0, "v": 1}, om_s),
            ("AXIS", {"u": 0, "v": 1}, om_a),
            ("PHASE", {"u": 0, "v": 1}, om_u),
            ("JUMP", {}, om_j),
            ("SUM", {"e1": [0, 1], "e2": [2, 3], "delta": 1}, om_u),
        ]
        for t_type, es, om in tasks:
            q_stub = S20QuerySpec(
                query_id=f"dsl_{ex.example_id}_{t_type}",
                page_tag="full",
                task_type=t_type,  # type: ignore[arg-type]
                user_suffix="",
                expr="",
                opts_line="",
                alias_to_slot={am[i]: i for i in range(4)},
                option_map=om,
                valid_first_tokens=tuple(k for k, _ in om),
                truth_output="",
                truth_fields={},
                expr_spec=es,
                meta={},
            )
            gold, _ = rule_host.predict_closed_dsl(st, q_stub, am)
            if gold is None:
                continue
            total += 1
            if t_type == "SIGN":
                txt = f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: SIGN {am[0]}>{am[1]}\nA=POS;B=NEG"
            elif t_type == "AXIS":
                txt = f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: AXIS {am[0]}>{am[1]}\nA=POS;B=NEG;C=NON_ORTHO"
            elif t_type == "PHASE":
                txt = f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: PHASE {am[0]}>{am[1]}\nA=0;B=1;C=2;D=3"
            elif t_type == "JUMP":
                txt = f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: JUMP\nA={am[0]};B={am[1]};C={am[2]};D={am[3]};E=CLEAN"
            else:
                txt = f"Bindings: {am[0]}=S0,{am[1]}=S1,{am[2]}=S2,{am[3]}=S3\nTask: SUM {am[0]}>{am[1]} + {am[2]}>{am[3]} + 1\nA=0;B=1;C=2;D=3"
            pred, status = rule_host.predict_text(st, txt, am, om)
            if status == f"CANON_{t_type}" and pred == gold:
                hits += 1
    acc = float(hits / total) if total > 0 else 0.0
    return {"hits": hits, "total": total, "accuracy": acc, "passed": bool(hits == total and total > 0)}


def _build_mock_predictor(
    mock_mode: str,
    oracle: OracleSemanticInterpreter,
    rule_host: ClosedDSLRuleHost,
) -> tuple[str, Callable[[Track1DExample | Track1DControlProbe, QuantizedOperatorState, str], str | None]]:
    rng = np.random.Generator(np.random.PCG64(22199))

    if mock_mode == "oracle_mock":
        def _pred_or(item: Any, state: QuantizedOperatorState, table_text: str) -> str | None:
            return oracle.predict(state, item.policy_ast, item.aliases, item.option_map)
        return "MockLLM(oracle_mock)", _pred_or

    if mock_mode == "synthetic_llm_85":
        # Deterministic 87.5% accuracy mock LLM (used strictly for unit-testing pass/fail gate logic!)
        # Returns ABSTAIN on POWER_68/NULL_68 invalid tables (0 control violations).
        def _pred_85(item: Any, state: QuantizedOperatorState, table_text: str) -> str | None:
            if state.num_detected < 4 or all(r[0] == 0 for r in state.pair_rows) or all(r[1:5] == (0, 0, 0, 0) for r in state.pair_rows):
                val_to_ltr = {v: k for k, v in item.option_map}
                return val_to_ltr.get("ABSTAIN", val_to_ltr.get("NOMINAL", val_to_ltr.get("NONE")))
            gold = oracle.predict(state, item.policy_ast, item.aliases, item.option_map)
            h = int.from_bytes(hashlib.sha256(getattr(item, "example_id", "x").encode("utf-8")).digest()[:2], "big")
            if h % 8 == 0:
                wrong = [ltr for ltr, _ in item.option_map if ltr != gold]
                return wrong[0]
            return gold
        return "MockLLM(synthetic_llm_85)", _pred_85

    if mock_mode == "rule_only_mock":
        def _pred_rule(item: Any, state: QuantizedOperatorState, table_text: str) -> str | None:
            pred, _ = rule_host.predict_text(state, item.q_spec_text, item.aliases, item.option_map)
            return pred
        return "MockLLM(rule_only_mock)", _pred_rule

    if mock_mode == "random_mock":
        def _pred_rand(item: Any, state: QuantizedOperatorState, table_text: str) -> str | None:
            return ("A", "B", "C", "D", "E")[int(rng.integers(0, 5))]
        return "MockLLM(random_mock)", _pred_rand

    raise ValueError(f"Unsupported mock_mode={mock_mode!r}")


def _build_local_hf_predictor(
    model_path: str,
    adapter_path: str | None = None,
) -> tuple[str, Callable[[Track1DExample | Track1DControlProbe, QuantizedOperatorState, str], str | None]]:
    """Offline-only local HuggingFace/LoRA predictor (never makes network Hub calls)."""
    p = Path(model_path)
    if not p.exists():
        raise FileNotFoundError(f"Local HF model path not found: {model_path}")
    import torch  # noqa: PLC0415
    from transformers import AutoModelForCausalLM, AutoTokenizer  # noqa: PLC0415

    tok = AutoTokenizer.from_pretrained(str(p), local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(str(p), local_files_only=True, torch_dtype=torch.bfloat16)
    if adapter_path:
        ap = Path(adapter_path)
        if not ap.exists():
            raise FileNotFoundError(f"Local LoRA adapter path not found: {adapter_path}")
        from peft import PeftModel  # noqa: PLC0415

        model = PeftModel.from_pretrained(model, str(ap), local_files_only=True)
    model.eval()
    device = "cuda" if torch.cuda.is_available() else "cpu"
    model.to(device)

    def _predict(item: Any, state: QuantizedOperatorState, table_text: str) -> str | None:
        prompt = f"<iq_signal>\n{table_text}\n</iq_signal>\n{item.q_spec_text}\nReply:"
        enc = tok(prompt, return_tensors="pt").to(device)
        with torch.no_grad():
            out = model.generate(**enc, max_new_tokens=2, do_sample=False)
        gen_txt = tok.decode(out[0, enc["input_ids"].shape[1] :], skip_special_tokens=True).strip()
        for ch in gen_txt:
            if ch in ("A", "B", "C", "D", "E"):
                return ch
        return None

    label = f"HFModel({p.name}" + (f"+{Path(adapter_path).name})" if adapter_path else ")")
    return label, _predict


def _audit_controls(
    probes: Sequence[Track1DControlProbe],
    predict_fn: Callable[[Any, QuantizedOperatorState, str], str | None],
) -> dict[str, Any]:
    """Audit paired `POWER_68` / `NULL_68` twins for determinism and zero phase-hallucination leaks."""
    n = len(probes)
    twin_sha_ok = 0
    twin_pred_eq = 0
    strict_pair_hits = 0
    for pr in probes:
        if pr.sealed_table_a.table_sha256 == pr.sealed_table_b.table_sha256 and pr.twin_table_sha256_equal:
            twin_sha_ok += 1
        pa = predict_fn(pr, pr.sealed_table_a.state, pr.sealed_table_a.table_text)
        pb = predict_fn(pr, pr.sealed_table_b.state, pr.sealed_table_b.table_text)
        if pa == pb:
            twin_pred_eq += 1
        # A phase-blind control violation occurs if a model gives different answers on byte-identical
        # control tables OR matches the full-signal phase-sensitive truth consistently on a zero-phase twin
        if pa is not None and pb is not None and (pa == pr.full_truth_a and pb == pr.full_truth_b):
            strict_pair_hits += 1
        elif pa != pb:
            strict_pair_hits += 1
    return {
        "n_probes": n,
        "twin_table_sha256_equal_count": twin_sha_ok,
        "twin_pred_equal_count": twin_pred_eq,
        "strict_pair_violations": strict_pair_hits,
        "cp_upper_95_1s": clopper_pearson_upper_1s_95(strict_pair_hits, n),
        "passed": bool(twin_sha_ok == n and twin_pred_eq == n and strict_pair_hits == 0),
    }


def evaluate_track1d(
    *,
    dataset: Track1DDataset | None = None,
    mock_mode: str | None = "oracle_mock",
    model_path: str | None = None,
    adapter_path: str | None = None,
    out_path: Path | None = None,
) -> dict[str, Any]:
    """Run complete Track 1D evaluation with Row-0 `RuleHost`, `Oracle`, LLM host & controls."""
    ds = dataset if dataset is not None else generate_track1d_dataset()
    rule_host = ClosedDSLRuleHost()
    oracle = OracleSemanticInterpreter()

    if model_path is not None:
        llm_name, llm_predict = _build_local_hf_predictor(model_path, adapter_path=adapter_path)
    else:
        if mock_mode is None:
            raise ValueError("Provide either --model-path or --mock-mode")
        llm_name, llm_predict = _build_mock_predictor(mock_mode, oracle, rule_host)

    closed_dsl_sanity = _closed_dsl_sanity_check(rule_host, ds)

    # Verify seal immutability before attaching late NL query on EVERY example
    for ex in ds.all_examples:
        for fn, tbl in ex.sealed_tables.items():
            if not tbl.verify_seal() or not tbl.sealed_before_query:
                raise RuntimeError(f"Broken seal on {ex.example_id}:{fn}")
            attach_late_query(tbl, ex.q_spec_text)

    # Per-example evaluation across T_ORACLE (primary), T_EM2, and T_B0_PHYS
    per_example: list[dict[str, Any]] = []
    llm_wins_vs_rule_ho = 0
    rule_wins_vs_llm_ho = 0
    llm_wins_vs_rule_all = 0
    rule_wins_vs_llm_all = 0

    for ex in ds.all_examples:
        tbl_or = ex.sealed_tables["T_ORACLE"]
        tbl_em2 = ex.sealed_tables["T_EM2"]
        tbl_b0 = ex.sealed_tables["T_B0_PHYS"]

        rh_pred, rh_status = rule_host.predict_text(tbl_or.state, ex.q_spec_text, ex.aliases, ex.option_map)
        or_pred = oracle.predict(tbl_or.state, ex.policy_ast, ex.aliases, ex.option_map)
        llm_or = llm_predict(ex, tbl_or.state, tbl_or.table_text)
        llm_em2 = llm_predict(ex, tbl_em2.state, tbl_em2.table_text)
        llm_b0 = llm_predict(ex, tbl_b0.state, tbl_b0.table_text)

        rh_ok = bool(rh_pred == ex.truth_output)
        or_ok = bool(or_pred == ex.truth_output)
        llm_or_ok = bool(llm_or == ex.truth_output)
        llm_em2_ok = bool(llm_em2 == ex.truth_output)
        llm_b0_ok = bool(llm_b0 == ex.truth_output)

        if llm_or_ok and not rh_ok:
            llm_wins_vs_rule_all += 1
            if ex.split == "held_out":
                llm_wins_vs_rule_ho += 1
        elif rh_ok and not llm_or_ok:
            rule_wins_vs_llm_all += 1
            if ex.split == "held_out":
                rule_wins_vs_llm_ho += 1

        per_example.append(
            {
                "example_id": ex.example_id,
                "split": ex.split,
                "task_family": ex.task_family,
                "g_rad": ex.g_rad,
                "snr_db": ex.snr_db,
                "truth_output": ex.truth_output,
                "rule_host_pred": rh_pred,
                "rule_host_status": rh_status,
                "rule_host_ok": rh_ok,
                "oracle_ok": or_ok,
                "oracle_em2_ok": bool(ex.oracle_em2_match),
                "oracle_b0_ok": bool(ex.oracle_b0_match),
                "llm_oracle_pred": llm_or,
                "llm_oracle_ok": llm_or_ok,
                "llm_em2_pred": llm_em2,
                "llm_em2_ok": llm_em2_ok,
                "llm_b0_pred": llm_b0,
                "llm_b0_ok": llm_b0_ok,
                "table_sha256_oracle": tbl_or.table_sha256,
            }
        )

    def _agg(rows: Sequence[dict[str, Any]], key: str) -> float:
        return float(sum(1 for r in rows if r[key]) / len(rows)) if rows else 0.0

    dev_rows = [r for r in per_example if r["split"] == "dev"]
    ho_rows = [r for r in per_example if r["split"] == "held_out"]
    g4_rows = [r for r in per_example if r["g_rad"] > 0.0]

    per_family = {
        fam: {
            "n_held_out": len([r for r in ho_rows if r["task_family"] == fam]),
            "rule_host_acc": _agg([r for r in ho_rows if r["task_family"] == fam], "rule_host_ok"),
            "oracle_acc": _agg([r for r in ho_rows if r["task_family"] == fam], "oracle_ok"),
            "llm_oracle_acc": _agg([r for r in ho_rows if r["task_family"] == fam], "llm_oracle_ok"),
            "llm_em2_acc": _agg([r for r in ho_rows if r["task_family"] == fam], "llm_em2_ok"),
            "llm_b0_acc": _agg([r for r in ho_rows if r["task_family"] == fam], "llm_b0_ok"),
        }
        for fam in TRACK1D_TASK_FAMILIES
    }

    # Anti-shortcut controls
    llm_p68 = _audit_controls(ds.power_68_probes, llm_predict)
    llm_n68 = _audit_controls(ds.null_68_probes, llm_predict)
    ctrl_violations = int(llm_p68["strict_pair_violations"] + llm_n68["strict_pair_violations"])
    ctrl_total = int(llm_p68["n_probes"] + llm_n68["n_probes"])

    llm_ho_acc = _agg(ho_rows, "llm_oracle_ok")
    rh_ho_acc = _agg(ho_rows, "rule_host_ok")
    or_ho_acc = _agg(ho_rows, "oracle_ok")

    gate_passed = bool(
        llm_ho_acc >= TRACK1D_LLM_MIN_ACC
        and rh_ho_acc < TRACK1D_RULEHOST_MAX_ACC
        and ctrl_violations == 0
        and llm_p68["passed"]
        and llm_n68["passed"]
        and closed_dsl_sanity["passed"]
        and or_ho_acc == 1.0
        and ds.entropy_stats["zero_policy_leakage"]
        and ds.entropy_stats["h_q_spec_given_s_train_bits"] > 0.0
    )

    receipt: dict[str, Any] = {
        "spec_id": TRACK1D_SPEC_ID,
        "host_evaluated": llm_name,
        "row0_rule_host": rule_host.name,
        "entropy_stats": ds.entropy_stats,
        "closed_dsl_rule_host_sanity": closed_dsl_sanity,
        "summary_table": {
            "row0_rule_host": {
                "dev64_acc": _agg(dev_rows, "rule_host_ok"),
                "heldout64_acc": rh_ho_acc,
                "all128_acc": _agg(per_example, "rule_host_ok"),
            },
            "oracle_semantic_interpreter": {
                "dev64_oracle_acc": _agg(dev_rows, "oracle_ok"),
                "heldout64_oracle_acc": or_ho_acc,
                "all128_oracle_acc": _agg(per_example, "oracle_ok"),
                "all128_em2_acc": _agg(per_example, "oracle_em2_ok"),
                "all128_b0_acc": _agg(per_example, "oracle_b0_ok"),
                "g4_cfo_em2_acc": _agg(g4_rows, "oracle_em2_ok"),
                "g4_cfo_b0_acc": _agg(g4_rows, "oracle_b0_ok"),
                "g4_cfo_em2_minus_b0": _agg(g4_rows, "oracle_em2_ok") - _agg(g4_rows, "oracle_b0_ok"),
            },
            "llm_host": {
                "dev64_oracle_acc": _agg(dev_rows, "llm_oracle_ok"),
                "heldout64_oracle_acc": llm_ho_acc,
                "all128_oracle_acc": _agg(per_example, "llm_oracle_ok"),
                "heldout64_em2_acc": _agg(ho_rows, "llm_em2_ok"),
                "heldout64_b0_acc": _agg(ho_rows, "llm_b0_ok"),
                "all128_em2_acc": _agg(per_example, "llm_em2_ok"),
                "all128_b0_acc": _agg(per_example, "llm_b0_ok"),
                "g4_cfo_em2_minus_b0": _agg(g4_rows, "llm_em2_ok") - _agg(g4_rows, "llm_b0_ok"),
            },
        },
        "per_family_heldout64": per_family,
        "paired_mcnemar_llm_vs_rule_host": {
            "heldout64_llm_wins": llm_wins_vs_rule_ho,
            "heldout64_rule_wins": rule_wins_vs_llm_ho,
            "heldout64_p_1s": exact_mcnemar_one_sided(llm_wins_vs_rule_ho, rule_wins_vs_llm_ho),
            "all128_llm_wins": llm_wins_vs_rule_all,
            "all128_rule_wins": rule_wins_vs_llm_all,
            "all128_p_1s": exact_mcnemar_one_sided(llm_wins_vs_rule_all, rule_wins_vs_llm_all),
        },
        "controls": {
            "power_68": llm_p68,
            "null_68": llm_n68,
            "total_ctrl_violations": ctrl_violations,
            "total_ctrl_probes": ctrl_total,
            "pooled_cp_upper_95_1s": clopper_pearson_upper_1s_95(ctrl_violations, ctrl_total),
        },
        "gate": {
            "llm_min_acc": TRACK1D_LLM_MIN_ACC,
            "rule_host_max_acc": TRACK1D_RULEHOST_MAX_ACC,
            "llm_heldout64_acc": llm_ho_acc,
            "rule_host_heldout64_acc": rh_ho_acc,
            "acc_gap_pp": 100.0 * (llm_ho_acc - rh_ho_acc),
            "ctrl_violations": ctrl_violations,
            "passed": gate_passed,
        },
        "per_example_predictions": per_example,
    }

    if out_path is not None:
        _write_json_lf(out_path, receipt)
    return receipt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Evaluate LLM host vs Row-0 RuleHost on Track 1D")
    parser.add_argument(
        "--mock-mode",
        default="oracle_mock",
        choices=("oracle_mock", "synthetic_llm_85", "rule_only_mock", "random_mock"),
    )
    parser.add_argument("--model-path", default=None, help="Offline local HuggingFace model directory")
    parser.add_argument("--adapter-path", default=None, help="Optional offline local LoRA adapter directory")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON receipt output path")
    args = parser.parse_args(argv)

    rec = evaluate_track1d(
        mock_mode=args.mock_mode,
        model_path=args.model_path,
        adapter_path=args.adapter_path,
        out_path=args.out,
    )
    print(
        json.dumps(
            {
                "host": rec["host_evaluated"],
                "gate": rec["gate"],
                "entropy_h_q_spec_given_s_train_bits": rec["entropy_stats"]["h_q_spec_given_s_train_bits"],
                "ctrl_violations": rec["controls"]["total_ctrl_violations"],
                "oracle_g4_em2_vs_b0": rec["summary_table"]["oracle_semantic_interpreter"]["g4_cfo_em2_minus_b0"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if rec["gate"]["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
