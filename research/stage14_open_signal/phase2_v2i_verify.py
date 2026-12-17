"""V2-I static checks and scalar receipt replay. No tensor runtime or data generation."""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import importlib.util
import math
import os
from pathlib import Path
import re
import sys

from research.stage10.common.contracts import HYGIENE_PATTERNS, check_hygiene
from . import phase2_v2i_runtime as rt
from . import phase2_v2i_screen_cpu_audit as sc
from . import phase2_v2i_5seed_confirm_cpu_audit as confirm
from .phase2_v2e_verify import check_output, A, T, F, P, TRAIN, PROMO, ID, HELD
from .phase2_v2f_verify import orient, rf_bits, verify_factorial
from .phase2_v2i_screen_cpu_audit import ARMS, C25, S1, S2, SEEDS, PREC, ROLE, SPLITS, frw, name

CFG = dict(absorb=True, zero_bias=False, no_decay_1d=False, pool_factor=1.0, warmup=0)
HEX = re.compile(r"[a-f0-9]{64}")
SECRET = re.compile(r"(?i)\b(?:api[_-]?key|access[_-]?token|password|secret)\s*[:=]\s*['\"][^'\"\s]{8,}")


def _cpu_build():
    # Inspect only literal build metadata; never execute the package initializer.
    spec = importlib.util.find_spec("torch")
    version = Path(spec.origin).with_name("version.py")
    fields = {}
    for node in ast.parse(version.read_text("utf8")).body:
        if isinstance(node, (ast.Assign, ast.AnnAssign)) and isinstance(node.value, ast.Constant):
            key = node.targets[0] if isinstance(node, ast.Assign) else node.target
            if isinstance(key, ast.Name):
                fields[key.id] = node.value.value
    assert fields["cuda"] is None and fields.get("hip") is None and "+cpu" in fields["__version__"]
    return fields["__version__"]


def scan(files):
    checks = check_hygiene(files, max_file_bytes=128 * 1024**2)
    hits = 0
    for f in files:
        text = f.read_text("utf8")
        hits += sum(bool(rule.search(text)) for rule in
                    (HYGIENE_PATTERNS["credential"], HYGIENE_PATTERNS["private_key"], SECRET))
    assert checks["files_scanned"] == len(files) and checks["hygiene_hits"] == hits == 0, checks
    return checks["hygiene_hits"], hits


def source_checks():
    found = {*rt.ROOT.glob("phase2_v2i_*.py"), *(rt.ROOT / "tests").glob("test_phase2_v2i_*.py")}
    assert found == set(rt.FILES) and all(p.is_file() and not p.is_symlink() for p in found)
    for path in rt.FILES:
        tree = ast.parse(path.read_text("utf8"), path.name)
        compile(tree, path.name, "exec")
        for n in ast.walk(tree):
            if isinstance(n, ast.Constant) and isinstance(n.value, str):
                assert not n.value.startswith(tuple(k + ":" for k in ("cuda", "mps", "xpu")))
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute):
                assert n.func.attr not in {"cuda", "xpu"}
            if isinstance(n, (ast.Import, ast.ImportFrom)):
                modules = [n.module] if isinstance(n, ast.ImportFrom) else [a.name for a in n.names]
                for mod in filter(None, modules):
                    assert not mod.startswith(("modal", "google.colab"))
                    if path.name == "phase2_v2i_verify.py":
                        assert mod.split(".")[0] != "torch"
    assert rt.ENV == dict(OMP_NUM_THREADS="4", MKL_NUM_THREADS="4", OPENBLAS_NUM_THREADS="1",
                          PYTHONDONTWRITEBYTECODE="1", PYTEST_DISABLE_PLUGIN_AUTOLOAD="1")
    assert rt.POLICY == dict(classification="DIAGNOSTIC_HISTORY_ONLY", selected_arm=None,
                             phase3a_admitted=False, gpu_spend_usd=0.0)
    assert rt.LIMIT == 2_999_984_128 and rt.V2I_JOB == "V2I_JOB"
    assert rt.HEAD == "752cc0fb4d07cda18037d384f1cf9a86aa44be0e"
    assert all((rt.RESULTS / n).is_file() for n, _ in rt.ARCHIVES.values())
    assert SEEDS == (2241900, 2242900, 2243900, 2244900, 2245900)
    assert ARMS == ("v2i_s3", "v2i_s4")


def static_checks():
    assert "torch" not in sys.modules
    assert os.name == "nt" and __debug__ and sys.dont_write_bytecode
    rt.git_guard()
    source_checks()
    for folder in (rt.ROOT, rt.RESULTS):
        assert not list(folder.glob("*.partial.json")) and not list(folder.glob("*v2i*.partial.tmp"))
    hygiene, secrets = scan(rt.FILES)
    print(f"STATIC files={len(rt.FILES)} HYGIENE_HITS={hygiene} SECRET_HITS={secrets} "
          f"git_diff=empty partial=0 CPU_ONLY={_cpu_build()} threads=4 limit={rt.LIMIT}")
    assert "torch" not in sys.modules


def _receipt(mode, data, prior, hashes):
    rt.validate_receipt(mode, data)
    assert data["reference_sha256"] == hashes
    h = prior["H"]
    assert all(data[k] == h[k] for k in ("checkpoint_sha256", "U_sha256", "beta_r", "torch_version"))
    assert data["torch_version"] == _cpu_build()
    assert data["orthogonality"] and all(v["passed"] and max(v["max_isometry_error"], v["max_cross_u_error"]) < 1e-4
                                         for v in data["orthogonality"].values())
    r = data["factored_parity"]
    assert r["passed"] is True and r["materialized_shape"] == [128, 116, 2560] and r["batch_size"] == 128
    assert (r["endpoint"], r["split"], r["variant"], r["seed"]) == (A, TRAIN, C25, 2242900)
    assert r["sha256_x"] == h["endpoints"][A]["slices"][TRAIN]["sha256_x"] and HEX.fullmatch(r["H128_sha256"])
    for k in ("S_t_rel_diff", "alpha_rel_diff", "forward_max_abs", "grad_rel_l2", "tok_grad_rel_l2"):
        assert 0 <= r[k] < (1e-4 if "grad" in k else 1e-5)
    assert 0 <= r["absorb_coord_max_abs"] < 1e-5 and 0 <= r["absorb_logits_max_abs"] < 1e-5
    proto = data["protocol"]
    assert proto["seeds"] == sc.DATA_SEEDS == h["protocol"]["seeds"]
    assert proto["fit_plan"] == {ep: {k: list(v) for k, v in arms.items()}
                                 for ep, arms in sc.plan(mode, data.get("W_ARM")).items()}
    assert proto["fit_seed"] == proto["role_seed"] == 2241900
    assert (proto["train_pairs"], proto["eval_pairs"], proto["batch_size"], proto["epochs"],
            proto["steps_per_fit"]) == (2048, 512, 128, 40, 1280)
    assert proto["optimizer"] == "FP32 AdamW" and proto["schedule"] == "cosine to 0.00005"
    assert (proto["lr"], proto["weight_decay"], proto["clip_grad_norm"]) == (0.001, 0.01, 1.0)
    assert proto["full116_config"] == CFG and proto["compact_bytes_per_arm"] == 508166144
    assert proto["task_heads"] == proto["encoder_updates"] == proto["independent_seeds"] == 0
    assert proto["max_ambient_mapping_bytes"] == 1024 * 116 * 2560 * 4
    assert (proto["direct_fits"], proto["full116_fits"], proto["total_updates"]) == (
        (2, 12, 17920) if mode == "screen" else (0, 16, 20480))


def _physical(data, prior, counts):
    assert len(data["mixed_rf"]) == 11
    for j, (row, old) in enumerate(zip(data["mixed_rf"], prior["H"]["mixed_rf"], strict=True)):
        assert (row["N"], row["L"], row["seed"]) == (128, 8192, 28010 + j)
        assert all(row[k] == old[k] for k in ("kind", "db", "targets", "sha256_x"))
        assert row["arms"][C25] == prior["RF"]["mixed_rf"][j]["arms"][C25]
        assert all(row["arms"][k] == old["arms"][k] for k in (C25, S1, S2))
        assert tuple(row["arms"]) == sc.RF_ARMS and row["max_b"] > 0
        assert set(row["fp32_inverse"]) == {S1, S2, *ARMS}
        for k, r in row["arms"].items():
            assert tuple(r) == ("Q", "U", "R")
            for v in r.values():
                counts["mixed_metrics"] += rf_bits(row["kind"], True, v, row["targets"])
                counts["mixed_cells"] += 1
            if k != C25:
                e = row["fp32_inverse"][k]
                assert len(e["per_page"]) == 128 and min(e["per_page"]) >= 0
                assert max(e["per_page"]) == e["max_abs"] < 1e-4
                if k in (S1, S2):
                    assert e == old["fp32_inverse"][k]
    assert counts["mixed_cells"] == 165 and counts["mixed_metrics"] == 510
    swap = data["swap"]
    assert max(swap["envelope_delta"], swap["page_delta"]) < 1e-12 and set(swap["arms"]) == set(ARMS)
    for key in ("core_checks", "invariants", "cuts", "bypass", "p0_stress"):
        assert set(data[key]) == set(ARMS)
    for k in ARMS:
        r = data["core_checks"][k]
        assert r["seed"] == 651008 and 0 <= r["fp64_max_abs"] < 5e-12 and 0 <= r["fp32_max_abs"] < 1e-4
        assert all(r[v] is True for v in ("dark_zero", "conjugate", "invalid_rejected", "qur_nonnegative"))
        r = data["invariants"][k]
        assert r["seed"] == 8421 and [v["length"] for v in r["extremes"]] == [128, 4096, 8192]
        assert all(r[v] is True for v in ("dark_bytes_equal", "isolated_pages_equal", "rejected_visible_nan"))
        assert 0 <= r["rotation"] < 2e-6 and 0 <= r["conjugation"] < 2e-6
        for q in "QUR":
            r = swap["arms"][k][q]
            assert [[v.index(max(v)) for v in side] for side in r["sums"]] == r["peaks"] == [[19, 7], [7, 19]]
        b = data["bypass"][k]
        assert b["clean_text_bypass"] == b["all_masked_bypass"] == 0.0 and b["cache_equal"] is True
        assert b["encoder_calls"] == b["export_calls"] == 0 and b["host"] == "CausalToyHost"
        assert set(data["cuts"][k]) == {"power_only", "metadata_only"}
        for mode, ep in (("power_only", P), ("metadata_only", T)):
            r = data["cuts"][k][mode]
            assert r["endpoint"] == ep and r["pairs"] == 16 and r["member_shape"] == [116, 2560]
            assert all(r[v] is True for v in ("torch_equal", "integer_bits_equal", "legacy_prefix_equal",
                                               "both_members_distinct_iq"))
            a, b = r["bf16_bits_sha256"]
            assert a == b and HEX.fullmatch(a) and r["encoder_calls"] == r["export_calls"] == 0
        p = data["p0_stress"][k]
        err, silent = dict(p["eligible_page_nrmse"]), dict(p["silent_page_max"])
        assert p["pages"] == 1000 and p["seed"] == 14001 and set(err) | set(silent) == set(range(1000))
        assert p["fp32_prefix_bitwise_equal"] is True and p["bf16_inverse_equal"] is True
        assert len(err) == len(p["eligible_page_nrmse"]) == p["eligible"] == p["strict_nrmse_lt_002"] == 875
        assert min(err.values()) >= 0 and max(err.values()) == p["max_nrmse"] < 0.02
        assert len(silent) == len(p["silent_page_max"]) == p["silence_pages"] == 125
        assert set(silent.values()) == {0.0} and p["max_candidate_vs_legacy_inverse_error"] == p["silence_max_abs"] == 0


def _slices(ep, row, ref, arms):
    assert list(row["slices"]) == [TRAIN, *SPLITS[ep]]
    for key, info in row["slices"].items():
        n = 2048 if key == TRAIN else 512
        assert info["seed"] == sc.DATA_SEEDS[key] and info["pairs"] == n and info["signature_disjoint"]
        assert info["split"] == (TRAIN if key == ID else key)
        assert all(HEX.fullmatch(info[k]) for k in ("sha256_x", "coord_sha256"))
        digests = info["H_sha256"]
        assert set(digests) == {C25, *arms} and len(set(digests.values())) == len(digests)
        assert all(HEX.fullmatch(v) for v in digests.values())
        if (ep, key) != (F, ID):
            pin = ref["slices"][key]
            assert all(info[k] == v for k, v in pin.items() if k not in ("H_sha256", "bf16_Ut_inverse"))
            assert digests[C25] == pin["H_sha256"][C25]
        if ep in (T, F):
            assert info["interval_columns_10_14_exact_zero"] is True
        if key == TRAIN:
            assert "bf16_Ut_inverse" not in info
        else:
            assert len(info["targets"]) == 1024 and sorted(Counter(info["strata"]).values()) == [64]*8
            inv = info["bf16_Ut_inverse"]
            assert set(inv) == set(arms) and all(0 < v["relative_frobenius"] < 0.01 for v in inv.values())


def _factorial(fact, prior):
    verify_factorial(fact)
    assert fact["seed"] == 6100026 and fact["pairs_per_cell"] == 64
    for key, r in fact["cells"].items():
        pin = prior["cells"][key]
        assert r["x_sha256"] == pin["x_sha256"] and r["targets"] == pin["targets"]
        check_output(T, r, r["targets"])
    for r in fact["attribution"].values():
        assert r["midpoints"] == 48 and r["observations"] == 128
        assert abs(sum(r["shares"].values()) - 1 - r["signed_closure_error"]) < 1e-9


def _scores(ep, row, run, counts):
    assert tuple(run["scores"]) == SPLITS[ep]
    for split, scores in run["scores"].items():
        assert tuple(scores) == PREC
        info = row["slices"][split]
        targets = info["targets"]
        for rec in scores.values():
            if ep not in ROLE:
                assert all(len(y) == (1 if ep == F else 2) and all(map(math.isfinite, y)) for y in rec["outputs"])
                check_output(ep, rec, targets)
                counts["paired_vectors"] += 1
                continue
            query, chrono = rec["query_only_baseline"], rec["chronological_baseline"]
            for r in (rec, query, chrono):
                orient(ep, r, targets, counts)
            assert frw(query) == [0, 0, 0] and (ep != A or frw(chrono)[2] == 0)
            for d in ("fwd", "rev"):
                assert query[d]["outputs"][:512] == query[d]["outputs"][512:]
            expected = [f if early else r for f, r, early in zip(
                rec["fwd"]["outputs"], rec["rev"]["outputs"], info["earlier_first"], strict=True)]
            assert expected == chrono["fwd"]["outputs"] == chrono["rev"]["outputs"]
            assert rec["odd_bias"] == sc.odd_bias(ep, rec, targets, run["fit"]["train_final_loss"])
            counts["odd_records"] += 1


def _fit(ep, run, row):
    fit = run["fit"]
    assert fit["endpoint"] == ep and fit["seed"] == run["seed"]
    assert run["design"] == ("A" if ep in ROLE else "B")
    assert fit["n_params"] == (232193 if ep in (A, F) else 232322) and fit["out_dim"] == (1 if ep in (A, F) else 2)
    assert fit["compact_bytes"] == 508166144 and fit["train_projection"] == "associative_fp32"
    assert fit["total_steps"] == 1280 and fit["config"] == "S_absorb" and fit["cfg_flags"] == CFG
    assert fit["coord_scale"] == fit["effective_coord_scale"] == 1.0
    assert fit["probe_kind"] == "shallow_with_coords" and fit["use_coords"] is True
    assert [(p["epoch"], p["step"]) for p in fit["trajectory"]] == [(i, 32*i) for i in (4, 12, 20, 28, 40)]
    assert fit["trajectory"][-1]["last_batch_loss"] == fit["train_final_loss"]
    cal = fit["calib"]
    assert cal["calib_split_id"] == TRAIN and 0 < cal["valid_token_count"] <= 4096 * 116
    assert cal["S_t"] > 0 and cal["S_c"] > 0 and cal["eps"] == 1e-8
    assert cal["raw_alpha"] == cal["S_t"] / max(cal["S_c"], cal["eps"])
    assert cal["alpha"] == min(10.0, max(1e-3, cal["raw_alpha"]))
    assert math.isclose(fit["absorbed_alpha"], cal["alpha"], rel_tol=1e-7)
    if ep in ROLE:
        assert fit["role_sha256"] == row["slices"][TRAIN]["roles"]["digest"]
    else:
        assert "role_sha256" not in fit


def _paired(rows, summary):
    """Independent column replay: never confuse min(counts) and intersection."""
    for axis, r in summary["paired"].items():
        def bit(row, q, i):
            v = row[q]
            return v["worst_orientation_bits"][i] if axis == "worst" else v[axis]["pair_pass"][i]
        both, lost = [], []
        for i in range(512):
            both.append(int(all(bit(v, "bf16", i) for v in rows)))
            lost.append(int(any(bit(v, "fp32", i) > bit(v, "bf16", i) for v in rows)))
        assert both == r["intersection_bits"] and sum(both) == r["B"]
        assert lost == r["one_way_loss_bits"] and sum(lost) == r["L"]
        if axis == "worst":
            assert summary[f"B_{len(rows)}seed"] == sum(both) and summary[f"L_{len(rows)}seed"] == sum(lost)


def _endpoints(data, prior, counts, screen=None):
    confirm5 = screen is not None
    plan = data["protocol"]["fit_plan"]
    assert set(data["endpoints"]) == set(plan)
    for ep, row in data["endpoints"].items():
        arms = plan[ep]
        _slices(ep, row, prior["H"]["endpoints"][ep], arms)
        assert set(row["direct"]) == (set(ARMS) if ep == T else set())
        for k, run in row["direct"].items():
            assert run["seed"] == SEEDS[0] and run["train_tokens_sha256"] == row["slices"][TRAIN]["H_sha256"][k]
            assert run["fit"]["n_params"] == 80706 and run["fit"]["total_steps"] == 1280
            assert run["fit"]["calib"]["calib_split_id"] == TRAIN
            _scores(ep, row, run, counts)
            _factorial(run["factorial"], prior["H"]["endpoints"][T]["direct"][S1]["factorial"])
            counts["factorials"] += 1
            counts["paired_vectors"] += 4
        full = row["full116"]
        matrix = {name(k, seed): (k, seed) for k in arms for seed in (SEEDS if confirm5 else arms[k])}
        assert set(full) == set(matrix)
        if confirm5:
            winner = screen["screen_winner"]
            ref = screen["endpoints"][ep]
            assert row["reused_screen"] == [name(winner, seed) for seed in SEEDS[:2]]
            assert all(full[tag] == ref["full116"][tag] for tag in row["reused_screen"])
            for key, sl in row["slices"].items():
                for field, value in sl.items():
                    old = ref["slices"][key][field]
                    if field in ("H_sha256", "bf16_Ut_inverse"):
                        assert value[winner] == old[winner]
                    else:
                        assert value == old
        for tag, (k, seed) in matrix.items():
            run = full[tag]
            assert (run["variant"], run["seed"]) == (k, seed)
            _fit(ep, run, row)
            _scores(ep, row, run, counts)
            counts["reused" if tag in row.get("reused_screen", []) else "new_full116"] += 1
        if ep in ROLE:
            summary = row["five_seed" if confirm5 else "two_seed"]
            seeds = SEEDS if confirm5 else SEEDS[:2]
            assert set(summary) == set(arms)
            for k in arms:
                assert summary[k] == sc.summarize_seeds(full, k, seeds)
                for key in (PROMO, HELD):
                    _paired([full[name(k, s)]["scores"][key] for s in seeds], summary[k][key])
    assert (counts["factorials"], counts["new_full116"], counts["reused"], counts["odd_records"],
            counts["orientation_records"], counts["paired_vectors"]) == (
        (0, 16, 4, 80, 240, 480) if confirm5 else (2, 12, 0, 32, 96, 232))


def full_checks():
    assert "torch" not in sys.modules
    files = list(rt.OUTPUTS.values())
    assert all(f.is_file() for f in files)
    hygiene, secrets = scan(files)
    prior, hashes = rt.archives()
    screen, digest = confirm.read_screen()
    _receipt("screen", screen, prior, hashes)
    counts = Counter()
    _physical(screen, prior, counts)
    _endpoints(screen, prior, counts)
    print("screen", digest, dict(counts))
    data = rt.decode(rt.OUTPUTS["confirm5"].read_bytes())
    _receipt("confirm5", data, prior, hashes)
    assert data["W_ARM"] == screen["screen_winner"] and data["screen_sha256"] == digest
    assert data["factored_parity"] == screen["factored_parity"]
    counts = Counter()
    _endpoints(data, prior, counts, screen)
    assert data["v2i_go_nogo_summary"] == confirm.v2i_go_nogo_summary(screen, data, prior)
    assert data["v2i_go_nogo_summary"]["decision"] == "NO_GO"
    print("confirm5", rt.sha(files[1]), dict(counts), "HYGIENE_HITS", hygiene, "SECRET_HITS", secrets)
    assert "torch" not in sys.modules


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    assert "torch" not in sys.modules
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true")
    args = parser.parse_args()
    static_checks()
    if not args.static_only:
        full_checks()
    assert "torch" not in sys.modules
    print("verified torch_imported=False")


if __name__ == "__main__":
    main()
