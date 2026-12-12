"""Read-only verifier: no torch, generation, fitting, or checkpoint deserialization."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
import math
import re
import subprocess

from research.stage10.common.contracts import check_hygiene
from .phase2_v2e_verify import check_output, EXPECTED, TRAIN, PROMO, HELD, A, P, F, T
from .phase2_v2f_runtime import HEAD, RESULTS, ROOT, LIMIT, ENV, OUTPUTS, POLICY, sources, sha

ARMS = ("v2e_unified", "v2f_ext_c_g025", "v2f_ext_c_g0125", "v2f_soft_bc")
PREC = ("fp32", "bf16")


def finite_float(token):
    v = float(token)
    if not math.isfinite(v):
        raise ValueError("nonfinite JSON number")
    return v


def load(mode):
    r = json.loads(OUTPUTS[mode].read_bytes(), parse_float=finite_float, parse_constant=finite_float)
    assert r["head"] == HEAD and r["status"] == "COMPLETE" and r["threads"] == 4 and r["device"] == "cpu"
    assert all(r[k] == v and type(r[k]) == type(v) for k, v in POLICY.items())
    e = r["execution_audit"]
    assert e["process_and_job_commit_limit_bytes"] == LIMIT and e["exit_code"] == 0
    assert e["attached_suspended"] and e["environment"] == ENV
    assert 0 < r["peak_private_memory_bytes"] <= e["PeakPagefileUsage"] <= LIMIT
    assert 0 < r["wall_time_s"] <= e["wall_time_s"]
    assert sources(mode) == r["source_sha256"]
    return r


def rf_bits(kind, extended, record, targets):
    """Scalar replay; no torch peak finder, encoder, or audit scorer."""
    y = record["outputs"]
    assert all(len(x if isinstance(x, list) else x["index"]) == 128 for x in y.values())
    bits = {}
    maxerr = 0.0

    def within(pred, truth, tol):
        return max(abs(i - j) for i, j in zip(pred, truth, strict=True)) <= tol

    for i, (f, t, ph) in enumerate(zip(targets["f"], targets["t"], targets["ph"], strict=True)):

        def add(k, v):
            bits.setdefault(k, []).append(int(v))

        if kind == "one":
            z = y["lag"][i]
            add("lag_AB", any(z) and abs(math.atan2(z[1], z[0]) / (2 * math.pi) - f[0]) <= 1 / 32)
            if extended:
                a, b = y["magnitude"][i]
                add("band", a > 0 and abs(y["peaks"][i][0] - f[0]) <= 1 / 32)
                add("false2_5pct", b > 0.05 * a)
        if kind == "dual" and extended:
            pred = y["peaks"][i]
            a, b = y["magnitude"][i]
            d = min(max(abs(q - r) for q, r in zip(h, f, strict=True)) for h in (pred, pred[::-1]))
            maxerr = max(maxerr, d)
            add("two", min(a, b) > 0 and d <= 1 / 32)
            add("swap", within(pred[::-1], f, 1 / 32))
            add("two_5pct", min(a, b) > 0 and d <= 1 / 32 and b > 0.05 * a)
        if kind == "edge":
            for name in ("raw", "cdf", "band", "smooth") if extended else ("raw", "cdf"):
                pos = y[name]["index"][i]
                magn = y[name]["magnitude"][i]
                hit = True
                for k, ref in enumerate((t[:2], t[2:])):
                    hit &= min(magn[k]) > 0 and any(within(z, ref, 1.1) for z in (pos[k], pos[k][::-1]))
                add(name, hit)
        if kind == "phase":
            z = y["phase"][i]
            add("phase", any(z) and math.cos(math.atan2(z[1], z[0]) - ph) >= math.sqrt(0.5))
            add("order", y["amp"][i][0] > y["amp"][i][1])
    assert all(len(z) == 128 for z in targets.values()) and bits == record["bits"]
    metrics = {k: sum(z) for k, z in bits.items()}
    if kind == "dual" and extended:
        metrics["maxerr"] = maxerr
    assert metrics == record["metrics"]
    return len(bits)


def contracts(data, counts):
    scenes = [
        ("one", "clean"),
        ("one", 10),
        ("edge", "clean"),
        ("edge", 20),
        ("edge", 10),
        ("dual", 10),
        ("dual", 15),
        ("dual", 20),
        ("dual", 25),
        ("phase", "clean"),
        ("phase", 20),
    ]
    for j, (scene, row) in enumerate(zip(scenes, data["mixed_rf"], strict=True)):
        assert (
            (row["kind"], row["db"]) == scene
            and row["seed"] == 28010 + j
            and (row["N"], row["L"]) == (128, 8192)
        )
        assert tuple(row["arms"]) == ARMS
        for k, v in row["arms"].items():
            assert tuple(v) == ("Q", "U", "R")
            for s in v.values():
                counts["mixed_cells"] += 1
                counts["mixed_metrics"] += rf_bits(row["kind"], k != ARMS[0], s, row["targets"])
    # No spectrum is defined in V2E: the dual cell is intentionally empty,
    # not a failed trial. Check expected metric sets via rf_bits, not JSON size.
    assert counts["mixed_cells"] == 132 and counts["mixed_metrics"] == 342
    assert tuple(data["invariants"]) == ARMS
    for row in data["invariants"].values():
        assert row["dark_bytes_equal"] and row["rejected_visible_nan"]
        assert max(row["rotation"], row["conjugation"]) < 2e-6 and len(row["extremes"]) == 3
    assert data["ssl"]["residual"]["negative_zero_preserved"] > 0
    for key in ("residual", "no_prior"):
        r = data["ssl"][key]
        assert r["encoder_params"] == 5816 and len(r["steps"]) == 3 and r["hidden_bytes_equal"]
        assert r["decreased"] == (r["steps"][0]["before"] > r["steps"][-1]["after"])
        assert r["parent_samples"] == 12288 and r["hop"] == 4096 and r["unique_targets"] > 0
        assert r["initial_matches_prior"] == (key == "residual") and r["hidden"] == "bfloat16"
        assert all(a["after"] == b["before"] for a, b in zip(r["steps"], r["steps"][1:]))
        assert all(x["grad"] > 0 for x in r["steps"])
        assert min(r["boundary"]["edge"] + r["boundary"]["lag"]) > 0
        assert all(r["rollback"][k]["unchanged"] for k in ("bad_loss", "bad_grad"))
    h = data["host"]
    assert h["params"] == 43520 and h["W_grad_norm"] > 0 and h["orth"] < 1e-4
    assert h["host_grads"] == h["bypass_calls"] == 0 and h["identity"] and h["zero116_differs"]
    assert h["plain"]["cursor"] == 4 and h["plain_next"]["cursor"] == 5
    assert h["active_incremental_matches_full"]["cursor"] == 121
    assert h["legacy92_equal"] and h["hidden_bytes_equal"]
    for mode in ("power_only", "metadata_only"):
        r = h["cuts"][mode]
        assert (
            r["encoder_calls"] == 0
            and r["pairs"] == len(r["per_pair"]) == 16
            and r["uint8_equal"]
            and r["torch_equal"]
        )
        assert r["shape"] == [116, 2560] and r["cache_and_logits_equal"]
        for pair in r["per_pair"]:
            assert pair["packet_sha256"][0] == pair["packet_sha256"][1]
            assert pair["pre"]["cursor"] == 120 and pair["nxt"]["cursor"] == 121
    grid = (33, 40, 48, 64, 80, 149, 244, 260, 336, 368, 608)
    rows = data["power"]["rows"]
    assert len(rows) == 44 and {(r["G"], r["M"], r["delta"]) for r in rows} == {
        (g, m, d) for g in grid for m in (1, 84) for d in (0.02, 0.03)
    }
    for row in rows:
        g, m = row["G"], row["M"]
        d = Fraction(str(row["delta"]))
        p = (1 - d) ** g
        assert p == Fraction(row["p_exact"]) and float(p) == row["p_zero"]
        assert row["universal_power_upper_mu0"] == float(min(1, 1 / (20 * m * p)))
        for name, u, v, t in [("loss", 100, 98, 100 * (1 - d)), ("abs", 95, 82, 75)]:
            k = row["kcut_" + name]
            assert -1 <= k <= g and (k == -1 or u ** (g - k) * v**k >= 20 * m * t**g)
            assert k == g or u ** (g - k - 1) * v ** (k + 1) < 20 * m * t**g
        k = min(row["kcut_loss"], row["kcut_abs"])
        assert k == row["kcut"]
        numerator = sum(math.comb(g, j) * 169**j * 343 ** (g - j) for j in range(k + 1))
        lower = max(0, 1 - 84 * (1 - Fraction(numerator, 512**g)))
        assert (lower > Fraction(4, 5)) == row["regular_lower_exact_gt80"] and float(lower) == row[
            "regular_lower"
        ]
        # One catastrophic group kills the product at lambda=1.
        pc = (1 - Fraction(169, 512 * 50)) ** g if p <= Fraction(1, 20 * m) else 0
        assert float(pc) == row["catastrophe_joint_power"]
    reg = data["readiness"]
    assert (
        reg["track2"]["status"] == "REAL_NOT_ADMITTED" and not reg["track1"]["fresh_generators_opened"]
    )
    for m, label in ((84, "bonferroni"), (1, "iut")):
        for i, d in enumerate((Fraction(2, 100), Fraction(3, 100))):
            n = reg["track1"][label + "_zero"][i]
            assert (1 - d) ** n <= Fraction(1, 20 * m) < (1 - d) ** (n - 1)
            n = reg["track1"]["regular_sufficient_not_minimal"][label][i]
            (point,) = [r for r in rows if (r["G"], r["M"], r["delta"]) == (n, m, float(d))]
            assert point["regular_lower_exact_gt80"] and point["cp_grid_lower"] > 0.8
    cam = reg["track2"]["camras"]
    assert (
        cam["confirmatory_test_utc_clusters_count"] == 29
        and cam["confirmatory_test_obs_ids_count"] == 30
    )
    ssl = reg["ssl"]
    assert (
        len(set(ssl["camras_train_assets"])) == ssl["camras_train_count"] == 133
        and not ssl["intersect_blocked_utc"]
    )
    assert sorted(ssl["cttc_train_assets"]) == sorted(
        k for k, v in reg["track2"]["cttc"]["splits"].items() if v == "train"
    )


def orient(ep, row, targets, counts):
    f, r = row["fwd"], row["rev"]
    assert check_output(ep, f, targets) == row["fwd_both_correct"]
    assert check_output(ep, r, targets, True) == row["rev_both_correct"]
    bits = [min(i, j) for i, j in zip(f["pair_pass"], r["pair_pass"], strict=True)]
    assert bits == row["worst_orientation_bits"] and sum(bits) == row["worst_orientation_both_correct"]
    errors = []
    for a, b in zip(f["outputs"], r["outputs"], strict=True):
        if ep == A:
            errors.append(abs(1 / (1 + math.exp(-a[0])) + 1 / (1 + math.exp(-b[0])) - 1))
        else:
            x = math.atan2(a[1], a[0]) + math.atan2(b[1], b[0])
            errors.append(abs(math.remainder(x, 2 * math.pi)))
    assert math.isclose(
        math.fsum(errors) / len(errors), row["antisymmetry_err"], rel_tol=0, abs_tol=1.0e-13
    )
    counts["orientation_records"] += 1
    counts["paired_vectors"] += 2


def scores(ep, entry, row, counts, full):
    assert list(row["scores"]) == EXPECTED[ep]
    fit = row["fit"]
    assert fit["calib"]["calib_split_id"] == TRAIN and fit["total_steps"] == 1280
    assert fit["n_params"] == (232193 if full else 80577) + 129 * (ep in (P, T))
    counts["fits"] += 1
    for key, preds in row["scores"].items():
        assert tuple(preds) == PREC
        info = entry["slices"][key]
        targets = info["targets"]
        for item in preds.values():
            if ep in (A, P):
                orient(ep, item, targets, counts)
                for base in ("chronological_baseline", "query_only_baseline"):
                    orient(ep, item[base], targets, counts)
                chrono = item["chronological_baseline"]
                expected = [
                    (i if early else j)
                    for i, j, early in zip(
                        item["fwd"]["outputs"],
                        item["rev"]["outputs"],
                        info["earlier_first"],
                        strict=True,
                    )
                ]
                assert expected == chrono["fwd"]["outputs"] == chrono["rev"]["outputs"]
                if ep == A:
                    assert chrono["worst_orientation_both_correct"] == 0
                assert item["query_only_baseline"]["worst_orientation_both_correct"] == 0
                for direction in ("fwd", "rev"):
                    q = item["query_only_baseline"][direction]
                    assert q["outputs"][:512] == q["outputs"][512:] and q["both_correct_count"] == 0
            else:
                check_output(ep, item, targets)
                counts["paired_vectors"] += 1


def pin_reference(ep, entry, prior):
    row = entry["part_a"][ARMS[0]]
    pin = prior["arms"][ARMS[0]]
    assert row["train_tokens_sha256"] == pin["train_tokens_sha256"] and row["fit"] == pin["fit"]
    for key, preds in pin["scores"].items():
        fresh = row["scores"][key]
        for prec in PREC:
            actual = fresh[prec]
            assert actual.get("fwd", actual) == preds[prec], (ep, key, prec)
        if ep in (A, P):
            assert fresh["bf16"]["rev"] == preds["swap_public_roles_bf16"]
    for key, sl in prior["slices"].items():
        current = entry["slices"][key]
        assert current["H_sha256"][ARMS[0]] == sl["unified_sha256"]
        for k, v in sl.items():
            if k not in ("gate_open_members", "full_sha256", "unified_sha256"):
                assert current[k] == v


def verify_factorial(fact):
    cells = fact["cells"]
    assert tuple(cells) == ("base", "F", "D", "FD")
    vals = {}
    for name, cell in cells.items():
        assert cell["pair_count"] == 64
        vals[name] = (
            math.fsum(
                max(abs(a * 8192 - b) for a, b in zip(y, t, strict=True))
                for y, t in zip(cell["outputs"], cell["targets"], strict=True)
            )
            / 128
        )
        assert math.isclose(vals[name], cell["mean_max_error_samples"], rel_tol=0, abs_tol=1e-10)
    for k in ("F", "D"):
        assert math.isclose(fact[k], vals[k] - vals["base"], rel_tol=0, abs_tol=1e-10)
    assert math.isclose(
        fact["interaction"], vals["FD"] - vals["D"] - vals["F"] + vals["base"], rel_tol=0, abs_tol=1e-10
    )
    assert set(fact["attribution"]) == {"base_to_F", "base_to_D", "D_to_FD", "F_to_FD"}
    group = fact["groups"]
    assert sorted(i for a, b in group.values() for i in range(a, b)) == list(range(192))
    for path in fact["attribution"].values():
        s = path["shares"]
        assert s.keys() == group.keys() and s["dft_a"] + s["dft_b"] == path["shifted_dft"]
        assert s["dft_b"] + s["smooth_and_zero_odd"] == path["legacy_position_144_192"]


def endpoints(data, host, counts):
    old = RESULTS / "phase2_v2e_interference_cpu_audit.json"
    assert data["reference_sha256"] == sha(old)
    pins = json.loads(old.read_bytes())["endpoints"]
    assert data["checkpoint_sha256"]["stage14b"] == host["stage14b_sha256"]
    assert data["checkpoint_sha256"]["global_recon_only"] == host["source_sha256"]
    assert data["U_sha256"] == host["U_sha256"] and data["beta_r"] == host["beta_r"]
    archive = json.loads((RESULTS / "phase2_v2e_116tok_4ep_cpu_audit.json").read_bytes())
    assert archive["direct_result_sha256"] == data["reference_sha256"]
    assert archive["checkpoint_sha256"] == data["checkpoint_sha256"]
    assert (
        archive["U_sha256"]["global_recon_only"] == data["U_sha256"]
        and archive["beta_r"] == data["beta_r"]
    )
    assert all(
        o["passed"] and max(o["max_isometry_error"], o["max_cross_u_error"]) < 1e-4
        for o in data["orthogonality"].values()
    )
    proto = data["protocol"]
    assert (
        proto["fit_seed"],
        proto["role_seed"],
        proto["epochs"],
        proto["batch_size"],
        proto["steps"],
        proto["encoder_updates"],
    ) == (2241900, 2241900, 40, 128, 1280, 0)
    assert tuple(proto["variants"]) == ARMS
    assert set(data["endpoints"]) == set(EXPECTED)
    for ep, entry in data["endpoints"].items():
        assert list(entry["slices"]) == [TRAIN, *EXPECTED[ep]]
        for key, s in entry["slices"].items():
            assert s["pairs"] == (2048 if key == TRAIN else 512)
            if key != TRAIN:
                assert len(s["targets"]) == 1024
            assert s["signature_disjoint"] and s["seed"] == proto["seeds"][key]
            assert set(s["bf16_Ut_inverse"]) == set(ARMS[0 if ep in (P, A) else 1 : 3])
            assert all(0 < v["relative_frobenius"] < 0.01 for v in s["bf16_Ut_inverse"].values())
        a, b = entry["part_a"], entry["part_b"]
        assert tuple(a) == ARMS
        expected = {
            (v, s) for v in ARMS[:3] for s in "BA" if ep in (P, A) or (s == "B" and v != ARMS[0])
        }
        assert len(b) == len(expected) and {(r["variant"], r["design"]) for r in b.values()} == expected
        assert [(r["variant"], r["design"], name) for name, r in b.items()] == list(
            map(tuple, proto["part_b"][ep])
        )
        for name, r in a.items():
            assert r["train_tokens_sha256"] == entry["slices"][TRAIN]["H_sha256"][name]
        if ep in (P, A):
            roles = entry["slices"][TRAIN]["roles"]
            assert (
                roles["epochs"],
                roles["seed"],
                roles["parents"],
                roles["swapped_per_stratum"],
                roles["swapped_per_parent"],
            ) == (40, 2241900, 2048, 128, 20)
            assert roles["odd_is_complement"]
            for name, r in b.items():
                if r["design"] == "A":
                    assert r["fit"]["role_sha256"] == roles["digest"]
                    assert r["fit"]["calib"] == b[name[:-1] + "B"]["fit"]["calib"]
            old_b = archive["endpoints"][ep]["arms"]["full116_qr_plus_v2e"]
            new_b = b["full116_qr_plus_v2e_B"]
            assert old_b["fit"] == new_b["fit"]
            for k, ref in old_b["scores"].items():
                for q in PREC:
                    assert new_b["scores"][k][q]["fwd"] == ref[q]
                assert new_b["scores"][k]["bf16"]["rev"] == ref["swap_public_roles_bf16"]
            counts["full116_reference_fits"] += 1
        for rows in (a, b):
            for row in rows.values():
                scores(ep, entry, row, counts, rows is b)
        pin_reference(ep, entry, pins[ep])
        counts["direct_reference_fits"] += 1
        if ep == T:
            for arm in ARMS[1:]:
                row = a[arm]
                drop = max(
                    a[ARMS[0]]["scores"][key][prec]["both_correct_count"]
                    - row["scores"][key][prec]["both_correct_count"]
                    for key in (PROMO, HELD)
                    for prec in PREC
                )
                assert drop == row["max_drop"] and ("factorial" in row) == (drop > 20)
                if drop > 20:
                    fact = row["factorial"]
                    assert fact["seed"] == 6100026 and fact["pairs_per_cell"] == 64
                    verify_factorial(fact)
                    for cell in fact["cells"].values():
                        check_output(T, cell, cell["targets"])
                        counts["paired_vectors"] += 1
                    for path in fact["attribution"].values():
                        assert path["midpoints"] == 48 and path["observations"] == 128
                        assert (
                            abs(sum(path["shares"].values()) - 1 - path["signed_closure_error"]) < 1e-9
                        )
                    counts["factorials"] += 1
    assert counts["fits"] == 32 and counts["orientation_records"] == 240
    assert counts["paired_vectors"] == 528 + 4 * counts["factorials"]
    for mode in ("metadata_only", "power_only"):
        cut = data["cuts"][mode]
        assert (
            cut["pairs"] == 16
            and cut["torch_equal"]
            and cut["integer_bits_equal"]
            and cut["encoder_calls"] == 0
        )
        assert len(set(cut["bf16_bits_sha256"])) == 1
    r = data["p0_stress"]
    assert r["pages"] == 1000 and r["eligible"] == 875 and r["silence_pages"] == 125
    assert r["fp32_prefix_bitwise_equal"] and r["bf16_inverse_equal"]
    errors = dict(r["eligible_page_nrmse"])
    silence = dict(r["silent_page_max"])
    assert len(errors) == 875 and len(silence) == 125 and set(errors) | set(silence) == set(range(1000))
    assert (
        max(errors.values()) == r["max_nrmse"]
        and r["max_candidate_vs_legacy_inverse_error"] == max(silence.values()) == 0
    )
    assert sum(e < 0.02 for e in errors.values()) == r["strict_nrmse_lt_002"] >= 0.99 * 875


def main():
    if not __debug__:
        raise RuntimeError("assertions disabled")
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == HEAD
    assert not subprocess.check_output(["git", "diff", "--name-only", "HEAD"])
    assert not list(RESULTS.glob("*.partial.json")) and not list(RESULTS.glob("*v2f*partial.tmp"))
    data = load("contracts")
    counts = Counter()
    contracts(data, counts)
    endpoints(load("endpoints"), data["host"], counts)
    files = [
        *ROOT.glob("phase2_v2[fg]_*.py"),
        *(ROOT / "tests").glob("test_phase2_v2[fg]_*.py"),
        *RESULTS.glob("*v2f*"),
    ]
    for path in files:
        assert not re.search(rb"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----", path.read_bytes())
    hygiene = check_hygiene(files)
    assert hygiene["hygiene_hits"] == 0 and hygiene["files_scanned"] == len(files), hygiene
    print("verified", dict(counts), "hygiene", hygiene, "git diff empty")


if __name__ == "__main__":
    main()
