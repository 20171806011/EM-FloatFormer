"""Read-only scalar replay. No Torch, RF generation, checkpoint or CLI access."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
import hashlib
import json
import math
import random
import re
import statistics
import struct
import subprocess
import sys

from research.stage10.common.contracts import check_hygiene, HYGIENE_PATTERNS
from .phase2_v2e_verify import A, T, P, F as FREQ, TRAIN, PROMO, HELD, ID, EXPECTED, check_output
from .phase2_v2f_verify import finite_float, rf_bits, scores, verify_factorial
from .phase2_v2h_prereg_manifest import seal
from .phase2_v2h_runtime import ENV, HEAD, LIMIT, MODULES, OUTPUTS, POLICY, RESULTS, ROOT, sha, sources

REGISTRY = "dee113f41535e905532ecbeb6ee3304576d7be22332c3af42cc2bd396846ca94"
SEAL = "2265c2a8b6922e2ecd7d5e914f2b753efd8f35db747011e9be6c2344e660de9e"
C25, S1, S2 = ARMS = ("v2f_ext_c_g025", "v2h_s1", "v2h_s2")
SEEDS = (2241900, 2242900)
SPLITS = {TRAIN: 2241000, PROMO: 2341000, ID: 2241500, HELD: 2441000}


def unique(fields):
    result = dict(fields)
    if len(result) != len(fields):
        raise ValueError("duplicate key")
    return result


def load(mode):
    data = json.loads(OUTPUTS[mode].read_bytes(), object_pairs_hook=unique,
                      parse_constant=finite_float, parse_float=finite_float)
    assert data["head"] == HEAD and data["status"] == "COMPLETE" and data["device"] == "cpu"
    assert data["schema"] == MODULES[mode] + "_v1" and data["threads"] == 4
    assert all(type(data[k]) is type(v) and data[k] == v for k, v in POLICY.items())
    assert data["source_sha256"] == sources(mode)
    e = data["execution_audit"]
    assert e["attached_suspended"] is True and e["environment"] == ENV and e["exit_code"] == 0
    assert 0 < data["wall_time_s"] <= e["wall_time_s"] and e["PeakWorkingSetSize"] > 0
    assert 0 < data["peak_private_memory_bytes"] <= e["PeakPagefileUsage"] <= LIMIT == 2_999_984_128
    assert 0 < e["PeakJobMemoryUsed"] <= e["process_and_job_commit_limit_bytes"] == LIMIT
    budget = data["budget"]
    assert budget["caps"] == dict(A=15, B=45, C=40, reserve=20) and budget["total"] == 120
    assert budget["status"] == "NO_SPEND_AUTHORIZED" and not budget["settled"] and budget["active"] is None
    assert budget["require_meter"] and budget["require_enforced_stop"] and budget["concurrency"] == 1
    assert budget["unknown_billing"] == "STOP_PENDING_ZERO" and not budget["reserve_auto_release"]
    return data


def _tail_below(success, j):
    # Integer upper tail at the two adjacent grid points, no CP library.
    w = j**4096
    num = w
    for i in range(4096 - success):
        w = w * (4096-i) * (1000000-j) // (j * (i+1))
        num += w
    return 200 * num < 1000000**4096


def power(data):
    m = data["prereg"]
    assert json.loads(json.dumps(seal())) == m
    assert m["design_seal"] == SEAL and m["registry_sha"] == m["design"]["registry"] == REGISTRY
    assert not m["fresh_generators_opened"] and not m["execution_sealed"] and not m["static_overlap"]
    assert hashlib.sha256(json.dumps(m["design"], sort_keys=True, separators=(",", ":")).encode()).hexdigest() == SEAL
    table = data["power"]
    assert table["trials"] == 4096 and len(table["rows"]) == 10
    assert table["catastrophe_joint_power"] == {str(n): float(F(25431, 25600)**(2*n)) for n in (445, 247)}
    for i, row in enumerate(table["rows"]):
        family = (12, 16, 24, 84, 1)[i // 2]
        d = 2 + i % 2
        gates = 84 if family == 1 else family
        assert (row["M"], row["delta"], row["gates"]) == (family, d/100, gates)
        assert row["family"] == ("IUT-84" if family == 1 else str(family))
        n = row["G_zero"]
        assert F(100-d, 100)**n <= F(1, 20*family) < F(100-d, 100)**(n-1)
        first = {}
        k = -1
        for g in range(n, row["G95"] + 1):
            # Both fixed-k inequalities are nondecreasing in g.
            while (k < g and 95**(g-k-1) * 82**(k+1) >= 20*family * 75**g
                   and 100**(g-k-1) * 98**(k+1) >= 20*family * (100-d)**g):
                k += 1
            mass = term = 343**g
            for h in range(k):
                term = term * (g-h) * 169 // (343 * (h+1))
                mass += term
            lower = 1 - gates * (1 - F(mass if k >= 0 else 0, 512**g))
            for t in (85, 90, 95):
                if lower > F(t, 100):
                    first.setdefault(t, g)
        assert first == {t: row[f"G{t}"] for t in (85, 90, 95)}
        assert k == row["kcut"] and F(row["lower_exact"]) == lower and float(lower) == row["joint_lower"]
        seed = 202612120300 + 1000 * family + d
        assert seed == row["seed"]
        bits = random.Random(seed).getrandbits
        def draw():
            return bits(g) & bits(g) & bits(g)
        passed = 0
        for _ in range(4096):
            panel = []
            for _ in range(2):
                common = draw()
                for gate in range(gates // 2):
                    if not gate % 12:
                        block = common | draw()
                    panel.append((block | draw()).bit_count())
            passed += max(panel) <= k
        assert row["success"] == passed
        j = round(row["cp95_lower"] * 1e6)
        assert row["cp95_lower"] == j/1e6 and _tail_below(passed, j) and not _tail_below(passed, j+1)


def mixed(data, counts):
    old = json.loads((RESULTS / "phase2_v2f_mixed_rf_and_contracts_audit.json").read_bytes())
    assert len(data["mixed_rf"]) == 11 and tuple(data["invariants"]) == ARMS
    for i, (r, prior) in enumerate(zip(data["mixed_rf"], old["mixed_rf"], strict=True)):
        assert r["seed"] == 28010+i and r["N"] == 128 and r["L"] == 8192
        assert all(r[k] == prior[k] for k in ("kind", "db", "targets", "sha256_x"))
        assert r["arms"][C25] == prior["arms"][C25] and tuple(r["arms"]) == ARMS
        for k, mode in r["arms"].items():
            assert list(mode) == ["Q", "U", "R"]
            for v in mode.values():
                counts["mixed_metrics"] += rf_bits(r["kind"], True, v, r["targets"])
                counts["mixed_cells"] += 1
            if k != C25:
                e = r["fp32_inverse"][k]
                assert len(e["per_page"]) == 128 and min(e["per_page"]) >= 0
                assert max(e["per_page"]) == e["max_abs"] < 1e-4
    assert counts["mixed_metrics"] == 306 and counts["mixed_cells"] == 99
    for r in data["invariants"].values():
        assert r["seed"] == 8421 and [v["length"] for v in r["extremes"]] == [128, 4096, 8192]
        assert r["dark_bytes_equal"] and r["rejected_visible_nan"] and r["isolated_pages_equal"]
        assert max(r["rotation"], r["conjugation"]) < 2e-6
    swap = data["swap"]
    assert max(swap["envelope_delta"], swap["page_delta"]) < 1e-12
    for k in (S1, S2):
        for q in "QUR":
            r = swap["arms"][k][q]
            assert [[v.index(max(v)) for v in side] for side in r["sums"]] == r["peaks"] == [[19,7],[7,19]]
        for mode in ("power_only", "metadata_only"):
            cut = data["cuts"][k][mode]
            assert cut["pairs"] == 16 and cut["torch_equal"] and cut["integer_bits_equal"]
            assert cut["legacy_prefix_equal"] and cut["both_members_distinct_iq"] and not cut["encoder_calls"]
            assert cut["member_shape"] == [116, 2560] and len(set(cut["bf16_bits_sha256"])) == 1
        p = data["p0_stress"][k]
        errors, silence = dict(p["eligible_page_nrmse"]), dict(p["silent_page_max"])
        assert p["pages"] == 1000 and p["seed"] == 14001 and set(errors) | set(silence) == set(range(1000))
        assert p["fp32_prefix_bitwise_equal"] and p["bf16_inverse_equal"]
        assert max(errors.values()) == p["max_nrmse"] and len(errors) == p["eligible"] == 875
        assert sum(0 <= e < 0.02 for e in errors.values()) == p["strict_nrmse_lt_002"] == 875
        assert len(silence) == p["silence_pages"] == 125 and set(silence.values()) == {0.0}
        assert p["max_candidate_vs_legacy_inverse_error"] == p["silence_max_abs"] == 0


def odd(ep, record, targets, loss):
    axis = record["odd_bias"]
    assert axis["axis"] == ("BCE_logit" if ep == A else "sin_sign_diagnostic_not_angular_gate")
    margins, ds, biases, hits = [], [], [], []
    for f, r, y in zip(record["fwd"]["outputs"], record["rev"]["outputs"], targets, strict=True):
        d, a = (f[-1]-r[-1])/2, (f[-1]+r[-1])/2
        if ep == A:
            hits.append((d >= 0) == (y == 1))
        else:
            angle = math.atan2(d, (f[0]+r[0])/2)
            hits.append(abs(math.remainder(angle-y, 2*math.pi)) <= math.pi/4)
            y = (math.sin(y) > 0) - (math.sin(y) < 0)
        margins.append(y*d)
        ds.append(abs(d))
        biases.append(abs(a))
    assert min(margins) == axis["min_yd"] and statistics.median(ds) == axis["median_abs_d"]
    assert statistics.median(biases) == axis["median_abs_a"] and axis["train_final_loss"] == loss
    assert sum(a >= m for a, m in zip(biases, margins)) == axis["count_abs_a_ge_yd"]
    bits = [int(a and b) for a, b in zip(hits[:512], hits[512:], strict=True)]
    assert bits == axis["odd_pair_bits"] and sum(bits) == axis["odd_only_both_correct"]


def paired(row, ref):
    for k in ARMS:
        a, b = [row["full116"].get(f"full116_qr_plus_{k}_s{seed}") for seed in SEEDS]
        if k == C25:
            a = ref["part_b"]["full116_qr_plus_" + k + "_A"]
        for key in (PROMO, HELD):
            for direction in ("fwd", "rev", "worst"):
                def bits(arm, q):
                    x = arm["scores"][key][q]
                    return x["worst_orientation_bits"] if direction == "worst" else x[direction]["pair_pass"]
                table = [0] * 4
                lost = 0
                for x, y, u, v in zip(bits(a,"fp32"), bits(a,"bf16"), bits(b,"fp32"), bits(b,"bf16"), strict=True):
                    table[2*y+v] += 1
                    lost += (x and not y) or (u and not v)
                assert row["two_seed"][k][key][direction] == dict(B=table[3], L=lost, seed_table=table)


def endpoints(data, counts):
    prior = RESULTS / "phase2_v2f_4ep_role_cpu_audit.json"
    assert data["reference_sha256"] == {f.name:sha(f) for f in (prior, RESULTS / "phase2_v2f_mixed_rf_and_contracts_audit.json")}
    assert hashlib.sha256(prior.read_bytes().replace(b"\r\n", b"\n")).hexdigest() == (
        "d2a68cb5bc7c35f35c3b793a2b544912237acc3cce30c691eceedba2e99c6673")
    history = json.loads(prior.read_bytes())
    assert all(data[k] == history[k] for k in ("U_sha256", "checkpoint_sha256", "beta_r", "threads", "torch_version"))
    assert all(v["passed"] and max(v["max_isometry_error"], v["max_cross_u_error"]) < 1e-4
               for v in data["orthogonality"].values())
    proto = data["protocol"]
    assert proto["seeds"] == SPLITS and tuple(proto["fit_seeds"]) == SEEDS
    assert (proto["fit_seed"], proto["role_seed"], proto["train_pairs"], proto["eval_pairs"], proto["batch_size"],
            proto["epochs"], proto["steps"], proto["encoder_updates"]) == (2241900, 2241900, 2048, 512, 128, 40, 1280, 0)
    assert (proto["direct_fits"], proto["full116_fits"], proto["total_updates"]) == (2, 14, 20480)
    assert set(data["endpoints"]) == {A, P, T, FREQ}
    for ep, row in data["endpoints"].items():
        ref = history["endpoints"][ep]
        role = ep in (A, P)
        assert list(row["slices"]) == [TRAIN, *EXPECTED[ep]]
        for key, s in row["slices"].items():
            assert s["pairs"] == (2048 if key == TRAIN else 512) and s["seed"] == SPLITS[key]
            assert s["signature_disjoint"] and s["split"] == (TRAIN if key == ID else key)
            assert all(s[k] == v for k, v in ref["slices"][key].items() if k not in ("H_sha256", "bf16_Ut_inverse"))
            assert s["H_sha256"][C25] == ref["slices"][key]["H_sha256"][C25]
            assert set(s["H_sha256"]) == set(ARMS) and len(set(s["H_sha256"].values())) == 3
            inv = s["bf16_Ut_inverse"]
            assert set(inv) == set(ARMS if role else (S1, S2))
            assert all(0 < v["relative_frobenius"] < 0.01 for v in inv.values())
            if role:
                assert inv[C25] == ref["slices"][key]["bf16_Ut_inverse"][C25]
        assert set(row["direct"]) == ({S1, S2} if ep == T else set())
        for k, direct in row["direct"].items():
            assert direct["seed"] == SEEDS[0] and direct["train_tokens_sha256"] == row["slices"][TRAIN]["H_sha256"][k]
            scores(ep, row, direct, counts, False)
            fact = direct["factorial"]
            verify_factorial(fact)
            assert fact["seed"] == 6100026 and fact["pairs_per_cell"] == 64
            for name, cell in fact["cells"].items():
                assert cell["x_sha256"] == ref["part_a"][C25]["factorial"]["cells"][name]["x_sha256"]
                check_output(T, cell, cell["targets"])
                counts["paired_vectors"] += 1
            for path in fact["attribution"].values():
                assert path["midpoints"] == 48 and path["observations"] == 128
                assert abs(sum(path["shares"].values()) - 1 - path["signed_closure_error"]) < 1e-9
            counts["factorials"] += 1
        matrix = {(k, seed) for k in (S1,S2) for seed in (SEEDS if role else SEEDS[:1])}
        if role:
            matrix.add((C25, SEEDS[1]))
        assert set(row["full116"]) == {f"full116_qr_plus_{k}_s{seed}" for k, seed in matrix}
        for k, seed in matrix:
            r = row["full116"][f"full116_qr_plus_{k}_s{seed}"]
            assert (r["variant"], r["seed"], r["design"]) == (k, seed, "A" if role else "B")
            scores(ep, row, r, counts, True)
            if role:
                assert r["fit"]["role_sha256"] == row["slices"][TRAIN]["roles"]["digest"]
                for key, values in r["scores"].items():
                    for record in values.values():
                        odd(ep, record, row["slices"][key]["targets"], r["fit"]["train_final_loss"])
                        counts["odd_records"] += 1
        if role:
            paired(row, ref)
    assert counts["fits"] == 16 and counts["odd_records"] == 40 and counts["factorials"] == 2
    assert counts["paired_vectors"] == 276 and counts["orientation_records"] == 120


def _trace(log, pages, length):
    assert len(log) == length
    for i, step in enumerate(log):
        n = 4 + 116 * pages + i
        assert step["cursor"] == n and step["memory"] is None and step["cache_class"] == "SimpleNamespace"
        assert step["mask"]["shape"] == [1, n] and 0 <= step["token_id"] < 16
        assert step["position"]["shape"] == [1, n if i == 0 else 1]
        assert step["hashes"]["token"] == hashlib.sha256(struct.pack("<q", step["token_id"])).hexdigest()
        assert step["logits"] == dict(shape=[16], dtype="torch.bfloat16")
        if i:
            assert step["hashes"]["input_ids"] == log[i-1]["hashes"]["token"]
        layer, = step["layers"]
        assert layer["kind"] == "toy" and layer["cursor"] == n
        for k, shape in {"kv":[n,2,8], "s":[2560], "conv":[4,8]}.items():
            t = layer["tensors"][k]
            assert t["shape"] == shape and t["dtype"] == "torch.float32"
            assert t["logical_bytes"] == t["unique_storage_bytes"] == 4 * math.prod(shape)
            assert re.fullmatch("[a-f0-9]{64}", step["hashes"]["layer_0." + k])
        assert step["deduped_storage_bytes"] == 64 * n + 10368


def smoke(data):
    assert data["design_seal"] == SEAL and data["simulated_receiver"]
    assert not data["gpu_session"] and not data["hardware_validated"]
    a = data["A1"]
    assert len(a["steps"]) == 64 and a["reference_steps"] == [32,64]
    assert a["prior"] == C25 and a["real_assets"] == 0 and a["batch_pages"] == [4,1]
    for i, r in enumerate(a["steps"], 1):
        assert r["step"] == i and r["full_reference"] == (i % 32 == 0)
        assert r["finite"] and r["hidden"] == "bfloat16" and r["cu_per_update_estimate"] is None
        assert min(r["grad"], r["min_targets"], r["min_visible"], r["update_s"]) > 0
        assert r["targets"] >= 5 * r["min_targets"] and r["elapsed_s"] >= r["io_s"] + r["update_s"]
        c = r["comparisons"]
        expected = {"h", "residual", "gradient"} | {f"mix_{j}" for j in range(6)}
        if not i % 32:
            expected.add("master")
            assert c["master"]["max_abs"] <= 0.001
        assert set(c) == expected
        for key, item in c.items():
            assert 0 <= item["lost"] <= item["fp_nonzero"]
            assert item["zero_rate"] == (item["lost"] / item["fp_nonzero"] if item["fp_nonzero"] else None)
            if item["fp_zero"] or item["mixed_zero"]:
                assert key == "residual" and i == 1 and item["max_abs"] == 0
        assert c["h"]["relative_l2"] <= 0.01 and c["h"]["cosine"] >= 0.999
        assert c["gradient"]["relative_l2"] <= 0.2 and c["gradient"]["cosine"] >= 0.98
        assert c["residual"]["max_abs"] <= 0.005
    h = data["A2"]
    assert h["params"] == 43520 and h["before"] == h["after"] and h["orth"] < 1e-4
    assert not h["real_4b"] and h["host"] == "CausalToyHost" and h["load_memory"] is None
    assert h["host_grads"] == h["encoder_grads"] == h["bypass_calls"] == 0
    assert h["clean_text_bypass"] == [0.0, 0.0]
    _trace(h["plain"], 0, 4)
    for mode, ep in (("power_only", P), ("metadata_only", T)):
        cut = h["cuts"][mode]
        assert cut["endpoint"] == ep and cut["pairs"] == len(cut["per_pair"]) == 16 and not cut["encoder_calls"]
        assert cut["torch_equal"] and cut["uint8_equal"] and cut["cache_and_logits_equal"]
        for r in cut["per_pair"]:
            assert r["packet_sha256"][0] == r["packet_sha256"][1] and r["byte_diff"] == 0
            _trace(r["trace"], 1, 2)
    for n, row in zip((1, 4, 8, 16), h["profiles"], strict=True):
        assert row["pages"] == n and row["W_grad_norm"] > 0 and row["legacy92_equal"]
        assert not row["backward_cache"] and row["backward_memory"] is None
        _trace(row["trace"], n, 2)


def clean():
    repo = ROOT.parents[1]
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip() == HEAD
    assert not subprocess.check_output(["git", "diff", "--name-only", "HEAD"], cwd=repo)
    assert not list(ROOT.rglob("*.partial.json")) and not list(RESULTS.glob("*v2h*.partial.tmp"))
    files = [*ROOT.glob("phase2_v2h_*.py"), ROOT / "launch_colab_phase2_v2h_stage_a.py",
             *(ROOT / "tests").glob("test_phase2_v2h_*.py"), *RESULTS.glob("*v2h*")]
    report = RESULTS / "astra_v2h_zero_gpu_audit.md"
    if report.exists():
        assert report.read_text("utf8").startswith('---\nclassification: "DIAGNOSTIC_HISTORY_ONLY"\n'
            'selected_arm: null\nphase3a_admitted: false\ngpu_spend_usd: 0.0\n---')
    checks = check_hygiene(files)
    secret_hits = sum(bool(HYGIENE_PATTERNS[key].search(p.read_text("utf8"))) for p in files
                      for key in ("credential", "private_key"))
    assert checks["hygiene_hits"] == secret_hits == 0 and checks["files_scanned"] == len(files), checks
    print("hygiene", checks, "SECRET_HITS", secret_hits, "git diff empty; partial=0")


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    clean()
    audit, cpu = load("audit"), load("stage_a_cpu")
    c = Counter()
    smoke(cpu)
    power(audit)
    mixed(audit, c)
    endpoints(audit, c)
    h = cpu["A2"]
    assert audit["checkpoint_sha256"]["stage14b"] == h["stage14b_sha256"]
    assert audit["checkpoint_sha256"]["global_recon_only"] == h["source_sha256"]
    assert h["U_sha256"] == audit["U_sha256"] and h["beta_r"] == audit["beta_r"]
    assert "torch" not in sys.modules
    print("verified", dict(c), "power_cells=10, CPU only; torch_imported=False")
    for mode, path in OUTPUTS.items():
        print(mode, path.stat().st_size, sha(path))


if __name__ == "__main__":
    main()
