"""Read-only independent replay of raw member outputs. No Torch, fits or generators.

Run as a module after both diagnostics. The pairing, decoding and tolerances
are implemented independently of the production scoring path. This verifies
internal consistency, not a second experimental replication.
"""

from __future__ import annotations

from collections import Counter
import json
import math
import statistics

from .phase2_v2e_runtime import ROOT, OUTPUTS, POLICY, LIMIT, sha

TRAIN, PROMO, HELD, ID = (
    "phase2_probe_train",
    "phase2_promotion",
    "phase2_heldout_tpl",
    "in_dist_same_regime",
)
A, T, F, P = "amplitude_ordering", "onset_and_offset", "open_signed_frequency", "continuous_c5_phase"
EXPECTED = {A: [PROMO, HELD], T: [PROMO, ID, HELD], F: [PROMO], P: [PROMO, HELD]}


def check_output(ep, record, targets, swap=False):
    ok = []
    errors = []
    for y, target in zip(record["outputs"], targets, strict=True):
        assert all(math.isfinite(x) for x in y)
        assert len(y) == (2 if ep in (P, T) else 1)
        if swap:
            assert ep in (A, P)
            target = -target
        if ep == A:
            ok.append((y[0] >= 0) == (target == 1))
        elif ep == F:
            errors.append(abs(y[0] - target))
            ok.append(y[0] * target > 0 and errors[-1] <= 1 / 64)
        elif ep == T:
            errors.append(max(abs(v * 8192 - u) for v, u in zip(y, target, strict=True)))
            ok.append(errors[-1] <= 128)
        elif ep == P:
            angle = math.atan2(y[1], y[0]) - target
            errors.append(abs(math.atan2(math.sin(angle), math.cos(angle))))
            ok.append(errors[-1] <= math.pi / 4)
    n = len(ok) // 2
    bits = [int(a and b) for a, b in zip(ok[:n], ok[n:], strict=True)]
    assert record["pair_pass"] == bits and record["member_count"] == sum(ok)
    assert record["pair_count"] == n and sum(bits) == record["both_correct_count"]
    if errors:
        assert math.isclose(record["median"], statistics.median(errors), abs_tol=1e-12)
        assert math.isclose(record["maximum"], max(errors), abs_tol=1e-12)
        assert math.isclose(
            record["p95"], statistics.quantiles(errors, n=100, method="inclusive")[94], abs_tol=1e-10
        )
    return sum(bits)


def verify_endpoint(ep, entry, arms, seeds, counts):
    slices = entry["slices"]
    assert list(slices) == [TRAIN, *EXPECTED[ep]] and list(entry["arms"]) == arms
    for key, d in slices.items():
        n = 2048 if key == TRAIN else 512
        assert d["seed"] == seeds[key] and d["pairs"] == n and d["signature_disjoint"]
        if ep == T:
            assert d["timing_meta_equal"] == n
        if ep == P:
            assert d["phase_power_equal"] == n
        if ep in (T, F):
            assert d["interval_columns_10_14_exact_zero"]
        if key != TRAIN:
            assert len(d["targets"]) == 1024 and sorted(Counter(d["strata"]).values()) == [64] * 8
    for arm, row in entry["arms"].items():
        fit = row["fit"]
        scores = row["scores"]
        assert fit["total_steps"] == 1280 and fit["calib"]["calib_split_id"] == TRAIN
        assert fit["n_params"] == (
            232193 if arm.startswith("full116") else 232129 if arm.startswith("rel24") else 80577
        ) + (129 if ep in (T, P) else 0)
        counts["fits"] += 1
        assert list(scores) == EXPECTED[ep]
        values = []
        for k, s in scores.items():
            assert len(s) == (3 if ep in (A, P) else 2)
            for prec, stats in s.items():
                swap = prec == "swap_public_roles_bf16"
                check_output(ep, stats, slices[k]["targets"], swap)
                counts["swap" if swap else "standard"] += 1
            bf = s["bf16"]
            values.append(
                f"{s['fp32']['both_correct_count']}/{bf['both_correct_count']}"
                + (f"@{bf['median']:.6f}" if ep != A else "")
                + (f" swap:{s['swap_public_roles_bf16']['both_correct_count']}" if ep in (A, P) else "")
            )
        print(ep, arm, " | ".join(values))


def verify(mode):
    data = json.loads(OUTPUTS[mode].read_text("utf8"))
    assert data["status"] == "COMPLETE" and all(data[k] == v for k, v in POLICY.items())
    execution = data["execution_audit"]
    proto = data["protocol"]
    assert execution["exit_code"] == 0 and execution["process_and_job_commit_limit_bytes"] == LIMIT
    assert 0 < data["peak_private_memory_bytes"] <= execution["PeakPagefileUsage"] <= LIMIT
    assert execution["wall_time_s"] >= data["wall_time_s"] > 0
    assert all(sha(ROOT / name) == value for name, value in data["source_sha256"].items())
    assert set(data["endpoints"]) == set(EXPECTED)
    counts = Counter()
    for ep in EXPECTED:
        verify_endpoint(ep, data["endpoints"][ep], proto["arms"], proto["seeds"], counts)
    if mode == "direct":
        verify_endpoint(
            T,
            data["dot_timing_seed_bridge"],
            proto["extra_dot_timing_arms"],
            proto["extra_dot_timing_seeds"],
            counts,
        )
        for cell in data["endpoints"][T]["arms"]["e1_e2_full"]["factorial"]["cells"].values():
            check_output(T, cell, cell["targets"])
            counts["counterfactual"] += 1
    else:
        stress = data["p0_stress"]
        err = dict(stress["eligible_page_nrmse"])
        silent = dict(stress["silent_page_max"])
        assert (
            len(silent) == 125
            and set(err).isdisjoint(silent)
            and set(err) | set(silent) == set(range(1000))
        )
        assert max(silent.values()) == stress["max_candidate_vs_legacy_inverse_error"] == 0
        assert sum(v < 0.02 for v in err.values()) == stress["strict_nrmse_lt_002"] >= 0.99 * len(err)
        for k in ("power_only", "metadata_only"):
            cut = data["cuts"][k]
            assert (
                cut["torch_equal"]
                and cut["integer_bits_equal"]
                and cut["pairs"] == 16
                and cut["v2e_calls"] == 0
            )
    assert counts["fits"] == proto["fits"]
    print(mode, dict(counts), execution)
    return data


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    direct = verify("direct")
    packet = verify("packet")
    assert packet["direct_result_sha256"] == sha(OUTPUTS["direct"])
    for ep, keys in EXPECTED.items():
        a, b = [d["endpoints"][ep] for d in (direct, packet)]
        for k in [TRAIN, *keys]:
            for field in ("unified_sha256", "sha256_x", "coord_sha256", "targets"):
                assert a["slices"][k].get(field) == b["slices"][k].get(field)
        for k in keys:
            for x, ref, arm in [
                (a, "e1_e2_full", "v2e_unified"),
                (b, "full116_qr_plus_const", "full116_qr_plus_v2e"),
            ]:
                old, new = [x["arms"][v]["scores"][k]["bf16"]["pair_pass"] for v in (ref, arm)]
                delta = Counter(i - j for i, j in zip(new, old, strict=True))
                print(ep, k, arm, "rescued/lost/unchanged", delta[1], delta[-1], delta[0])
    print("independent raw score, provenance and cross-layout checks passed")


if __name__ == "__main__":
    main()
