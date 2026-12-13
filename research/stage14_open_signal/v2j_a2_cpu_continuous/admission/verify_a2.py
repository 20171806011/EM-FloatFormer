"""Read-only verifier. Standard library only, no tensor runtime or historical I/O."""
from __future__ import annotations
import json
import math
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from materialize_a2 import HEAD, BASIS, code_root, content_digest as fp, need, sha

ACTION = "A2_SYNTHETIC_PARITY_ONLY"
WALL = 180
REPORT = "synthetic_parity.json"
LIMIT = 2_999_984_128
WHEEL = "ae4bb28409f5370852bd71af221066236c38d647f780d9b0a7240c330a9c12df"
VIEWS = {"full116": 116, "first92": 92}
STAGES = ("guarded_import", "legacy_denied_full116", "legacy_denied_first92",
          "synthetic_reference", "repaired_pair", "precision_grid", "negative_controls", "cleanup")
ENV = dict(OMP_NUM_THREADS="4", MKL_NUM_THREADS="4", OPENBLAS_NUM_THREADS="1",
           PYTHONDONTWRITEBYTECODE="1", PYTEST_DISABLE_PLUGIN_AUTOLOAD="1",
           MALLOC_ARENA_MAX="2", OMP_STACKSIZE="1M", TORCH_FORCE_WEIGHTS_ONLY_LOAD="1",
           CUDA_VISIBLE_DEVICES="")


def load(path):
    def unique(pairs):
        d = dict(pairs)
        need(len(d) == len(pairs), "duplicate key")
        return d
    def bad(*_):
        raise ValueError("unexpected nonfinite number")
    doc = json.loads(path.read_bytes(), object_pairs_hook=unique, parse_constant=bad)
    json.dumps(doc, allow_nan=False)
    return doc


def wire(obj):
    return sha((json.dumps(obj, allow_nan=False, separators=(",", ":")) + "\n").encode("utf-8"))


def ishash(v):
    return type(v) is str and re.fullmatch("[a-f0-9]{64}", v) is not None


def real(v):
    return type(v) in (int, float) and math.isfinite(v)


def eq(obj, **fields):
    need(fp({k: obj[k] for k in fields}) == fp(fields), "unexpected fields: " + ",".join(fields))


def resources(v):
    need(set(v) == {"vm_peak_bytes", "vm_size_bytes", "vm_hwm_bytes", "vm_rss_bytes",
                    "max_rss_bytes", "threads"} and all(type(n) is int and n > 0 for n in v.values())
         and v["vm_size_bytes"] <= v["vm_peak_bytes"] <= LIMIT
         and v["vm_rss_bytes"] <= v["vm_hwm_bytes"] <= v["vm_peak_bytes"], "resource observation")


def verify(doc, code):
    need(set(doc) == {"scope", "reservation", "worker", "execution_audit"}
         and doc["scope"] == ACTION, "wrong receipt scope")
    lock, body, audit = [doc[k] for k in ("reservation", "worker", "execution_audit")]
    need(set(lock) == {"action", "status", "wall_limit_s", "input_manifest", "input_fingerprint"},
         "extra reservation fields")
    inp = lock["input_manifest"]
    eq(lock, action=ACTION, status="INCOMPLETE", wall_limit_s=WALL, input_fingerprint=fp(inp))
    eq(inp, head=HEAD, basis_sha256=BASIS, entry_sha256=code, purpose=ACTION)
    env = inp["runtime"]
    eq(env, torch="2.12.1+cpu", torch_wheel_sha256=WHEEL, environment=ENV,
       backend="linux_x86_64_rlimit_as")
    need(env["python"].startswith("3.12.") and ishash(env["dependencies_sha256"])
         and ishash(env["python_sha256"]), "runtime binding")
    eq(body, **{**lock, "status":"WORKER_COMPLETE"}, last_stage="cleanup")
    need(set(body) == set(lock) | {"last_stage", "report", "native_resources", "wall_time_s",
                                  "guard_fingerprint"}, "unexpected worker data")
    eq(audit, parent_checked=True, exit_code=0, permit_sha256=None, wall_limit_s=WALL,
       reservation_sha256=wire(lock), worker_bytes_sha256=wire(body), worker_body_sha256=fp(body),
       input_fingerprint=fp(inp), environment=ENV, backend="linux_x86_64_rlimit_as",
       threads_only=True, tsync=True, seccomp_filter=True, preimport_guard=True,
       kill_on_parent_exit=True, rlimit_as_soft_bytes=LIMIT, rlimit_as_hard_bytes=LIMIT,
       seccomp_arch=0xc000003e, clone_flags_exact=0x3d0f00, clone3_errno=38,
       fork_exec_errno=1, affinity=env["cpus"])
    need(len(set(audit["affinity"])) == 4 and ishash(audit["seccomp_bpf_sha256"]) and
         audit["filter_count_after"] == audit["filter_count_before"] + 1 and
         audit["controller_pid"] != audit["worker_pid"] and
         all(type(audit[k]) is int and audit[k] > 0 for k in ("worker_pid", "controller_pid",
             "filter_count_after", "max_rss_bytes")), "native resource guard")
    extra = {"backend", "exit_code", "wall_time_s", "wall_limit_s", "cpu_time_s", "max_rss_bytes",
             "input_fingerprint", "reservation_sha256", "permit_sha256", "parent_checked",
             "worker_bytes_sha256", "worker_body_sha256"}
    need(fp({k:v for k,v in audit.items() if k not in extra}) == body["guard_fingerprint"],
         "guard fingerprint")
    need(all(real(t) for t in (body["wall_time_s"], audit["wall_time_s"], audit["cpu_time_s"]))
         and 0 < body["wall_time_s"] <= audit["wall_time_s"] <= WALL and audit["cpu_time_s"] > 0,
         "wall time")
    r = body["report"]
    eq(r, scope="SYNTHETIC_PARITY_ONLY", decision="NO_GO", historical_admission=False,
       historical_fits=0, optimizer_updates=0, completed_optimizers=0,
       checkpoint_reads=0, synthetic_steps=0)
    need(set(r["resources"]) == set(STAGES), "missing stage")
    snapshots = [audit["startup"], *[r["resources"][k] for k in STAGES], body["native_resources"]]
    for snap in snapshots:
        resources(snap)
    peaks = [snap["vm_peak_bytes"] for snap in snapshots]
    need(peaks == sorted(peaks) and snapshots[0]["threads"] == 1, "inconsistent VmPeak")
    f = r["fixture"]
    eq(f, input_seed=501942, metadata_only_rows=4096, compact_rows=128,
       comparator="SYNTHETIC_REPEAT_ONLY", synthetic_generate=5, synthetic_banks=5)
    need(ishash(f["shared_compact_sha256"]) and ishash(f["h128_sha256"]), "fixture hashes")
    need(set(r["legacy"]) == set(r["repaired"]) == set(VIEWS), "missing length")
    calls = r["repaired_absorptions"]
    need([v["length"] for v in calls] == [116,116,92] and fp(calls[0]) == fp(calls[1]),
         "original 116 repeat")
    need(set(r["precision"]) == {v + "/" + k for v in VIEWS for k in ("fp32","bf16")},
         "missing precision")
    for i, (view, width) in enumerate(VIEWS.items(), 1):
        old, fixed, call = r["legacy"][view], r["repaired"][view], calls[i]
        expected = (["phase2_v2i_screen_cpu_audit.startup_parity",
                     "phase2_v2i_probe_protocol.verify_factored_parity"] if width == 116
                    else ["linux_compute.prefix_parity"]) + [
            "phase2_v2i_probe_protocol.check_forward_absorb",
            "phase2_v2i_probe_protocol.configure_v2i_probe",
            "adamw.__init__", "adam.__init__", "linux_compute.forbidden"]
        eq(old, status="EXPECTED_DENIAL", reason="optimizer or fit forbidden in admission",
           length=width, stack=expected, optimizer_type="AdamW", initialized=False,
           state_allocated=False, steps=0, groups=1, lr=.001, eps=1e-8, betas=[.9,.999],
           weight_decay=.01, decoupled_weight_decay=True, n_params=232193,
           alpha=call["alpha"], already_absorbed_sha256=call["absorbed_sha256"])
        need(ishash(call["absorbed_sha256"]) and real(call["alpha"]) and call["alpha"] > 0,
             "absorption link")
        eq(fixed, endpoint="amplitude_ordering", split="phase2_probe_train", seed=2242900,
           batch_size=128, materialized_shape=[128,width,2560], passed=True,
           variant="v2f_ext_c_g025", sha256_x=f["shared_compact_sha256"], H128_sha256=f["h128_sha256"],
           absorb_coord_max_abs=call["absorb_coord_max_abs"], absorb_logits_max_abs=call["absorb_logits_max_abs"])
        if width == 92:
            eq(fixed, prefix_bitwise=True, tail_invariant=True)
        for k in ("S_t_rel_diff","alpha_rel_diff","forward_max_abs","grad_rel_l2",
                  "tok_grad_rel_l2","absorb_coord_max_abs","absorb_logits_max_abs"):
            need(real(fixed[k]) and 0 <= fixed[k] < (1e-4 if "grad" in k else 1e-5),
                 "synthetic parity bound")
        for q in ("fp32","bf16"):
            grid = r["precision"][view + "/" + q]
            eq(grid, input_dtype="torch.float32" if q == "fp32" else "torch.bfloat16",
               activation_dtype="torch.float32", length=width, batch=128, alpha=1.25, probe_seed=42,
               trainable_parameters=232193, probe_state_unchanged_during_backward=True,
               gradients_checked_in_common_coordinates=True)
            need(type(grid["tensors"]) is int and grid["tensors"] > 0 and
                 ishash(grid["input_sha256"]) and len(grid["logits_sha256"]) == 2 and
                 all(ishash(v) for v in grid["logits_sha256"]), "missing packet or gradient")
            for k in ("gradient_rel_l2","coord_gradient_rel_l2","noncoord_gradient_rel_l2"):
                need(real(grid[k]) and 0 <= grid[k] < 1e-4, "gradient mismatch")
            need(all(real(grid[k]) and 0 <= grid[k] < 1e-4 for k in
                     ("output_max_abs","output_rel_l2")) and
                 abs(grid["unadjusted_coord_gradient_rel_l2"]-.2) < 1e-4 and
                 abs(grid["sgd_unclipped_direction_discrepancy"]-.5625) < 1e-4 and
                 grid["adam_first_adaptive_term_discrepancy"] > .1, "coordinate counterexample")
    need(len({v["input_sha256"] for v in r["precision"].values()}) == 4, "precision substitution")
    negatives = {**{"bad_" + k:"not frozen S_absorb" for k in
                    ("warmup","absorb","zero_bias","no_decay_1d","pool_factor")},
                 **{"scale_" + k:"invalid coord_scale" for k in ("nan","zero","negative","infinite")},
                 "dtype":"nonstandard probe state", "truncated_mask":"input must be a complete packet",
                 "nonzero_prefix_coord17":"17th prefix coordinate must be zero",
                 "aliased_probe":"aliased probe copies", "all_masked":"wrong admission tensor geometry"}
    need(r["negatives"] == negatives, "negative guard coverage")
    return dict(legacy_denials=2, repaired_views=2, paired_input_cases=4, negative_controls=len(negatives),
                decision="NO_GO", historical_fits=0, optimizer_updates=0)


if __name__ == "__main__":
    need(len(sys.argv) == 2, "expected a single synthetic receipt")
    print(json.dumps(verify(load(Path(sys.argv[1])), code_root()), sort_keys=True))
