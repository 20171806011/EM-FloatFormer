"""V2-I Fast Associative-Factored Saddle Forensics (Zero-GPU, Zero Repo Edits).

Uses exact associative matrix contraction on the frozen low-rank sources
(`raw [N,64,307]`, `spec [N,24,271]`, `meta [N,4,64]`, `rel [N,24,192]` -> ~508 MB total)
during training (~15x speedup, <1.5 GB working set), after asserting FP32 associative parity
against materialized `[128, 116, 2560]` `synthesize` (`forward_max_abs < 1e-5`,
`grad_rel_l2 < 1e-4`, `S_t_rel_diff < 1e-5`). ALL P/H evaluations use unmodified `ambient_rows`
and `au.evaluate()` with single-forward readout and strict negative-control checks.
"""
from __future__ import annotations

import copy
import ctypes
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import traceback
import uuid

import numpy as np

HERE = Path(__file__).resolve()
OUT = HERE.with_suffix(".json")
REPO = Path(r"<USER_HOME>\.gemini\antigravity\scratch\EM-FloatFormer")
HEAD = "752cc0fb4d07cda18037d384f1cf9a86aa44be0e"
LIMIT = 2_999_984_128
ENV = dict(
    OMP_NUM_THREADS="4",
    MKL_NUM_THREADS="4",
    OPENBLAS_NUM_THREADS="1",
    PYTHONDONTWRITEBYTECODE="1",
    PYTEST_DISABLE_PLUGIN_AUTOLOAD="1",
)

SEED = 2242900
ROLE_SEED = 2241900
C25 = "v2f_ext_c_g025"
EPOCH_LOG = (4, 12, 20, 28, 40)
TOKEN_SLICES = ((0, 64), (64, 88), (88, 92), (92, 116))

CONFIGS = {
    "S_absorb": dict(absorb=True, zero_bias=False, no_decay_1d=False, pool_factor=1.0, warmup=0),
    "S_zero_bias": dict(absorb=False, zero_bias=True, no_decay_1d=False, pool_factor=1.0, warmup=0),
    "S_no_decay": dict(absorb=False, zero_bias=False, no_decay_1d=True, pool_factor=1.0, warmup=0),
    "F1": dict(absorb=True, zero_bias=True, no_decay_1d=True, pool_factor=1.0, warmup=0),
    "F2": dict(absorb=True, zero_bias=True, no_decay_1d=True, pool_factor=2.0, warmup=64),
}


def sha256_file(path: Path) -> str:
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def repo_guard() -> dict[str, str]:
    def git(*args: str) -> str:
        return subprocess.check_output(
            ["git", "--no-optional-locks", "-C", str(REPO), *args],
            env={**os.environ, "GIT_OPTIONAL_LOCKS": "0"},
            text=True,
        ).strip()

    state = dict(
        head=git("rev-parse", "HEAD"),
        status=git("status", "--porcelain=v1", "-unormal"),
        diff=git("diff", "--no-ext-diff"),
        cached=git("diff", "--cached", "--no-ext-diff"),
    )
    if state != dict(head=HEAD, status="?? research/stage11_pilot/", diff="", cached=""):
        raise RuntimeError(f"Repository workspace invariant violated: {state!r}")
    return state


def audit_hook(event: str, args: tuple) -> None:
    if event in ("socket.connect", "socket.getaddrinfo", "os.system"):
        raise PermissionError(f"Blocked operation in CPU forensics: {event}")
    if event == "open":
        p, _mode, flags = args
        if isinstance(p, (str, bytes)):
            path = os.path.normcase(os.path.abspath(os.fsdecode(p)))
            if "phase2_fresh1" in path or "phase2_fresh2" in path:
                raise PermissionError(f"Forbidden split access: {path}")
            if flags & (os.O_WRONLY | os.O_RDWR | os.O_TRUNC | os.O_CREAT | os.O_APPEND):
                if path.startswith(os.path.normcase(str(REPO)) + os.sep) and not (flags & os.O_TEMPORARY):
                    raise PermissionError(f"Repository write forbidden: {path}")


def guard_worker() -> None:
    import win32job as j

    if any(os.environ.get(k) != v for k, v in ENV.items()) or not sys.dont_write_bytecode:
        raise RuntimeError("Invalid worker thread/bytecode environment")
    job = j.OpenJobObject(4, False, os.environ["V2I_FAST_JOB"])
    try:
        info = j.QueryInformationJobObject(job, j.JobObjectExtendedLimitInformation)
        if (
            not j.IsProcessInJob(-1, job)
            or info["ProcessMemoryLimit"] != LIMIT
            or info["JobMemoryLimit"] != LIMIT
        ):
            raise RuntimeError("Worker not bound to 3GB Job Object")
    finally:
        job.Close()


def run_guarded_child() -> dict:
    import _winapi as win
    import win32job as j
    import win32process as proc

    name = "V2I_FAST_" + uuid.uuid4().hex
    job = j.CreateJobObject(None, name)
    cls = j.JobObjectExtendedLimitInformation
    info = j.QueryInformationJobObject(job, cls)
    flags = (
        j.JOB_OBJECT_LIMIT_PROCESS_MEMORY
        | j.JOB_OBJECT_LIMIT_JOB_MEMORY
        | j.JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    )
    info["BasicLimitInformation"]["LimitFlags"] |= flags
    info["ProcessMemoryLimit"] = info["JobMemoryLimit"] = LIMIT
    j.SetInformationJobObject(job, cls, info)
    env = {**os.environ, **ENV, "V2I_FAST_JOB": name, "GIT_OPTIONAL_LOCKS": "0"}
    cmd = subprocess.list2cmdline([sys.executable, "-B", "-u", str(HERE), "--worker"])
    si = subprocess.STARTUPINFO()
    hp, ht, pid, _ = win.CreateProcess(
        sys.executable, cmd, None, None, False, proc.CREATE_SUSPENDED, env, str(REPO), si
    )
    try:
        j.AssignProcessToJobObject(job, hp)
        check = j.QueryInformationJobObject(job, cls)
        if not (
            j.IsProcessInJob(hp, job)
            and check["ProcessMemoryLimit"] == check["JobMemoryLimit"] == LIMIT
            and (check["BasicLimitInformation"]["LimitFlags"] & flags) == flags
        ):
            raise RuntimeError("Job Object verification failed")
        if proc.ResumeThread(ht) != 1:
            raise RuntimeError("Unexpected suspend count")
        while win.WaitForSingleObject(hp, 1000) == win.WAIT_TIMEOUT:
            pass
        code = win.GetExitCodeProcess(hp)
        times = [ctypes.c_uint64() for _ in range(4)]
        timer = ctypes.WinDLL("kernel32", use_last_error=True).GetProcessTimes
        if not timer(ctypes.c_void_p(hp), *(ctypes.byref(v) for v in times)):
            raise ctypes.WinError(ctypes.get_last_error())
        mem = proc.GetProcessMemoryInfo(hp)
        final = j.QueryInformationJobObject(job, cls)
        return dict(
            exit_code=code,
            worker_pid=pid,
            wall_time_s=(times[1].value - times[0].value) / 1e7,
            cpu_time_s=(times[2].value + times[3].value) / 1e7,
            PeakPagefileUsage=mem["PeakPagefileUsage"],
            PeakWorkingSetSize=mem["PeakWorkingSetSize"],
            PeakJobMemoryUsed=final["PeakJobMemoryUsed"],
            process_and_job_commit_limit_bytes=LIMIT,
            attached_suspended=True,
            environment=ENV,
        )
    except BaseException:
        if win.GetExitCodeProcess(hp) == 259:
            win.TerminateProcess(hp, 1)
        raise
    finally:
        win.CloseHandle(ht)
        win.CloseHandle(hp)
        job.Close()


def save_json(data: dict) -> None:
    tmp = OUT.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=True, allow_nan=False, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, OUT)


def _factored_tok_proj(tok_weight, tok_bias, src_batch, bases_list, vm):
    import torch
    import torch.nn.functional as F

    parts = []
    for xg, (qg, beta), sl in zip(src_batch, bases_list, TOKEN_SLICES, strict=True):
        w_eff = torch.mm(tok_weight, qg) * beta
        zg = F.linear(xg.to(dtype=torch.float32), w_eff)
        mg = vm[:, sl[0] : sl[1]].unsqueeze(-1).to(dtype=torch.float32)
        parts.append(zg * mg)
    zt = torch.cat(parts, dim=1)
    if tok_bias is None:
        return zt
    return zt + tok_bias


def factored_forward(model, src_batch, bases_list, coord_feats, token_valid_mask):
    import torch

    vm = token_valid_mask.to(dtype=torch.bool, device=model.tok_proj.weight.device)
    tok_out = _factored_tok_proj(model.tok_proj.weight, model.tok_proj.bias, src_batch, bases_list, vm)
    coord_raw = model.coord_proj(coord_feats.to(dtype=torch.float32, device=tok_out.device))
    scale_val = float(model.coord_scale.item())
    coord_scaled = coord_raw if scale_val == 1.0 else (model.coord_scale * coord_raw)
    h_in = model.in_norm(tok_out + coord_scaled)

    kpm = ~vm
    all_masked = kpm.all(dim=1)
    if bool(all_masked.any().item()):
        kpm = kpm.clone()
        kpm[all_masked, 0] = False

    sa_out, _ = model.self_attn(h_in, h_in, h_in, key_padding_mask=kpm, need_weights=False)
    h_sa = model.sa_norm(h_in + sa_out)
    q = model.pool_queries.expand(h_sa.shape[0], -1, -1)
    p_out, _ = model.pool_attn(q, h_sa, h_sa, key_padding_mask=kpm, need_weights=False)
    p_flat = model.pool_norm(p_out).reshape(h_sa.shape[0], model.num_queries * model.width)
    return model.mlp(p_flat)


def compute_train_only_coord_scale_factored(
    probe,
    sources_full: tuple,
    bases_list: list,
    coord_feats,
    token_valid_mask,
    *,
    eps: float = 1e-8,
    alpha_min: float = 1e-3,
    alpha_max: float = 10.0,
    calib_split_id: str = "phase2_probe_train",
    batch_size: int = 256,
) -> dict:
    import torch

    with torch.no_grad():
        n_samples = int(coord_feats.shape[0])
        w_t = probe.tok_proj.weight.detach().to(dtype=torch.float32)
        sum_sq_t = 0.0
        sum_sq_c = 0.0
        valid_tok_cnt = 0
        width = int(probe.width)

        for st in range(0, n_samples, max(1, int(batch_size))):
            en = min(st + max(1, int(batch_size)), n_samples)
            src_b = [g[st:en] for g in sources_full]
            bc = coord_feats[st:en].to(dtype=torch.float32)
            bm = token_valid_mask[st:en].to(dtype=torch.bool)
            zt = _factored_tok_proj(w_t, None, src_b, bases_list, bm)
            zc = probe.coord_proj(bc)
            pzt = zt - zt.mean(dim=-1, keepdim=True)
            pzc = zc - zc.mean(dim=-1, keepdim=True)
            cnt = int(bm.sum().item())
            if cnt > 0:
                sum_sq_t += float(pzt[bm].to(dtype=torch.float64).pow(2).sum().item())
                sum_sq_c += float(pzc[bm].to(dtype=torch.float64).pow(2).sum().item())
                valid_tok_cnt += cnt

        denom = float(valid_tok_cnt * width)
        s_t = math.sqrt(sum_sq_t / denom)
        s_c = math.sqrt(sum_sq_c / denom)
        raw_alpha = 1.0 if s_t <= eps else (s_t / max(s_c, eps))
        alpha = 1.0 if s_t <= eps else min(max(raw_alpha, alpha_min), alpha_max)
        return {
            "alpha": float(alpha),
            "raw_alpha": float(raw_alpha),
            "S_t": float(s_t),
            "S_c": float(s_c),
            "alpha_min": float(alpha_min),
            "alpha_max": float(alpha_max),
            "alpha_clipped": bool(s_t > eps and alpha != raw_alpha),
            "st_zero_fallback": bool(s_t <= eps),
            "eps": float(eps),
            "calib_split_id": str(calib_split_id),
            "valid_token_count": int(valid_tok_cnt),
        }


def configure_v2i_probe(model, *, absorb: bool, zero_bias: bool, no_decay_1d: bool, pool_factor: float):
    import torch

    n = sum(p.numel() for p in model.parameters() if p.requires_grad)
    assert n <= 250_000 and math.isfinite(pool_factor) and pool_factor > 0
    alpha = float(model.coord_scale.item())
    assert math.isfinite(alpha) and alpha > 0
    with torch.no_grad():
        if absorb:
            model.coord_proj.weight.mul_(alpha)
            model.set_coord_scale(1.0)
        if zero_bias:
            model.tok_proj.bias.zero_()
        if pool_factor != 1.0:
            model.pool_queries.mul_(pool_factor)
    decay, keep = [], []
    for name, p in model.named_parameters():
        if not p.requires_grad:
            continue
        is_1d = p.ndim <= 1 or name.endswith(".bias") or "norm" in name
        (keep if (no_decay_1d and is_1d) else decay).append(p)
    groups = [dict(params=ps, weight_decay=wd) for ps, wd in ((decay, 0.01), (keep, 0.0)) if ps]
    assert sum(p.numel() for g in groups for p in g["params"]) == n
    return torch.optim.AdamW(groups, lr=0.001, eps=1e-8), alpha


def verify_startup_parity(ep: str, sources_full: tuple, bases_list: list, weights, d, au, leg, opt_a) -> dict:
    import torch

    sl = slice(0, 128)
    src128 = [g[sl] for g in sources_full]
    src128_fact = [src128[0], src128[1], src128[2], torch.where(d.mask[sl, 92][:, None, None], src128[3], 0.0)]
    buf128 = au.legacy.synthesize(au.PACKET, src128, weights, d.mask[sl, 92])

    torch.manual_seed(SEED)
    m_ref = opt_a.CalibratedPhase1ShallowProbe(2560, leg._endpoint_out_dim(ep), coord_dim=17)
    m_fact = copy.deepcopy(m_ref)

    cal_ref = opt_a.compute_train_only_coord_scale(m_ref, buf128, d.coords[sl], d.mask[sl], calib_split_id=au.TRAIN)
    cal_fact = compute_train_only_coord_scale_factored(
        m_fact, src128_fact, bases_list, d.coords[sl], d.mask[sl], calib_split_id=au.TRAIN
    )
    s_t_rel_diff = abs(cal_fact["S_t"] - cal_ref["S_t"]) / max(cal_ref["S_t"], 1e-12)
    alpha_rel_diff = abs(cal_fact["alpha"] - cal_ref["alpha"]) / max(cal_ref["alpha"], 1e-12)
    assert s_t_rel_diff < 1e-5 and alpha_rel_diff < 1e-5, (s_t_rel_diff, alpha_rel_diff)

    m_ref.set_coord_scale(cal_ref["alpha"])
    m_fact.set_coord_scale(cal_ref["alpha"])

    # Verify forward & gradient associative equivalence
    y128 = leg._build_targets_tensor(ep, d.examples)[sl]
    m_ref.zero_grad(set_to_none=True)
    m_fact.zero_grad(set_to_none=True)
    out_ref = m_ref(buf128, d.coords[sl], d.mask[sl])
    out_fact = factored_forward(m_fact, src128_fact, bases_list, d.coords[sl], d.mask[sl])
    forward_max_abs = float((out_ref.detach() - out_fact.detach()).abs().max())
    assert forward_max_abs < 1e-5, f"forward_max_abs={forward_max_abs}"

    loss_ref = leg._compute_probe_loss(ep, out_ref, y128)
    loss_fact = leg._compute_probe_loss(ep, out_fact, y128)
    loss_ref.backward()
    loss_fact.backward()

    g_ref = torch.cat([p.grad.detach().flatten() for p in m_ref.parameters()])
    g_fact = torch.cat([p.grad.detach().flatten() for p in m_fact.parameters()])
    grad_rel_l2 = float((g_ref - g_fact).norm() / g_ref.norm().clamp_min(1e-12))
    tok_g_rel_l2 = float(
        (m_ref.tok_proj.weight.grad - m_fact.tok_proj.weight.grad).norm()
        / m_ref.tok_proj.weight.grad.norm().clamp_min(1e-12)
    )
    assert grad_rel_l2 < 1e-4 and tok_g_rel_l2 < 1e-4, (grad_rel_l2, tok_g_rel_l2)

    # Verify check_forward_absorb (V2-I1.md exact check) on buf128
    m_abs = copy.deepcopy(m_ref).eval()
    m_ref.eval()
    configure_v2i_probe(m_abs, absorb=True, zero_bias=False, no_decay_1d=False, pool_factor=1.0)
    with torch.no_grad():
        za, da = m_ref.forward_with_diagnostics(buf128, d.coords[sl], d.mask[sl])
        zb, db = m_abs.forward_with_diagnostics(buf128, d.coords[sl], d.mask[sl])
    torch.testing.assert_close(da["coord_scaled"], db["coord_scaled"], rtol=2e-5, atol=1e-6)
    torch.testing.assert_close(za, zb, rtol=2e-4, atol=2e-6)

    del buf128, src128, m_ref, m_fact, m_abs, out_ref, out_fact, loss_ref, loss_fact, g_ref, g_fact
    gc.collect()
    return dict(
        batch_size=128,
        S_t_rel_diff=s_t_rel_diff,
        alpha_rel_diff=alpha_rel_diff,
        forward_max_abs=forward_max_abs,
        grad_rel_l2=grad_rel_l2,
        tok_grad_rel_l2=tok_g_rel_l2,
        absorb_coord_max_abs=float((da["coord_scaled"] - db["coord_scaled"]).abs().max()),
        absorb_logits_max_abs=float((za - zb).abs().max()),
        passed=True,
    )


def summarize_eval(ep: str, scores: dict, targets, train_final_loss: float, hv) -> dict:
    out = {}
    for prec, rec in scores.items():
        f = np.asarray(rec["fwd"]["outputs"], dtype=np.float64)[:, -1]
        r = np.asarray(rec["rev"]["outputs"], dtype=np.float64)[:, -1]
        d = (f - r) / 2.0
        a = (f + r) / 2.0
        ob = hv.odd_bias(ep, rec, targets, train_final_loss)
        ob_clean = {k: v for k, v in ob.items() if k != "odd_pair_bits"}
        qb = rec["query_only_baseline"]
        cb = rec["chronological_baseline"]
        row = dict(
            FRW=[rec["fwd_both_correct"], rec["rev_both_correct"], rec["worst_orientation_both_correct"]],
            antisymmetry_err=rec["antisymmetry_err"],
            d_std=float(d.std()),
            a_mean=float(a.mean()),
            median_abs_d=float(np.median(np.abs(d))),
            median_abs_a=float(np.median(np.abs(a))),
            odd_bias=ob_clean,
            query_only_FRW=[qb["fwd_both_correct"], qb["rev_both_correct"], qb["worst_orientation_both_correct"]],
            chrono_FRW=[cb["fwd_both_correct"], cb["rev_both_correct"], cb["worst_orientation_both_correct"]],
        )
        if ep == "continuous_c5_phase":
            f2 = np.asarray(rec["fwd"]["outputs"], dtype=np.float64)
            row["cos_std"] = float(f2[:, 0].std())
            row["sin_std"] = float(f2[:, 1].std())
            row["sin_d_std"] = row["d_std"]
        out[prec] = row
    return out


def train_one_factored(
    ep: str,
    cfg_name: str,
    cfg: dict,
    sources_full: tuple,
    bases_list: list,
    d,
    z,
    au,
    leg,
    opt_a,
    data_root: dict,
):
    import torch

    t0 = time.perf_counter()
    torch.manual_seed(SEED)
    model = opt_a.CalibratedPhase1ShallowProbe(2560, leg._endpoint_out_dim(ep), coord_dim=17)
    expected_params = 232193 if ep == au.AMP else 232322
    assert leg.count_trainable_params(model) == expected_params

    calib = compute_train_only_coord_scale_factored(
        model, sources_full, bases_list, d.coords, d.mask, calib_split_id=au.TRAIN
    )
    model.set_coord_scale(calib["alpha"])
    opt, raw_alpha = configure_v2i_probe(
        model,
        absorb=cfg["absorb"],
        zero_bias=cfg["zero_bias"],
        no_decay_1d=cfg["no_decay_1d"],
        pool_factor=cfg["pool_factor"],
    )
    warm = int(cfg["warmup"])
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=1280 - warm, eta_min=0.00005)
    y = leg._build_targets_tensor(ep, d.examples)
    g = torch.Generator().manual_seed(SEED)
    n_examples = len(d.coords)

    traj = []
    steps = 0
    val = float("nan")
    for epoch, flags in enumerate(z, 1):
        c, t = au.apply_role_permutation(d.coords, y, flags.repeat(2), ep)
        assert torch.equal(c[~d.mask], d.coords[~d.mask])
        ep_losses = []
        last_update = None
        for idx in torch.randperm(n_examples, generator=g).split(128):
            if steps < warm:
                for grp in opt.param_groups:
                    grp["lr"] = 0.001 * (steps + 1) / warm
            elif steps == warm and warm > 0:
                for grp in opt.param_groups:
                    grp["lr"] = 0.001
            cur_lr = opt.param_groups[0]["lr"]
            opt.zero_grad(set_to_none=True)
            src_b = [seg[idx] for seg in sources_full]
            pred = factored_forward(model, src_b, bases_list, c[idx], d.mask[idx])
            loss = leg._compute_probe_loss(ep, pred, t[idx])
            if not torch.isfinite(loss):
                raise ValueError(f"Non-finite loss at {ep}/{cfg_name} step={steps}")
            loss.backward()
            val = float(loss.detach())
            ep_losses.append(val)
            gn = float(torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True))

            need_log = (epoch in EPOCH_LOG) and (steps % 32 == 31)
            if need_log:
                old_w = model.coord_proj.weight.detach().clone()
            opt.step()
            if steps >= warm:
                sched.step()
            if need_log:
                delta = model.coord_proj.weight.detach() - old_w
                wd = old_w * (cur_lr * 0.01)
                last_update = dict(
                    step=steps + 1,
                    lr=cur_lr,
                    actual_l2=float(delta.norm()),
                    nominal_decay_l2=float(wd.norm()),
                    adaptive_l2=float((delta + wd).norm()),
                    effective_delta_l2=float(delta.norm() * model.coord_scale),
                    ratio_to_decay=float(delta.norm() / max(float(wd.norm()), 1e-12)),
                )
            steps += 1
            del pred, loss, src_b

        if epoch in EPOCH_LOG:
            rec_ep = dict(
                epoch=epoch,
                step=steps,
                epoch_mean_loss=sum(ep_losses) / len(ep_losses),
                last_batch_loss=val,
                last_grad_norm=gn,
                coord_update=last_update,
                elapsed_s=time.perf_counter() - t0,
            )
            traj.append(rec_ep)
            print(
                f"  [{ep}][{cfg_name}] ep={epoch:2d} mean_loss={rec_ep['epoch_mean_loss']:.6f} last={val:.6f} "
                f"eff_d={last_update['effective_delta_l2']:.4e} ratio={last_update['ratio_to_decay']:.2f} "
                f"t={rec_ep['elapsed_s']:.1f}s",
                flush=True,
            )
            data_root["progress"] = dict(
                endpoint=ep,
                config=cfg_name,
                epoch=epoch,
                mean_loss=rec_ep["epoch_mean_loss"],
                last_loss=val,
                elapsed_s=rec_ep["elapsed_s"],
                peak_private_memory_bytes=au.peak_private(),
            )
            save_json(data_root)

    assert steps == 1280
    model.eval().requires_grad_(False)
    fit_meta = dict(
        endpoint=ep,
        config=cfg_name,
        cfg_flags=cfg,
        seed=SEED,
        n_params=expected_params,
        total_steps=steps,
        train_final_loss=val,
        final_epoch_mean_loss=traj[-1]["epoch_mean_loss"],
        raw_alpha=raw_alpha,
        effective_coord_scale=float(model.coord_scale.item()),
        calib=calib,
        trajectory=traj,
        train_wall_s=time.perf_counter() - t0,
        peak_private_memory_bytes=au.peak_private(),
    )
    return {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}, fit_meta


def run_endpoint(
    ep: str,
    cfg_names: list[str],
    qr,
    weights,
    ref_ep: dict,
    data_root: dict,
    au,
    hv,
    leg,
    opt_a,
    verify_parity: bool = False,
):
    import torch

    ep_res = data_root["endpoints"][ep] = dict(
        variant=C25,
        seed=SEED,
        archived_A0_ref=ref_ep["full116"][hv.name(C25, SEED)],
        runs={},
    )
    seen = set()
    saved_states = {}
    ps, us, _ = weights
    bases_list = [(ps[0][0], float(ps[0][1])), (ps[1][0], float(ps[1][1])), (ps[2][0], float(ps[2][1])), (us[au.RECON], float(ps[1][1]))]

    # 1) Factored compact-bank TRAIN extraction & training (~508 MB RAM; zero 4.86 GB training mmap!)
    print(f"\n=== [{ep}] Extracting Compact Source Banks for TRAIN ===", flush=True)
    d_tr, xs_tr = au.generate(ep, au.TRAIN, seen)
    z = au.schedule(d_tr.examples)
    pin_tr = ref_ep["slices"][au.TRAIN]
    assert d_tr.info["sha256_x"] == pin_tr["sha256_x"] and d_tr.info["coord_sha256"] == pin_tr["coord_sha256"]
    assert au.tensor_hash(z) == pin_tr["roles"]["digest"]

    with au.banks(xs_tr, qr, au.V2FEncoder(C25), d_tr) as (raw_tr, h_tr):
        assert d_tr.info["H_sha256"][C25] == pin_tr["H_sha256"][C25]
        active = d_tr.mask[:, 92]
        if verify_parity:
            data_root["factored_parity"] = verify_startup_parity(
                ep, (*raw_tr, h_tr[C25]), bases_list, weights, d_tr, au, leg, opt_a
            )
            print("PARITY VERIFIED:", json.dumps(data_root["factored_parity"]), flush=True)
            save_json(data_root)

        # Clone the ~508 MB compact float32 sources out of mmap before exiting au.banks
        h_active = torch.where(active[:, None, None], h_tr[C25], 0.0).clone()
        sources_full = (raw_tr[0].clone(), raw_tr[1].clone(), raw_tr[2].clone(), h_active)

    del xs_tr, raw_tr, h_tr, active
    gc.collect()

    run_list = list(cfg_names)
    for idx_c, cfg_name in enumerate(run_list):
        print(f"[{ep}] Training {cfg_name} (fit {idx_c + 1})...", flush=True)
        state, fit_meta = train_one_factored(
            ep, cfg_name, CONFIGS[cfg_name], sources_full, bases_list, d_tr, z, au, leg, opt_a, data_root
        )
        saved_states[cfg_name] = state
        ep_res["runs"][cfg_name] = dict(fit=fit_meta, scores={})
        save_json(data_root)
    if ep == "continuous_c5_phase" and all(
        ep_res["runs"][c]["fit"]["train_final_loss"] > 0.05 for c in run_list
    ):
        print(f"[{ep}] Neither S_absorb nor F1 <= 0.05; triggering dynamic F2 fallback...", flush=True)
        state, fit_meta = train_one_factored(
            ep, "F2", CONFIGS["F2"], sources_full, bases_list, d_tr, z, au, leg, opt_a, data_root
        )
        saved_states["F2"] = state
        ep_res["runs"]["F2"] = dict(fit=fit_meta, scores={})
        save_json(data_root)

    del sources_full, h_active, d_tr, z
    gc.collect()

    # 2) Unmodified materialized `ambient_rows` + `au.evaluate()` sequentially on P and H
    for split in (au.PROMO, au.HELD):
        print(f"=== [{ep}] Materializing ambient_rows & Evaluating on {split} ===", flush=True)
        d_ev, xs_ev = au.generate(ep, split, seen)
        pin_ev = ref_ep["slices"][split]
        assert d_ev.info["sha256_x"] == pin_ev["sha256_x"] and d_ev.info["coord_sha256"] == pin_ev["coord_sha256"]
        with au.banks(xs_ev, qr, au.V2FEncoder(C25), d_ev) as (raw_ev, h_ev):
            assert d_ev.info["H_sha256"][C25] == pin_ev["H_sha256"][C25]
            with au.ambient_rows(au.PACKET, [*raw_ev, h_ev[C25]], weights, d_ev.mask[:, 92]) as buf_ev:
                for cfg_name, state in saved_states.items():
                    model = opt_a.CalibratedPhase1ShallowProbe(2560, leg._endpoint_out_dim(ep), coord_dim=17)
                    model.load_state_dict(state)
                    model.eval().requires_grad_(False)
                    raw_scores = au.evaluate(ep, model, buf_ev, d_ev)
                    t_loss = ep_res["runs"][cfg_name]["fit"]["train_final_loss"]
                    ep_res["runs"][cfg_name]["scores"][split] = summarize_eval(ep, raw_scores, d_ev.targets, t_loss, hv)
                    bf = ep_res["runs"][cfg_name]["scores"][split]["bf16"]
                    assert bf["query_only_FRW"] == [0, 0, 0], f"Negative control leakage: {ep}/{cfg_name}/{split}"
                    if ep == au.AMP:
                        assert bf["chrono_FRW"][2] == 0, f"AMP chrono W nonzero: {ep}/{cfg_name}/{split}"
                    print(
                        f"  [{ep}][{cfg_name}][{split}] BF16 F/R/W={bf['FRW']} anti={bf['antisymmetry_err']:.4f} "
                        f"odd={bf['odd_bias']['odd_only_both_correct']} query={bf['query_only_FRW']} chrono={bf['chrono_FRW']}",
                        flush=True,
                    )
                    del model, raw_scores
                del buf_ev
        del xs_ev, raw_ev, h_ev, d_ev
        gc.collect()
        save_json(data_root)

    saved_states.clear()
    gc.collect()


def select_winner(endpoints: dict) -> dict:
    amp_runs = endpoints["amplitude_ordering"]["runs"]
    c5_runs = endpoints["continuous_c5_phase"]["runs"]
    candidates = ["S_absorb", "F1", "F2"]
    eligible = []
    for c in candidates:
        if c not in amp_runs or c not in c5_runs:
            continue
        if amp_runs[c]["fit"]["train_final_loss"] <= 0.05 and c5_runs[c]["fit"]["train_final_loss"] <= 0.05:
            eligible.append(c)
    winner = eligible[0] if eligible else None
    return dict(
        rule="Simplest among {S_absorb, F1, F2} with train_final_loss <= 0.05 on BOTH AMP@2242900 and C5@2242900 (zero eval peeking)",
        eligible=eligible,
        selected_config=winner,
        selected_flags=CONFIGS[winner] if winner else None,
        status="WINNER_FOUND" if winner else "NO_ELIGIBLE_REPLAN_REQUIRED",
    )


def worker() -> None:
    guard_worker()
    scratch = Path(os.environ["TEMP"]).resolve()
    tempfile.tempdir = str(scratch)
    sys.addaudithook(audit_hook)
    sys.path.insert(0, str(REPO))
    import torch
    if torch.version.cuda is not None:
        raise RuntimeError("CPU-only Torch required")
    torch.set_num_threads(4)

    from research.stage14_open_signal import (
        phase1_legibility_probe as leg,
        phase1_option_a_probe as opt_a,
        phase2_v2f_4ep_role_audit as au,
        phase2_v2h_full116_cpu_audit as hv,
    )

    vh_path = REPO / "research/stage14_open_signal/results_phase2_v2/phase2_v2h_s1_s2_full116_cpu_audit.json"
    vh = json.loads(vh_path.read_bytes())

    def slim_ref(ep_key: str) -> dict:
        ref = vh["endpoints"][ep_key]
        row = ref["full116"][hv.name(C25, SEED)]
        return dict(
            slices=ref["slices"],
            full116={
                hv.name(C25, SEED): dict(
                    fit=dict(
                        train_final_loss=row["fit"]["train_final_loss"],
                        coord_scale=row["fit"]["coord_scale"],
                        calib=row["fit"]["calib"],
                    ),
                    scores={
                        sp: {
                            pr: dict(
                                FRW=[
                                    row["scores"][sp][pr]["fwd_both_correct"],
                                    row["scores"][sp][pr]["rev_both_correct"],
                                    row["scores"][sp][pr]["worst_orientation_both_correct"],
                                ],
                                antisymmetry_err=row["scores"][sp][pr]["antisymmetry_err"],
                                odd_only_both_correct=row["scores"][sp][pr]["odd_bias"]["odd_only_both_correct"],
                            )
                            for pr in ("fp32", "bf16")
                        }
                        for sp in (au.PROMO, au.HELD)
                    },
                )
            },
        )

    data_root = dict(
        schema="v2i_fast_forensics_v2_factored",
        head=HEAD,
        status="RUNNING",
        classification="DIAGNOSTIC_HISTORY_ONLY",
        selected_arm=None,
        phase3a_admitted=False,
        gpu_spend_usd=0.0,
        seed=SEED,
        variant=C25,
        guard_verified=True,
        factored_parity=None,
        endpoints={},
        selection=None,
        progress={},
    )
    save_json(data_root)

    src, qr, digests, _ = au.sources()
    assert digests == vh["checkpoint_sha256"]
    weights = au.bases(qr, src)
    del src
    gc.collect()

    run_endpoint(
        au.AMP,
        ["S_absorb", "S_zero_bias", "S_no_decay", "F1", "F2"],
        qr,
        weights,
        slim_ref(au.AMP),
        data_root,
        au,
        hv,
        leg,
        opt_a,
        verify_parity=True,
    )
    run_endpoint(
        au.PHASE,
        ["S_absorb", "F1"],
        qr,
        weights,
        slim_ref(au.PHASE),
        data_root,
        au,
        hv,
        leg,
        opt_a,
        verify_parity=False,
    )

    data_root["selection"] = select_winner(data_root["endpoints"])
    data_root["status"] = "WORKER_COMPLETE"
    save_json(data_root)
    print("\n=== FORENSICS SELECTION ===", json.dumps(data_root["selection"], indent=2), flush=True)


def parent() -> None:
    before = repo_guard()
    t0 = time.perf_counter()
    audit = run_guarded_child()
    after = repo_guard()
    assert after == before
    data = json.loads(OUT.read_bytes())
    data["execution_audit"] = audit
    data["git_before"] = before
    data["git_after"] = after
    data["parent_wall_s"] = time.perf_counter() - t0
    if audit["exit_code"] or data.get("status") != "WORKER_COMPLETE":
        data["status"] = "FAILED"
        save_json(data)
        raise RuntimeError(f"Forensics worker failed: exit_code={audit['exit_code']}")
    assert 0 < audit["PeakPagefileUsage"] <= LIMIT and 0 < audit["PeakJobMemoryUsed"] <= LIMIT
    data["status"] = "COMPLETE"
    save_json(data)
    print(
        f"COMPLETE out={OUT.name} bytes={OUT.stat().st_size} sha256={sha256_file(OUT)} "
        f"wall_s={audit['wall_time_s']:.1f} peak_pagefile={audit['PeakPagefileUsage']} "
        f"peak_wss={audit['PeakWorkingSetSize']} selected={data['selection']['selected_config']}",
        flush=True,
    )


if __name__ == "__main__":
    if os.name != "nt" or not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Windows + assertions required")
    if sys.argv[1:] == ["--worker"]:
        try:
            worker()
        except BaseException:
            try:
                cur = json.loads(OUT.read_bytes()) if OUT.exists() else {}
                cur["status"] = "FAILED"
                cur["worker_error"] = traceback.format_exc()
                save_json(cur)
            except BaseException:
                pass
            raise
    else:
        parent()
