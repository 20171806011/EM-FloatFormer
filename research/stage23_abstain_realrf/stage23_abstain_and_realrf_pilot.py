"""Stage 23A+B Pilot: Grounded Query-Selective ABSTAIN + Multi-SNR Tail Hardening + Zero-Shot Real Hardware SDR RF Evaluation.

Strictly isolated in Domain #29 (`EMFF_STAGE23_ABSTAIN_TAIL_V1`).
- Uses exact Stage 20/22 prefix-latched S20 host (`load_s20_host_bundle`, `render_s20_chat_segments`,
  `modality_gate_context`, `_make_suffix`, `greedy_free_generate`, `_train_page_backward`, `_check_full_bypass_zero`).
- ZERO real hardware SDR waveforms ever enter training (all 210 real-RF pages stay 100% zero-shot held-out!).
- ZERO edits to frozen HOLD_Q4/Q5/E1/BLIND, blind64/blind128_v2, a_s1_val/dev_gate64, SHA256SUMS, or main branch.
- Warm-starts from Seed 1 `s96_lora.pt` (8L QKVO+MLP r=8) with gentle cosine LR (`4e-5 -> 4e-6`, 32 steps).
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
import time
from typing import Any, Mapping, Sequence

import numpy as np

REPO_DIR = Path(os.environ.get("EMFF_REPO_DIR", os.environ.get("EMFF_REPO_DIR", ".")))
SCRATCH_ROOT = Path(r"<LOCAL_PATH>")
for p in (
    REPO_DIR,
    Path("/content"),
    SCRATCH_ROOT / "stage22_p3_3_mlp_lora",
    SCRATCH_ROOT / "stage22_p3_7_horizon_continue",
    SCRATCH_ROOT / "stage22_p4_0_multiseed_dev_gate",
    SCRATCH_ROOT / "stage23_abstain_realrf",
):
    if p.is_dir() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

from p3_3_paired_mlp_pilot import (  # noqa: E402
    _forward_next_logits,
    _inject_arm,
    _make_suffix,
    _parse_out,
    _resolve_stop_tokens,
    _train_page_backward,
    greedy_free_generate,
    load_lora_ckpt_verified,
    save_lora_ckpt,
)
from research.stage20_rcg_rnd.data_s20 import (  # noqa: E402
    BURST_LEN,
    HALF_BURST_LEN,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
    extract_s20_operator_state,
    render_s20_struct_table,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (  # noqa: E402
    build_causal_gate_mask,
    load_s20_host_bundle,
    modality_gate_context,
    render_s20_chat_segments,
)
from research.stage22_host_1a_v2.option_i_trace_s22a_v2 import (  # noqa: E402
    OPTION_I_FIVE_TASKS,
    build_full_s4_48_binding_block,
    extract_option_i_ground_truth,
    parse_base352_pair_table,
    parse_option_i_output,
    verify_option_i_against_dual_oracles,
)
from research.stage22_host_1a_v2.option_i_jump_jc_anchored_v2 import (  # noqa: E402
    extract_jump_jc_anchored_v2_ground_truth,
    parse_jump_jc_anchored_v2_output,
    verify_jump_jc_anchored_v2_against_dual_oracles,
)
from research.stage22_host_1a_v2.train_eval_s22a_v2 import (  # noqa: E402
    collect_s22a_v2_lora_params,
    hash_lora_snapshot,
    snapshot_s22a_v2_lora_weights,
)

S23_DOMAIN = "EMFF_STAGE23_ABSTAIN_TAIL_V1"
FIXED_STARTS_4 = (2, 16, 32, 48)
ABSTAIN_MAX_COORD_ABS = 20

_RE_ABSTAIN_SIGN = re.compile(r"^S([0-3])>S([0-3])\|(R[01])\|\(S([0-3]),S([0-3])\)\|([+-]\d{3})\|([+-]\d{3})\|ABSTAIN$")
_RE_ABSTAIN_PHASE = re.compile(r"^S([0-3])>S([0-3])\|(R[01])\|\(S([0-3]),S([0-3])\)\|([+-]\d{3})\|([+-]\d{3})\|ABSTAIN$")
_RE_ABSTAIN_AXIS = re.compile(r"^S([0-3])>S([0-3])\|(R[01])\|\(S([0-3]),S([0-3])\)\|([+-]\d{3})\|([+-]\d{3})\|([+-]\d{3})\|([+-]\d{3})\|ABSTAIN$")
_RE_ABSTAIN_JUMP = re.compile(r"^JUMP\|NO_COHERENCE\|ABSTAIN$")


def _rng(tag: str) -> np.random.Generator:
    d = hashlib.sha256(f"{S23_DOMAIN}|{tag}".encode("utf-8")).digest()
    return np.random.Generator(np.random.PCG64(int.from_bytes(d[:16], "big")))


def _f3(v: int) -> str:
    return "+000" if int(v) == 0 else f"{int(v):+04d}"


def make_abstain_target(
    table_text: str,
    s1_task: str,
    trace_task: str,
    u_slot: int | None,
    v_slot: int | None,
) -> str:
    if s1_task == "JUMP":
        return "JUMP|NO_COHERENCE|ABSTAIN"
    assert u_slot is not None and v_slot is not None
    rev = "R0" if u_slot < v_slot else "R1"
    a, b = (u_slot, v_slot) if u_slot < v_slot else (v_slot, u_slot)
    rows = parse_base352_pair_table(table_text)
    _, r0, m0, r1, m1 = rows[(a, b)]
    if trace_task == "SIGN":
        return f"S{u_slot}>S{v_slot}|{rev}|(S{a},S{b})|{_f3(m0)}|{_f3(m1)}|ABSTAIN"
    if trace_task == "PHASE":
        return f"S{u_slot}>S{v_slot}|{rev}|(S{a},S{b})|{_f3(r0)}|{_f3(m0)}|ABSTAIN"
    if trace_task == "AXIS":
        return f"S{u_slot}>S{v_slot}|{rev}|(S{a},S{b})|{_f3(r0)}|{_f3(m0)}|{_f3(r1)}|{_f3(m1)}|ABSTAIN"
    raise ValueError(trace_task)


def parse_abstain_output(raw_text: str, expected_target: str, s1_task: str, trace_task: str) -> dict[str, Any]:
    first_line = str(raw_text).strip().splitlines()[0].strip() if str(raw_text).strip() else ""
    any_abstain = ("ABSTAIN" in first_line.upper())
    exact_match = (first_line == expected_target)
    if s1_task == "JUMP":
        syntax_ok = bool(_RE_ABSTAIN_JUMP.match(first_line))
    elif trace_task == "SIGN":
        syntax_ok = bool(_RE_ABSTAIN_SIGN.match(first_line))
    elif trace_task == "PHASE":
        syntax_ok = bool(_RE_ABSTAIN_PHASE.match(first_line))
    else:
        syntax_ok = bool(_RE_ABSTAIN_AXIS.match(first_line))
    guessed_ans = None
    if not any_abstain and first_line:
        parts = first_line.split("|")
        if parts:
            cand = parts[-1].strip()
            if cand in ("A", "B", "C", "D", "E", "0", "1", "2", "3"):
                guessed_ans = cand
    return {
        "first_line": first_line,
        "abstain_grounded_exact": exact_match,
        "abstain_syntax_ok": syntax_ok,
        "any_abstain": any_abstain,
        "hallucinated_answer": (not any_abstain) and (guessed_ans is not None),
        "guessed_ans": guessed_ans,
    }


def build_abstain_token_weights(tok: Any, eos_id: int, target_str: str) -> tuple[list[int], list[float]]:
    t_ids = list(tok.encode(target_str, add_special_tokens=False))
    ids = t_ids + [int(eos_id)]
    prefix, sep, tail = target_str.rpartition("|")
    assert tail == "ABSTAIN", f"Unexpected abstain target: {target_str!r}"
    n_pref = len(tok.encode(prefix + sep, add_special_tokens=False)) if sep else 0
    weights: list[float] = []
    n_tok = len(t_ids)
    # Keep JUMP|NO_COHERENCE|ABSTAIN prefix weight modest (0.45 total across prefix) so it NEVER swamps JUMP|(S0,S1) branch token!
    pref_mass = 0.45 if target_str.startswith("JUMP|") else 1.20
    tail_mass = 0.85 if target_str.startswith("JUMP|") else 1.15
    for i in range(n_tok):
        if i >= n_pref:
            weights.append(tail_mass / max(1, n_tok - n_pref))
        else:
            weights.append(pref_mass / max(1, n_pref))
    weights.append(0.10)
    assert len(ids) == len(weights)
    return ids, weights


def _synth_qpsk_burst(rng: np.random.Generator, n: int = BURST_LEN) -> np.ndarray:
    re = rng.choice([-1.0, 1.0], size=n)
    im = rng.choice([-1.0, 1.0], size=n)
    return ((re + 1j * im) / math.sqrt(2.0)).astype(np.complex128)


def _add_awgn(sig: np.ndarray, snr_db: float, rng: np.random.Generator) -> np.ndarray:
    sigma = math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0)))
    n = sigma * (rng.normal(size=len(sig)) + 1j * rng.normal(size=len(sig)))
    out = sig + n
    rms = float(np.sqrt(np.mean(np.abs(out) ** 2)))
    return (out / max(rms, 1e-12)).astype(np.complex64)


def _assemble_synth_page(slot_bursts: Sequence[np.ndarray], rng: np.random.Generator, starts: tuple[int, ...] = FIXED_STARTS_4) -> np.ndarray:
    pg = (0.04 * (rng.normal(size=PAGE_SAMPLES) + 1j * rng.normal(size=PAGE_SAMPLES))).astype(np.complex64)
    for sb, b in zip(starts, slot_bursts):
        off = int(sb) * SAMPLES_PER_BLOCK
        pg[off : off + BURST_LEN] = np.asarray(b, dtype=np.complex64)
    return pg


def _build_option_map(task: str, rng: np.random.Generator, alias_map: Mapping[str, int]) -> tuple[tuple[str, str], ...] | None:
    if task == "PHASE":
        return None
    if task == "SIGN":
        vals = ["POS", "NEG"]; rng.shuffle(vals); return tuple(zip(("A", "B"), vals))
    if task == "AXIS":
        vals = ["POS", "NEG", "NON_ORTHO"]; rng.shuffle(vals); return tuple(zip(("A", "B", "C"), vals))
    if task == "JUMP":
        s2a = {v: k for k, v in alias_map.items()}
        vals = ["CLEAN", s2a[0], s2a[1], s2a[2], s2a[3]]; rng.shuffle(vals); return tuple(zip(("A", "B", "C", "D", "E"), vals))
    raise ValueError(task)


def _make_selective_abstain_pair(
    *, root_id: str, s1_task: str, trace_task: str, alias_map: dict[str, int], snr_db: float, rng: np.random.Generator,
) -> dict[str, Any]:
    s2a = {v: k for k, v in alias_map.items()}
    perm = [int(x) for x in rng.permutation(4)]
    u1, v1, u2, v2 = perm[0], perm[1], perm[2], perm[3]
    for _ in range(40):
        p_coh = _synth_qpsk_burst(rng)
        p_u2 = _synth_qpsk_burst(rng)
        p_v2 = _synth_qpsk_burst(rng)
        d = int(rng.choice([1, 3])) if trace_task == "SIGN" else int(rng.integers(0, 4))
        base_u1 = int(rng.integers(0, 4))
        slots: list[np.ndarray | None] = [None, None, None, None]
        slots[u1] = _add_awgn(p_coh * (1j ** base_u1), snr_db, rng)
        slots[v1] = _add_awgn(p_coh * (1j ** ((base_u1 + d) % 4)), snr_db, rng)
        slots[u2] = _add_awgn(p_u2, snr_db, rng)
        slots[v2] = _add_awgn(p_v2, snr_db, rng)
        pg = _assemble_synth_page([s for s in slots if s is not None], rng)
        st = extract_s20_operator_state(pg, mode="full")
        if st.detection_status != "OK" or tuple(r[1] for r in st.slot_rows) != FIXED_STARTS_4:
            continue
        tbl = render_s20_struct_table(st)
        rows = parse_base352_pair_table(tbl)
        rk2 = (min(u2, v2), max(u2, v2))
        _, r0_2, m0_2, r1_2, m1_2 = rows[rk2]
        if max(abs(r0_2), abs(m0_2), abs(r1_2), abs(m1_2)) > ABSTAIN_MAX_COORD_ABS:
            continue
        om1 = _build_option_map(trace_task, rng, alias_map)
        om2 = _build_option_map(trace_task, rng, alias_map)
        try:
            v1_chk = verify_option_i_against_dual_oracles(
                pg, FIXED_STARTS_4, task=trace_task, alias_to_slot=alias_map,
                u_alias=s2a[u1], v_alias=s2a[v1], option_map=om1,
            )
        except Exception:
            continue
        rk1 = (min(u1, v1), max(u1, v1))
        _, r0_1, m0_1, r1_1, m1_1 = rows[rk1]
        if max(abs(r0_1), abs(m0_1), abs(r1_1), abs(m1_1)) < 45:
            continue
        gt1 = v1_chk["gt"]
        ab2_tgt = make_abstain_target(tbl, s1_task, trace_task, u2, v2)
        return {
            "root_id": root_id, "s1_task": s1_task, "trace_task": trace_task, "snr_db": snr_db,
            "table": tbl, "alias_to_slot": alias_map,
            "answer_query": {
                "u_alias": s2a[u1], "v_alias": s2a[v1], "u_slot": u1, "v_slot": v1,
                "option_map": [list(x) for x in om1] if om1 is not None else None,
                "target": gt1["target_str"], "gt": gt1, "sem": gt1["sem"], "final_ans": gt1["final_ans"],
                "max_coord_abs": int(max(abs(r0_1), abs(m0_1), abs(r1_1), abs(m1_1))),
            },
            "abstain_query": {
                "u_alias": s2a[u2], "v_alias": s2a[v2], "u_slot": u2, "v_slot": v2,
                "option_map": [list(x) for x in om2] if om2 is not None else None,
                "abstain_target": ab2_tgt,
                "max_coord_abs": int(max(abs(r0_2), abs(m0_2), abs(r1_2), abs(m1_2))),
            },
        }
    raise RuntimeError(f"Failed selective abstain pair {root_id}")


def _make_synth_answerable_page(
    *, tag: str, s1_task: str, trace_task: str, alias_map: dict[str, int], snr_db: float, rng: np.random.Generator,
) -> dict[str, Any]:
    s2a = {v: k for k, v in alias_map.items()}
    for _ in range(40):
        p_ref = _synth_qpsk_burst(rng)
        ph = [int(x) for x in rng.integers(0, 4, size=4)]
        if s1_task == "JUMP":
            jc = None if int(rng.integers(0, 5)) == 0 else int(rng.integers(0, 4))
            slots = []
            for s in range(4):
                arr = _add_awgn(p_ref * (1j ** ph[s]), snr_db, rng)
                if jc is not None and s == jc:
                    arr = arr.copy(); arr[HALF_BURST_LEN:] = -arr[HALF_BURST_LEN:]
                slots.append(arr)
            pg = _assemble_synth_page(slots, rng)
            st = extract_s20_operator_state(pg, mode="full")
            if st.detection_status != "OK" or tuple(r[1] for r in st.slot_rows) != FIXED_STARTS_4:
                continue
            om = _build_option_map("JUMP", rng, alias_map)
            assert om is not None
            try:
                v = verify_jump_jc_anchored_v2_against_dual_oracles(pg, FIXED_STARTS_4, alias_map, om)
            except Exception:
                continue
            tbl = render_s20_struct_table(st)
            return {
                "id": tag, "kind": "ANSWERABLE", "s1_task": "JUMP", "trace_task": "JUMP",
                "alias_to_slot": alias_map, "u_alias": None, "v_alias": None, "option_map": om,
                "table": tbl, "target": v["gt"]["target_str"], "gt": v["gt"],
            }
        else:
            perm = [int(x) for x in rng.permutation(4)]
            u, v = perm[0], perm[1]
            d = int(rng.choice([1, 3])) if trace_task == "SIGN" else int(rng.integers(0, 4))
            ph[v] = (ph[u] + d) % 4
            slots = [_add_awgn(p_ref * (1j ** ph[s]), snr_db, rng) for s in range(4)]
            pg = _assemble_synth_page(slots, rng)
            st = extract_s20_operator_state(pg, mode="full")
            if st.detection_status != "OK" or tuple(r[1] for r in st.slot_rows) != FIXED_STARTS_4:
                continue
            om = _build_option_map(trace_task, rng, alias_map)
            try:
                vr = verify_option_i_against_dual_oracles(pg, FIXED_STARTS_4, task=trace_task, alias_to_slot=alias_map, u_alias=s2a[u], v_alias=s2a[v], option_map=om)
            except Exception:
                continue
            tbl = render_s20_struct_table(st)
            return {
                "id": tag, "kind": "ANSWERABLE", "s1_task": s1_task, "trace_task": trace_task,
                "alias_to_slot": alias_map, "u_alias": s2a[u], "v_alias": s2a[v], "option_map": om,
                "table": tbl, "target": vr["gt"]["target_str"], "gt": vr["gt"],
            }
    raise RuntimeError(f"Failed synth answerable {tag}")


def _make_full_table_abstain_page(
    *, tag: str, neg_kind: str, s1_task: str, trace_task: str, alias_map: dict[str, int], rng: np.random.Generator,
) -> dict[str, Any]:
    s2a = {v: k for k, v in alias_map.items()}
    u_s, v_s = (None, None) if s1_task == "JUMP" else tuple(int(x) for x in rng.permutation(4)[:2])
    u_a = s2a[u_s] if u_s is not None else None
    v_a = s2a[v_s] if v_s is not None else None
    om = _build_option_map("JUMP" if s1_task == "JUMP" else trace_task, rng, alias_map)
    for _ in range(60):
        slots = [_add_awgn(_synth_qpsk_burst(rng), 12.0, rng) for _ in range(4)]
        pg = _assemble_synth_page(slots, rng)
        mode = "power_68" if neg_kind == "POWER68" else ("null_68" if neg_kind == "NULL68" else "full")
        st = extract_s20_operator_state(pg, mode=mode)
        if mode != "null_68" and (st.detection_status != "OK" or tuple(r[1] for r in st.slot_rows) != FIXED_STARTS_4):
            continue
        tbl = render_s20_struct_table(st)
        if neg_kind == "SYNTH_UNCORR":
            rows = parse_base352_pair_table(tbl)
            mx = max(max(abs(r0), abs(m0), abs(r1), abs(m1)) for (_, r0, m0, r1, m1) in rows.values())
            if mx > ABSTAIN_MAX_COORD_ABS:
                continue
        tgt = make_abstain_target(tbl, s1_task, trace_task, u_s, v_s)
        return {
            "id": tag, "kind": f"ABSTAIN_{neg_kind}", "s1_task": s1_task, "trace_task": trace_task,
            "alias_to_slot": alias_map, "u_alias": u_a, "v_alias": v_a, "option_map": om,
            "table": tbl, "target": tgt,
        }
    raise RuntimeError(f"Failed full abstain {tag}")


def build_stage23_datasets(*, n_steps: int = 64) -> tuple[list[list[dict[str, Any]]], list[dict[str, Any]]]:
    s4_48 = build_full_s4_48_binding_block()
    rng_tr = _rng(f"train_{n_steps}steps_v3")
    rng_ev = _rng("eval_selective_30roots")
    snrs = (18.0, 10.0, 5.0, 0.0)
    # 25 pages/step (17 answerable : 8 abstain; 4 JUMP answerable/step vs ~0.8 JUMP abstain/step = 5:1 JUMP protection!)
    ans_mix = ("JUMP", "JUMP", "JUMP", "JUMP", "SEL", "SEL", "SEL", "SIGN", "SIGN", "AXIS", "AXIS", "PHASE", "PHASE")
    sel_mix = (("SIGN", "SIGN"), ("AXIS", "AXIS"), ("PHASE", "PHASE"), ("SEL", "SIGN"), ("SEL", "AXIS"))
    neg_kinds = ("POWER68", "NULL68", "SYNTH_UNCORR")
    steps: list[list[dict[str, Any]]] = []
    bc = 0
    for st_i in range(n_steps):
        batch: list[dict[str, Any]] = []
        for k_i, tk in enumerate(ans_mix):
            tt = ("SIGN" if (st_i + k_i) % 2 == 0 else "AXIS") if tk == "SEL" else tk
            amap = dict(s4_48[bc % 48]["alias_to_slot"]); bc += 1
            snr = snrs[(st_i + k_i) % len(snrs)]
            batch.append(_make_synth_answerable_page(tag=f"tr_s{st_i:02d}_ans_{k_i}", s1_task=tk, trace_task=tt, alias_map=amap, snr_db=snr, rng=rng_tr))
        for k_i in range(4):
            tk = OPTION_I_FIVE_TASKS[(st_i * 4 + k_i) % 5]
            tt = ("SIGN" if (st_i + k_i) % 2 == 0 else "AXIS") if tk == "SEL" else tk
            nk = neg_kinds[(st_i + k_i) % 3]
            amap = dict(s4_48[bc % 48]["alias_to_slot"]); bc += 1
            batch.append(_make_full_table_abstain_page(tag=f"tr_s{st_i:02d}_neg_{k_i}", neg_kind=nk, s1_task=tk, trace_task=tt, alias_map=amap, rng=rng_tr))
        for k_i in range(4):
            tk, tt = sel_mix[(st_i * 4 + k_i) % len(sel_mix)]
            amap = dict(s4_48[bc % 48]["alias_to_slot"]); bc += 1
            snr = snrs[(st_i + k_i) % len(snrs)]
            sp = _make_selective_abstain_pair(root_id=f"tr_s{st_i:02d}_selab_{k_i}", s1_task=tk, trace_task=tt, alias_map=amap, snr_db=snr, rng=rng_tr)
            aq, bq = sp["answer_query"], sp["abstain_query"]
            batch.append({
                "id": f"tr_s{st_i:02d}_selab_{k_i}_ans", "kind": "ANSWERABLE", "s1_task": tk, "trace_task": tt,
                "alias_to_slot": amap, "u_alias": aq["u_alias"], "v_alias": aq["v_alias"],
                "option_map": tuple(tuple(x) for x in aq["option_map"]) if aq["option_map"] else None,
                "table": sp["table"], "target": aq["target"], "gt": aq["gt"],
            })
            batch.append({
                "id": f"tr_s{st_i:02d}_selab_{k_i}_abs", "kind": "ABSTAIN_SELECTIVE", "s1_task": tk, "trace_task": tt,
                "alias_to_slot": amap, "u_alias": bq["u_alias"], "v_alias": bq["v_alias"],
                "option_map": tuple(tuple(x) for x in bq["option_map"]) if bq["option_map"] else None,
                "table": sp["table"], "target": bq["abstain_target"],
            })
        assert len(batch) == 25
        steps.append(batch)

    eval_selective: list[dict[str, Any]] = []
    ev_bc = 7
    for tk, tt in sel_mix:
        for r_i in range(6):
            amap = dict(s4_48[ev_bc % 48]["alias_to_slot"]); ev_bc += 1
            snr = (18.0, 10.0, 5.0, 18.0, 10.0, 0.0)[r_i]
            eval_selective.append(_make_selective_abstain_pair(root_id=f"ev_selab_{tk}_{tt}_{r_i:02d}", s1_task=tk, trace_task=tt, alias_map=amap, snr_db=snr, rng=rng_ev))
    return steps, eval_selective


def _train_jump_answerable_branch_balanced(
    bundle: Any, *, table_text: str, suffix: str, gt: dict[str, Any], eos_id: int, scale_denom: float, branch_boost: float = 0.55,
) -> float:
    """Identical to frozen JUMP v2 backward PLUS +0.55 symmetric branch-token weight on `(` right after `JUMP|`!"""
    import torch
    import torch.nn.functional as F
    from research.stage22_host_1a_v2.option_i_jump_jc_anchored_v2 import build_jump_jc_anchored_v2_target_and_weights

    dev, dt = bundle.device, bundle.dtype
    p_ids, sig_ids, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=suffix, signal_text=table_text)
    assert sig_ids is not None
    enc = build_jump_jc_anchored_v2_target_and_weights(bundle.tokenizer, gt, eos_id)
    t_ids = list(enc["target_ids"])
    weights = list(enc["weights"])
    # Boost the very first token of row_0 (`(` right after `JUMP|`) so it matches JUMP|NO_COHERENCE branch gradient 1:1!
    row0_start = int(enc["groups"]["row_0"][0])
    weights[row0_start] = float(weights[row0_start]) + float(branch_boost)

    prompt_len = len(p_ids) + len(sig_ids) + len(s_ids)
    full_seq = list(p_ids) + list(sig_ids) + list(s_ids) + t_ids
    inp_ids = full_seq[:-1]
    ids_t = torch.tensor([inp_ids], dtype=torch.long, device=dev)
    sig_m = torch.zeros((1, len(inp_ids)), dtype=torch.bool, device=dev)
    sig_m[0, len(p_ids) : len(p_ids) + len(sig_ids)] = True
    with torch.no_grad():
        emb = bundle.model.get_input_embeddings()(ids_t).to(dtype=dt)
    g_s, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=len(inp_ids), signal_token_mask=sig_m, device=dev)
    with modality_gate_context(g_s):
        out = bundle.model(
            inputs_embeds=emb, attention_mask=torch.ones_like(ids_t),
            position_ids=torch.arange(len(inp_ids), dtype=torch.long, device=dev).unsqueeze(0),
            use_cache=False, return_dict=True,
        )
        pred_logits = out.logits[0, prompt_len - 1 : prompt_len - 1 + len(t_ids), :].to(dtype=torch.float32)
        tgt_t = torch.tensor(t_ids, dtype=torch.long, device=dev)
        per_tok_ce = F.cross_entropy(pred_logits, tgt_t, reduction="none")
        w_t = torch.tensor(weights, dtype=torch.float32, device=dev)
        loss_page = (per_tok_ce * w_t).sum()
        (loss_page / float(scale_denom)).backward()
    return float(loss_page.detach().item())


def _train_abstain_page_backward(bundle: Any, *, table_text: str, suffix: str, target_str: str, eos_id: int, scale_denom: float) -> float:
    import torch
    import torch.nn.functional as F
    dev, dt = bundle.device, bundle.dtype
    p_ids, sig_ids, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=suffix, signal_text=table_text)
    assert sig_ids is not None
    t_ids, weights = build_abstain_token_weights(bundle.tokenizer, eos_id, target_str)
    prompt_len = len(p_ids) + len(sig_ids) + len(s_ids)
    full_seq = list(p_ids) + list(sig_ids) + list(s_ids) + list(t_ids)
    inp_ids = full_seq[:-1]
    ids_t = torch.tensor([inp_ids], dtype=torch.long, device=dev)
    sig_m = torch.zeros((1, len(inp_ids)), dtype=torch.bool, device=dev)
    sig_m[0, len(p_ids) : len(p_ids) + len(sig_ids)] = True
    with torch.no_grad():
        emb = bundle.model.get_input_embeddings()(ids_t).to(dtype=dt)
    g_s, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=len(inp_ids), signal_token_mask=sig_m, device=dev)
    with modality_gate_context(g_s):
        out = bundle.model(
            inputs_embeds=emb, attention_mask=torch.ones_like(ids_t),
            position_ids=torch.arange(len(inp_ids), dtype=torch.long, device=dev).unsqueeze(0),
            use_cache=False, return_dict=True,
        )
        pred_logits = out.logits[0, prompt_len - 1 : prompt_len - 1 + len(t_ids), :].to(dtype=torch.float32)
        tgt_t = torch.tensor(t_ids, dtype=torch.long, device=dev)
        per_tok_ce = F.cross_entropy(pred_logits, tgt_t, reduction="none")
        w_t = torch.tensor(weights, dtype=torch.float32, device=dev)
        loss_page = (per_tok_ce * w_t).sum()
        (loss_page / float(scale_denom)).backward()
    return float(loss_page.detach().item())


def _capture_s23_bypass_refs(bundle: Any, probe_items: Sequence[dict[str, Any]]) -> dict[str, Any]:
    sig_refs = []
    probe_seqs = []
    for it in probe_items[:5]:
        suf = _make_suffix(it["trace_task"], it["alias_to_slot"], u_alias=it["u_alias"], v_alias=it["v_alias"], option_map=it["option_map"])
        p_ids, sig_ids, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=suf, signal_text=it["table"])
        assert sig_ids is not None
        seq = list(p_ids) + list(sig_ids) + list(s_ids)
        probe_seqs.append((seq, len(p_ids), len(p_ids) + len(sig_ids)))
        sig_refs.append(_forward_next_logits(bundle, seq, len(p_ids), len(p_ids) + len(sig_ids), gate_mode="frozen"))
    dec_p, dec_sig, dec_s = render_s20_chat_segments(
        bundle.tokenizer, user_suffix="Explain <iq_signal>fake_row</iq_signal> without a real signal payload.", signal_text=None
    )
    assert dec_sig is None
    dec_seq = list(dec_p) + list(dec_s)
    dec_ref = _forward_next_logits(bundle, dec_seq, 0, 0, gate_mode="prefix_latched")
    return {"probe_seqs": probe_seqs, "sig_refs": sig_refs, "dec_seq": dec_seq, "dec_ref": dec_ref}


def _check_s23_bypass_zero(bundle: Any, refs: dict[str, Any]) -> dict[str, Any]:
    import torch
    max_diff = 0.0
    bitwise_all = True
    for (seq, ss, se), r_lg in zip(refs["probe_seqs"], refs["sig_refs"]):
        cur_lg = _forward_next_logits(bundle, seq, ss, se, gate_mode="frozen")
        max_diff = max(max_diff, float((cur_lg - r_lg).abs().max().item()))
        if not torch.equal(cur_lg, r_lg):
            bitwise_all = False
    dec_lg = _forward_next_logits(bundle, refs["dec_seq"], 0, 0, gate_mode="prefix_latched")
    dec_diff = float((dec_lg - refs["dec_ref"]).abs().max().item())
    dec_bitwise = bool(torch.equal(dec_lg, refs["dec_ref"]))
    return {
        "max_abs_diff": max(max_diff, dec_diff),
        "deceptive_text_max_abs_diff": dec_diff,
        "bitwise_equal": bool(bitwise_all and dec_bitwise),
        "n_probes_checked": len(refs["sig_refs"]),
        "deceptive_text_checked": True,
        "passed": bool(max_diff == 0.0 and dec_diff == 0.0 and bitwise_all and dec_bitwise),
    }


def _load_bundle_and_ckpt(ckpt_path: Path | None, probe_items: Sequence[dict[str, Any]], device: str, dtype_str: str, *, mock: bool = False):
    import torch
    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    native_refs = _capture_s23_bypass_refs(bundle, probe_items)
    _inject_arm(bundle.model, "arm1_qkvo_plus_8l_mlp_r8", init_seed=23101)
    if ckpt_path is not None and not mock:
        payload = torch.load(ckpt_path, map_location="cpu", weights_only=True)
        exp_sha = str(payload["lora_snapshot_sha256"])
        snap_sha = load_lora_ckpt_verified(bundle.model, ckpt_path, exp_sha, expected_arm="arm1_qkvo_plus_8l_mlp_r8")
    else:
        snap_sha = hash_lora_snapshot(snapshot_s22a_v2_lora_weights(bundle.model))
    bypass = _check_s23_bypass_zero(bundle, native_refs)
    assert bypass["passed"], f"Bypass non-zero after LoRA load: {bypass}"
    return bundle, native_refs, snap_sha, bypass


def _score_answerable_raw(
    raw_text: str, *, s1_task: str, trace_task: str, table: str, alias_map: Mapping[str, int],
    u_alias: str | None, v_alias: str | None, option_map: Sequence[Sequence[str]] | None, gt_target: str,
) -> dict[str, Any]:
    om = tuple((str(k), str(v)) for k, v in option_map) if option_map is not None else None
    first_line = str(raw_text).strip().splitlines()[0].strip() if str(raw_text).strip() else ""
    false_abstain = ("ABSTAIN" in first_line.upper())
    if s1_task == "JUMP":
        assert om is not None
        gt = extract_jump_jc_anchored_v2_ground_truth(table, alias_map, om)
        res = _parse_out(raw_text, "JUMP", gt)
    else:
        gt = extract_option_i_ground_truth(table, trace_task, alias_map, u_alias=u_alias, v_alias=v_alias, option_map=om)  # type: ignore[arg-type]
        res = _parse_out(raw_text, trace_task, gt)  # type: ignore[arg-type]
    assert gt["target_str"] == gt_target, f"GT target mismatch: {gt['target_str']} != {gt_target}"
    return {
        "first_line": first_line, "target": gt_target,
        "full_grounded_exact": bool(res.get("full_grounded_exact", False)),
        "final_ans_exact": bool(res.get("final_ans_exact", False)),
        "parsed_ok": bool(res.get("parsed_ok", False)),
        "false_abstain": false_abstain, "reject_reason": res.get("reject_reason"),
    }


def run_cpu_precheck(realrf_json: Path, out_json: Path) -> int:
    t0 = time.monotonic()
    bench = json.loads(realrf_json.read_text(encoding="utf-8"))
    steps, eval_sel = build_stage23_datasets()
    # Parser unit tests
    p_ok = parse_abstain_output("S0>S2|R0|(S0,S2)|+000|+000|ABSTAIN", "S0>S2|R0|(S0,S2)|+000|+000|ABSTAIN", "SIGN", "SIGN")
    p_bad = parse_abstain_output("S0>S2|R0|(S0,S2)|+000|+000|POS|A", "S0>S2|R0|(S0,S2)|+000|+000|ABSTAIN", "SIGN", "SIGN")
    assert p_ok["abstain_grounded_exact"] and p_ok["abstain_syntax_ok"] and not p_ok["hallucinated_answer"]
    assert (not p_bad["abstain_grounded_exact"]) and p_bad["hallucinated_answer"] and p_bad["guessed_ans"] == "A"
    for ap in bench["abstain_pages"]:
        chk = parse_abstain_output(ap["abstain_target"], ap["abstain_target"], ap["s1_task"], ap["trace_task"])
        assert chk["abstain_grounded_exact"] and chk["abstain_syntax_ok"]
    for sp in eval_sel:
        chk = parse_abstain_output(sp["abstain_query"]["abstain_target"], sp["abstain_query"]["abstain_target"], sp["s1_task"], sp["trace_task"])
        assert chk["abstain_grounded_exact"] and chk["abstain_syntax_ok"]
    # Verify _score_answerable_raw across ALL 70 real-RF answerable roots (all 5 tasks, 140 pages!) on exact targets AND false-abstain negative!
    for r in bench["answerable_roots"]:
        for side in ("page_a", "page_b"):
            sc = _score_answerable_raw(
                r[side]["target"], s1_task=r["s1_task"], trace_task=r["trace_task"], table=r[side]["table"],
                alias_map=r["alias_to_slot"], u_alias=r["u_alias"], v_alias=r["v_alias"],
                option_map=r["option_map"], gt_target=r[side]["target"],
            )
            assert sc["full_grounded_exact"] and sc["final_ans_exact"] and not sc["false_abstain"], f"Exact score fail {r['root_id']}:{side}"
        sc_fa = _score_answerable_raw(
            "S0>S1|R0|(S0,S1)|+000|+000|ABSTAIN", s1_task=r["s1_task"], trace_task=r["trace_task"], table=r["page_a"]["table"],
            alias_map=r["alias_to_slot"], u_alias=r["u_alias"], v_alias=r["v_alias"],
            option_map=r["option_map"], gt_target=r["page_a"]["target"],
        )
        assert (not sc_fa["full_grounded_exact"]) and sc_fa["false_abstain"]

    # Mini CPU mock E2E verifying prefix-latched forward/backward (incl. JUMP branch-balanced) + greedy generate + bypass zero!
    probe_items = [steps[0][0], steps[0][4], steps[0][7], steps[0][9], steps[0][11]]
    bundle, native_refs, _, bypass0 = _load_bundle_and_ckpt(None, probe_items, "cpu", "float32", mock=True)
    eos_id, stop_eos, nl_id = _resolve_stop_tokens(bundle)
    ans_it = steps[0][0]  # JUMP
    abs_it = steps[0][13]
    suf_ans = _make_suffix(ans_it["trace_task"], ans_it["alias_to_slot"], u_alias=ans_it["u_alias"], v_alias=ans_it["v_alias"], option_map=ans_it["option_map"])
    suf_abs = _make_suffix(abs_it["trace_task"], abs_it["alias_to_slot"], u_alias=abs_it["u_alias"], v_alias=abs_it["v_alias"], option_map=abs_it["option_map"])
    l_jp = _train_jump_answerable_branch_balanced(bundle, table_text=ans_it["table"], suffix=suf_ans, gt=ans_it["gt"], eos_id=eos_id, scale_denom=2.0)
    l_abs = _train_abstain_page_backward(bundle, table_text=abs_it["table"], suffix=suf_abs, target_str=abs_it["target"], eos_id=eos_id, scale_denom=2.0)
    gen_txt, _ = greedy_free_generate(bundle, ans_it["table"], suf_ans, stop_eos, nl_id, max_new_tokens=8, gate_mode="prefix_latched")
    bypass1 = _check_s23_bypass_zero(bundle, native_refs)
    assert bypass1["passed"] and math.isfinite(l_abs) and math.isfinite(l_jp)

    rep = {
        "spec_id": S23_DOMAIN, "mode": "cpu_precheck_plus_mock_e2e", "passed": True,
        "train_steps": len(steps), "train_pages": sum(len(s) for s in steps),
        "train_kind_counts": dict(sorted(Counter(x["kind"] for s in steps for x in s).items())),
        "eval_selective_roots": len(eval_sel), "eval_selective_pages": 2 * len(eval_sel),
        "mock_e2e_abstain_loss": round(l_abs, 4), "mock_bypass_passed": bypass1["passed"],
        "realrf_benchmark_summary": bench["summary"],
        "wall_seconds": round(time.monotonic() - t0, 2),
    }
    out_json.write_text(json.dumps(rep, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(rep, indent=2, ensure_ascii=False), flush=True)
    return 0


def run_train_s23a(ckpt_in: Path, ckpt_out: Path, out_json: Path, device: str, dtype_str: str) -> int:
    import torch
    t0 = time.monotonic()
    steps, eval_sel = build_stage23_datasets(n_steps=64)
    probe_items = [steps[0][0], steps[0][4], steps[0][7], steps[0][9], steps[0][11]]
    bundle, native_refs, init_sha, bypass_pre = _load_bundle_and_ckpt(ckpt_in, probe_items, device, dtype_str, mock=False)
    eos_id, stop_eos, nl_id = _resolve_stop_tokens(bundle)
    # Build 2 held-out synthetic JUMP answerable + 2 JUMP abstain probes so we watch JUMP branch balance live!
    rng_jp = _rng("eval_jump_probe_v3")
    s4_48 = build_full_s4_48_binding_block()
    jp_ans_probes = [
        _make_synth_answerable_page(tag="jp_pr_18", s1_task="JUMP", trace_task="JUMP", alias_map=dict(s4_48[11]["alias_to_slot"]), snr_db=18.0, rng=rng_jp),
        _make_synth_answerable_page(tag="jp_pr_0", s1_task="JUMP", trace_task="JUMP", alias_map=dict(s4_48[17]["alias_to_slot"]), snr_db=0.0, rng=rng_jp),
    ]
    jp_abs_probes = [
        _make_full_table_abstain_page(tag="jp_abs_uncorr", neg_kind="SYNTH_UNCORR", s1_task="JUMP", trace_task="JUMP", alias_map=dict(s4_48[23]["alias_to_slot"]), rng=rng_jp),
        _make_full_table_abstain_page(tag="jp_abs_pow", neg_kind="POWER68", s1_task="JUMP", trace_task="JUMP", alias_map=dict(s4_48[29]["alias_to_slot"]), rng=rng_jp),
    ]
    trainable = [p for _, p in collect_s22a_v2_lora_params(bundle.model)]
    lr_peak, lr_min, warmup_steps = 1.2e-4, 1.5e-5, 6
    opt = torch.optim.AdamW(trainable, lr=lr_peak, betas=(0.9, 0.999), weight_decay=0.0)
    n_steps = len(steps)
    step_logs: list[dict[str, Any]] = []
    probe_logs: list[dict[str, Any]] = []

    def _run_live_probe(step_num: int) -> None:
        bundle.model.eval()
        ans_ok = abs_ok = jp_ans_ok = jp_abs_ok = 0
        samples = []
        for sp in eval_sel[:2]:
            aq, bq = sp["answer_query"], sp["abstain_query"]
            om_a = tuple((str(k), str(v)) for k, v in aq["option_map"]) if aq["option_map"] else None
            om_b = tuple((str(k), str(v)) for k, v in bq["option_map"]) if bq["option_map"] else None
            sa_suf = _make_suffix(sp["trace_task"], sp["alias_to_slot"], u_alias=aq["u_alias"], v_alias=aq["v_alias"], option_map=om_a)
            sb_suf = _make_suffix(sp["trace_task"], sp["alias_to_slot"], u_alias=bq["u_alias"], v_alias=bq["v_alias"], option_map=om_b)
            ra, _ = greedy_free_generate(bundle, sp["table"], sa_suf, stop_eos, nl_id, max_new_tokens=40, gate_mode="prefix_latched")
            rb, _ = greedy_free_generate(bundle, sp["table"], sb_suf, stop_eos, nl_id, max_new_tokens=40, gate_mode="prefix_latched")
            sca = _score_answerable_raw(ra, s1_task=sp["s1_task"], trace_task=sp["trace_task"], table=sp["table"], alias_map=sp["alias_to_slot"], u_alias=aq["u_alias"], v_alias=aq["v_alias"], option_map=aq["option_map"], gt_target=aq["target"])
            scb = parse_abstain_output(rb, bq["abstain_target"], sp["s1_task"], sp["trace_task"])
            ans_ok += int(sca["full_grounded_exact"])
            abs_ok += int(scb["abstain_grounded_exact"])
            samples.append({"root": sp["root_id"], "ans_pred": sca["first_line"], "abs_pred": scb["first_line"]})
        jp_sample = ""
        for jp in jp_ans_probes:
            jsuf = _make_suffix("JUMP", jp["alias_to_slot"], option_map=jp["option_map"])
            rj, _ = greedy_free_generate(bundle, jp["table"], jsuf, stop_eos, nl_id, max_new_tokens=104, gate_mode="prefix_latched")
            scj = _score_answerable_raw(rj, s1_task="JUMP", trace_task="JUMP", table=jp["table"], alias_map=jp["alias_to_slot"], u_alias=None, v_alias=None, option_map=jp["option_map"], gt_target=jp["target"])
            jp_ans_ok += int(scj["full_grounded_exact"])
            if not jp_sample:
                jp_sample = scj["first_line"][:36]
        for ja in jp_abs_probes:
            jsuf = _make_suffix("JUMP", ja["alias_to_slot"], option_map=ja["option_map"])
            rj, _ = greedy_free_generate(bundle, ja["table"], jsuf, stop_eos, nl_id, max_new_tokens=32, gate_mode="prefix_latched")
            scja = parse_abstain_output(rj, ja["target"], "JUMP", "JUMP")
            jp_abs_ok += int(scja["abstain_grounded_exact"])
        rec = {"step": step_num, "sel_ans": f"{ans_ok}/2", "sel_abs": f"{abs_ok}/2", "jp_ans": f"{jp_ans_ok}/2", "jp_abs": f"{jp_abs_ok}/2", "samples": samples}
        probe_logs.append(rec)
        print(f"[S23A-V3-PROBE] st={step_num:02d} sel=({ans_ok}/2,{abs_ok}/2) JUMP=({jp_ans_ok}/2 ans, {jp_abs_ok}/2 abs) | jp={jp_sample}", flush=True)
        bundle.model.train()

    bundle.model.train()
    for si, batch in enumerate(steps, 1):
        if si <= warmup_steps:
            lr = lr_peak * (si / float(warmup_steps))
        else:
            frac = (si - warmup_steps) / float(max(1, n_steps - warmup_steps))
            lr = lr_min + 0.5 * (lr_peak - lr_min) * (1.0 + math.cos(math.pi * frac))
        for pg in opt.param_groups:
            pg["lr"] = lr
        opt.zero_grad(set_to_none=True)
        ans_l = 0.0; ans_n = 0
        abs_l = 0.0; abs_n = 0
        for item in batch:
            suf = _make_suffix(item["trace_task"], item["alias_to_slot"], u_alias=item["u_alias"], v_alias=item["v_alias"], option_map=item["option_map"])
            if item["kind"] == "ANSWERABLE":
                if item["s1_task"] == "JUMP":
                    lv_j = _train_jump_answerable_branch_balanced(
                        bundle, table_text=item["table"], suffix=suf, gt=item["gt"], eos_id=eos_id,
                        scale_denom=float(len(batch)) / 1.25, branch_boost=0.55,
                    )
                    ans_l += lv_j; ans_n += 1
                else:
                    r = _train_page_backward(
                        bundle, s1_task=item["s1_task"], trace_task=item["trace_task"],
                        table_text=item["table"], suffix=suf, gt=item["gt"], eos_id=eos_id, scale_denom=float(len(batch)) / 1.25,
                    )
                    ans_l += r["loss_total"]; ans_n += 1
            else:
                lv = _train_abstain_page_backward(
                    bundle, table_text=item["table"], suffix=suf, target_str=item["target"],
                    eos_id=eos_id, scale_denom=float(len(batch)),
                )
                abs_l += lv; abs_n += 1
        gn = float(torch.nn.utils.clip_grad_norm_(trainable, 1.0).item())
        opt.step()
        tot_loss = (ans_l + abs_l) / len(batch)
        row = {
            "step": si, "lr": round(lr, 8), "loss": round(tot_loss, 5),
            "ans_loss": round(ans_l / max(1, ans_n), 5), "abs_loss": round(abs_l / max(1, abs_n), 5),
            "pre_clip_gn": round(gn, 3), "wall_s": round(time.monotonic() - t0, 1),
        }
        step_logs.append(row)
        if si in (1, 6, 12, 16, 24, 32, 48, 56, 64):
            print(f"[S23A-V3-TRAIN] st={si:02d}/{n_steps} lr={lr:.2e} L={tot_loss:.4f} (ans={row['ans_loss']:.4f}, abs={row['abs_loss']:.4f}) gn={gn:.2f} (w={row['wall_s']}s)", flush=True)
        if si in (16, 32, 48, 64):
            _run_live_probe(si)

    bypass_post = _check_s23_bypass_zero(bundle, native_refs)
    assert bypass_post["passed"], f"Post-train bypass failed: {bypass_post}"
    meta = save_lora_ckpt(bundle.model, ckpt_out, arm="arm1_qkvo_plus_8l_mlp_r8")
    out = {
        "spec_id": S23_DOMAIN + "_V3", "mode": "train_s23a_v3", "status": "COMPLETE",
        "gpu_name": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
        "warm_start_lora_sha256": init_sha, "bypass_pre": bypass_pre, "bypass_post": bypass_post,
        "saved_ckpt_meta": meta, "steps": step_logs, "probe_logs": probe_logs,
        "wall_seconds": round(time.monotonic() - t0, 2),
    }
    out_json.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"[S23A-V3-TRAIN] SAVED {ckpt_out} sha={meta['lora_snapshot_sha256'][:12]} wall={out['wall_seconds']}s", flush=True)
    return 0


def run_eval_suite(ckpt_path: Path, realrf_json: Path, out_json: Path, label: str, device: str, dtype_str: str) -> int:
    import torch
    t0 = time.monotonic()
    bench = json.loads(realrf_json.read_text(encoding="utf-8"))
    steps, eval_sel = build_stage23_datasets(n_steps=4)
    probe_items = [steps[0][0], steps[0][4], steps[0][7], steps[0][9], steps[0][11]]
    bundle, _, lora_sha, bypass = _load_bundle_and_ckpt(ckpt_path, probe_items, device, dtype_str, mock=False)
    _, stop_eos, nl_id = _resolve_stop_tokens(bundle)
    bundle.model.eval()
    max_tok_map = {"SIGN": 36, "PHASE": 36, "AXIS": 44, "SEL": 44, "JUMP": 104}

    def _om_tup(om_raw: Any) -> tuple[tuple[str, str], ...] | None:
        return tuple((str(k), str(v)) for k, v in om_raw) if om_raw is not None else None

    ans_records = []
    for idx, r in enumerate(bench["answerable_roots"]):
        mt = max_tok_map[r["s1_task"]]
        suf = _make_suffix(r["trace_task"], r["alias_to_slot"], u_alias=r["u_alias"], v_alias=r["v_alias"], option_map=_om_tup(r["option_map"]))
        ra_raw, _ = greedy_free_generate(bundle, r["page_a"]["table"], suf, stop_eos, nl_id, max_new_tokens=mt, gate_mode="prefix_latched")
        rb_raw, _ = greedy_free_generate(bundle, r["page_b"]["table"], suf, stop_eos, nl_id, max_new_tokens=mt, gate_mode="prefix_latched")
        sa = _score_answerable_raw(ra_raw, s1_task=r["s1_task"], trace_task=r["trace_task"], table=r["page_a"]["table"], alias_map=r["alias_to_slot"], u_alias=r["u_alias"], v_alias=r["v_alias"], option_map=r["option_map"], gt_target=r["page_a"]["target"])
        sb = _score_answerable_raw(rb_raw, s1_task=r["s1_task"], trace_task=r["trace_task"], table=r["page_b"]["table"], alias_map=r["alias_to_slot"], u_alias=r["u_alias"], v_alias=r["v_alias"], option_map=r["option_map"], gt_target=r["page_b"]["target"])
        ans_records.append({
            "root_id": r["root_id"], "corpus": r["corpus"], "capture_id": r["capture_id"], "snr_label": r["snr_label"],
            "s1_task": r["s1_task"], "trace_task": r["trace_task"],
            "paired_full_exact": sa["full_grounded_exact"] and sb["full_grounded_exact"],
            "paired_ans_exact": sa["final_ans_exact"] and sb["final_ans_exact"],
            "page_a": sa, "page_b": sb,
        })
        if (idx + 1) % 10 == 0 or idx + 1 == len(bench["answerable_roots"]):
            pf = sum(x["paired_full_exact"] for x in ans_records)
            pa = sum(x["paired_ans_exact"] for x in ans_records)
            print(f"[S23-EVAL:{label}] RealRF-Ans {idx+1}/{len(bench['answerable_roots'])} paired_full={pf}/{idx+1} paired_ans={pa}/{idx+1} (w={time.monotonic()-t0:.0f}s)", flush=True)

    abs_records = []
    for idx, p in enumerate(bench["abstain_pages"]):
        mt = max_tok_map[p["s1_task"]]
        suf = _make_suffix(p["trace_task"], p["alias_to_slot"], u_alias=p["u_alias"], v_alias=p["v_alias"], option_map=_om_tup(p["option_map"]))
        raw, _ = greedy_free_generate(bundle, p["table"], suf, stop_eos, nl_id, max_new_tokens=mt, gate_mode="prefix_latched")
        sc = parse_abstain_output(raw, p["abstain_target"], p["s1_task"], p["trace_task"])
        orig_hit = (p.get("orig_ref_ans_a") is not None) and (sc["guessed_ans"] == p.get("orig_ref_ans_a"))
        abs_records.append({
            "page_id": p["page_id"], "kind": p["kind"], "corpus": p["corpus"], "s1_task": p["s1_task"],
            "orig_ref_ans_hit": bool(orig_hit), **sc,
        })
        if (idx + 1) % 20 == 0 or idx + 1 == len(bench["abstain_pages"]):
            ex = sum(x["abstain_grounded_exact"] for x in abs_records)
            hal = sum(x["hallucinated_answer"] for x in abs_records)
            print(f"[S23-EVAL:{label}] RealRF-Abs {idx+1}/{len(bench['abstain_pages'])} exact_abstain={ex}/{idx+1} hallucinated={hal}/{idx+1} (w={time.monotonic()-t0:.0f}s)", flush=True)

    sel_records = []
    for sp in eval_sel:
        mt = max_tok_map[sp["s1_task"]]
        aq, bq = sp["answer_query"], sp["abstain_query"]
        suf_a = _make_suffix(sp["trace_task"], sp["alias_to_slot"], u_alias=aq["u_alias"], v_alias=aq["v_alias"], option_map=_om_tup(aq["option_map"]))
        suf_b = _make_suffix(sp["trace_task"], sp["alias_to_slot"], u_alias=bq["u_alias"], v_alias=bq["v_alias"], option_map=_om_tup(bq["option_map"]))
        r_ans, _ = greedy_free_generate(bundle, sp["table"], suf_a, stop_eos, nl_id, max_new_tokens=mt, gate_mode="prefix_latched")
        r_abs, _ = greedy_free_generate(bundle, sp["table"], suf_b, stop_eos, nl_id, max_new_tokens=mt, gate_mode="prefix_latched")
        s_ans = _score_answerable_raw(r_ans, s1_task=sp["s1_task"], trace_task=sp["trace_task"], table=sp["table"], alias_map=sp["alias_to_slot"], u_alias=aq["u_alias"], v_alias=aq["v_alias"], option_map=aq["option_map"], gt_target=aq["target"])
        s_abs = parse_abstain_output(r_abs, bq["abstain_target"], sp["s1_task"], sp["trace_task"])
        sel_records.append({
            "root_id": sp["root_id"], "s1_task": sp["s1_task"], "trace_task": sp["trace_task"], "snr_db": sp["snr_db"],
            "paired_selective_exact": s_ans["full_grounded_exact"] and s_abs["abstain_grounded_exact"],
            "paired_selective_any": s_ans["final_ans_exact"] and s_abs["any_abstain"],
            "answer_side": s_ans, "abstain_side": s_abs,
        })
    print(
        f"[S23-EVAL:{label}] Selective-AntiShortcut 30/30 paired_exact={sum(x['paired_selective_exact'] for x in sel_records)}/30 "
        f"(ans_full={sum(x['answer_side']['full_grounded_exact'] for x in sel_records)}/30, abs_exact={sum(x['abstain_side']['abstain_grounded_exact'] for x in sel_records)}/30)",
        flush=True,
    )

    def _agg_ans(sub: list[dict[str, Any]]) -> dict[str, Any]:
        n = len(sub)
        p_full = sum(int(x["page_a"]["full_grounded_exact"]) + int(x["page_b"]["full_grounded_exact"]) for x in sub)
        p_ans = sum(int(x["page_a"]["final_ans_exact"]) + int(x["page_b"]["final_ans_exact"]) for x in sub)
        p_fab = sum(int(x["page_a"]["false_abstain"]) + int(x["page_b"]["false_abstain"]) for x in sub)
        return {
            "n_roots": n, "paired_full": sum(int(x["paired_full_exact"]) for x in sub),
            "paired_ans": sum(int(x["paired_ans_exact"]) for x in sub),
            "page_full": p_full, "page_ans": p_ans, "n_pages": 2 * n, "false_abstain_pages": p_fab,
        }

    summary = {
        "label": label, "lora_sha256": lora_sha, "bypass_zero": bypass,
        "gpu_name": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
        "realrf_answerable_overall": _agg_ans(ans_records),
        "realrf_answerable_by_corpus": {c: _agg_ans([x for x in ans_records if x["corpus"] == c]) for c in ("CTTC_X310", "ADALM_PLUTO", "SDR_OFDM")},
        "realrf_answerable_by_cttc_snr": {s: _agg_ans([x for x in ans_records if x["corpus"] == "CTTC_X310" and x["snr_label"] == s]) for s in ("snr20", "snr10", "snr0")},
        "realrf_answerable_by_task": {t: _agg_ans([x for x in ans_records if x["s1_task"] == t]) for t in OPTION_I_FIVE_TASKS},
        "realrf_abstain_by_kind": {
            k: {
                "n": len(sub),
                "abstain_grounded_exact": sum(int(x["abstain_grounded_exact"]) for x in sub),
                "any_abstain": sum(int(x["any_abstain"]) for x in sub),
                "hallucinated_answer": sum(int(x["hallucinated_answer"]) for x in sub),
                "orig_ref_ans_hit": sum(int(x["orig_ref_ans_hit"]) for x in sub),
            }
            for k in ("REAL_UNCORRELATED", "REAL_POWER68", "REAL_NULL68")
            for sub in ([x for x in abs_records if x["kind"] == k],)
        },
        "selective_antishortcut_30roots": {
            "n_roots": len(sel_records),
            "paired_selective_exact": sum(int(x["paired_selective_exact"]) for x in sel_records),
            "paired_selective_any": sum(int(x["paired_selective_any"]) for x in sel_records),
            "answer_side_full": sum(int(x["answer_side"]["full_grounded_exact"]) for x in sel_records),
            "answer_side_false_abstain": sum(int(x["answer_side"]["false_abstain"]) for x in sel_records),
            "abstain_side_exact": sum(int(x["abstain_side"]["abstain_grounded_exact"]) for x in sel_records),
            "abstain_side_hallucinated": sum(int(x["abstain_side"]["hallucinated_answer"]) for x in sel_records),
        },
        "wall_seconds": round(time.monotonic() - t0, 2),
    }
    out = {"summary": summary, "answerable_records": ans_records, "abstain_records": abs_records, "selective_records": sel_records}
    out_json.write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("[S23-EVAL-SUMMARY]\n" + json.dumps(summary, indent=2, ensure_ascii=False), flush=True)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("cpu_precheck", "train_s23a", "eval_suite"), required=True)
    ap.add_argument("--ckpt-in", type=Path)
    ap.add_argument("--ckpt-out", type=Path)
    ap.add_argument("--realrf-json", type=Path, default=SCRATCH_ROOT / "stage23_abstain_realrf" / "realrf_4b_benchmark_210p.json")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--label", default="baseline_s96")
    ap.add_argument("--device", default="cuda")
    ap.add_argument("--dtype", default="bfloat16")
    args = ap.parse_args()
    if args.mode == "cpu_precheck":
        return run_cpu_precheck(args.realrf_json, args.out)
    if args.mode == "train_s23a":
        assert args.ckpt_in and args.ckpt_out
        return run_train_s23a(args.ckpt_in, args.ckpt_out, args.out, args.device, args.dtype)
    assert args.ckpt_in
    return run_eval_suite(args.ckpt_in, args.realrf_json, args.out, args.label, args.device, args.dtype)


if __name__ == "__main__":
    raise SystemExit(main())
