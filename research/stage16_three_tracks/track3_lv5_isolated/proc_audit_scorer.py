"""Process 4 (Offline Causal & Statistical Auditor) OS-isolated CLI worker for LV5 Track 3."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage15_track_ca.track_c.lv5_rf_budget_bridge import _truth_answers_for_h  # noqa: E402
from research.stage16_three_tracks.track3_lv5_isolated.ipc_contracts import (  # noqa: E402
    ARM_SPECS,
    AUDIT_FAIL_BAD_FRAME,
    AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
    AUDIT_FAIL_OUT_OF_ORDER_ACK,
    AUDIT_FAIL_RETRIGGER_VIOLATION,
    AckRecord,
    AuditViolationError,
    DecisionPacket,
    SealReceiptRecord,
    read_jsonl,
    validate_ack_chain,
    verify_crc32,
)


def audit_and_score(
    *,
    truth_dir: Path,
    seal_dir: Path,
    archive_dir: Path,
    arms_root_dir: Path,
    arms: list[str],
    out_report_path: Path | None = None,
    raise_on_bad_frame: bool = True,
) -> dict[str, Any]:
    """Audit ACK chains, buffer lineage, and score paired arms on identical mother roots."""
    truth_rows = read_jsonl(truth_dir / "truth_ledger.jsonl")
    n_roots = len(truth_rows)
    if n_roots == 0:
        raise ValueError("truth_ledger.jsonl is empty")

    truth_by_root: dict[int, dict[str, Any]] = {int(r["root_id"]): r for r in truth_rows}

    seal_receipts_raw = read_jsonl(seal_dir / "seal_receipts.jsonl")
    receipts_by_key: dict[tuple[int, str], SealReceiptRecord] = {}
    for row in seal_receipts_raw:
        rec = SealReceiptRecord.from_dict(row)
        receipts_by_key[(rec.root_id, rec.arm)] = rec

    cap1_archive_raw = read_jsonl(archive_dir / "cap1_iq_archive.jsonl")
    cap1_by_root: dict[int, dict[str, Any]] = {}
    for row in cap1_archive_raw:
        verify_crc32(row, context="cap1_iq_archive")
        cap1_by_root[int(row["root_id"])] = row

    cap2_archive_path = archive_dir / "cap2_iq_archive.jsonl"
    cap2_by_root: dict[int, dict[str, Any]] = {}
    if cap2_archive_path.exists():
        for row in read_jsonl(cap2_archive_path):
            verify_crc32(row, context="cap2_iq_archive")
            cap2_by_root[int(row["root_id"])] = row

    arm_results: dict[str, dict[str, Any]] = {}
    per_root_joint_by_arm: dict[str, list[int]] = {}
    bad_frame_events: list[dict[str, Any]] = []

    for arm in arms:
        if arm not in ARM_SPECS:
            raise ValueError(f"Unknown arm: {arm}")
        spec = ARM_SPECS[arm]
        arm_dir = arms_root_dir / arm

        ack_rows = read_jsonl(arm_dir / "ack_out.jsonl")
        acks_by_root: dict[int, list[AckRecord]] = {}
        for row in ack_rows:
            ack = AckRecord.from_dict(row)
            if ack.arm != arm:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"ACK arm mismatch in {arm}: got {ack.arm}",
                )
            acks_by_root.setdefault(ack.root_id, []).append(ack)

        dec_rows = read_jsonl(arm_dir / "decision_packets.jsonl")
        decs_by_root: dict[int, DecisionPacket] = {}
        for row in dec_rows:
            try:
                pkt = DecisionPacket.from_dict(row)
            except AuditViolationError as exc:
                if exc.code == AUDIT_FAIL_BAD_FRAME and not raise_on_bad_frame:
                    bad_frame_events.append({"arm": arm, "root_id": row.get("root_id", -1), "reason": exc.detail})
                    continue
                raise
            if pkt.arm != arm:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"DecisionPacket arm mismatch in {arm}: got {pkt.arm}",
                )
            if pkt.root_id in decs_by_root:
                raise AuditViolationError(
                    AUDIT_FAIL_RETRIGGER_VIOLATION,
                    f"Duplicate DecisionPacket for root={pkt.root_id}, arm={arm}",
                )
            decs_by_root[pkt.root_id] = pkt

        joint_hits = 0
        marginal_hits = 0
        coord_a_hits = 0
        bad_frames_arm = 0
        per_root_joint: list[int] = []

        for rid in range(n_roots):
            t_row = truth_by_root[rid]
            t_ans = tuple(int(x) for x in t_row["truth_answers"])
            a_true = int(t_row["a"])

            root_acks = acks_by_root.get(rid, [])
            ack_summary = validate_ack_chain(root_acks, arm=arm, rereads=spec.rereads)

            receipt = receipts_by_key.get((rid, arm))
            if receipt is None:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"Missing seal receipt for root={rid}, arm={arm}",
                )
            if receipt.max_bits != spec.max_bits:
                raise AuditViolationError(
                    AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                    f"Bit budget exceeded on root={rid}, arm={arm}: max_bits={receipt.max_bits}",
                )
            if receipt.cap1_buffer_digest != t_row["cap1_buffer_digest"]:
                raise AuditViolationError(
                    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
                    f"cap1_buffer_digest mismatch on root={rid}, arm={arm}",
                )

            pkt = decs_by_root.get(rid)
            if pkt is None or not pkt.frame_ok:
                bad_frames_arm += 1
                bad_frame_events.append(
                    {"arm": arm, "root_id": rid, "reason": "dropped_or_bad_frame"}
                )
                if raise_on_bad_frame:
                    raise AuditViolationError(
                        AUDIT_FAIL_BAD_FRAME,
                        f"Dropped or corrupted frame on root={rid}, arm={arm}",
                    )
                per_root_joint.append(0)
                continue

            if pkt.seal_sha256 != receipt.seal_sha256:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"Decision seal_sha256 mismatch on root={rid}, arm={arm}",
                )
            if pkt.read_count != spec.rereads:
                raise AuditViolationError(
                    AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                    f"read_count mismatch on root={rid}, arm={arm}: expected={spec.rereads}, got={pkt.read_count}",
                )

            if spec.rereads == 1:
                if not pkt.phase2_buffer_digest or pkt.phase2_buffer_digest == t_row["cap1_buffer_digest"]:
                    raise AuditViolationError(
                        AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
                        f"Phase-2 buffer lineage smuggle on root={rid}, arm={arm}",
                    )
                if pkt.phase2_buffer_digest != t_row["cap2_buffer_digest"]:
                    raise AuditViolationError(
                        AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
                        f"Phase-2 buffer digest mismatch against truth cap2 on root={rid}, arm={arm}",
                    )
                if ack_summary["adc2_buffer_digest"] != pkt.phase2_buffer_digest:
                    raise AuditViolationError(
                        AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
                        f"ACK adc2_buffer_digest mismatch on root={rid}, arm={arm}",
                    )

            eq = sum(int(p == t) for p, t in zip(pkt.pred_answers, t_ans))
            marginal_hits += eq
            is_joint = int(eq == 4)
            joint_hits += is_joint
            coord_a_hits += int(pkt.coord_a_est == a_true)
            per_root_joint.append(is_joint)

        per_root_joint_by_arm[arm] = per_root_joint
        arm_results[arm] = {
            "strict_bit_compliant": spec.strict_bit_compliant,
            "quarantined": spec.quarantined,
            "max_bits": spec.max_bits,
            "fresh_acquisitions": spec.rereads,
            "n_started_roots": n_roots,
            "bad_frames": bad_frames_arm,
            "joint_hits": joint_hits,
            "marginal_hits": marginal_hits,
            "J_emp": joint_hits / float(n_roots),
            "M_emp": marginal_hits / (4.0 * n_roots),
            "coord_a_acc": coord_a_hits / float(n_roots),
            "per_root_joint": per_root_joint,
        }

    # Quarantined negative-control & soft-archive reference arms (explicitly isolated from strict arms)
    quarantined_arms: dict[str, dict[str, Any]] = {}
    if len(cap1_by_root) == n_roots:
        replay_joint = 0
        replay_marg = 0
        replay_a = 0
        mrc_joint = 0
        mrc_marg = 0
        mrc_a = 0
        for rid in range(n_roots):
            t_row = truth_by_root[rid]
            t_ans = tuple(int(x) for x in t_row["truth_answers"])
            a_true = int(t_row["a"])
            y_rf = cap1_by_root[rid]["y_rf"]
            ya = int(float(y_rf[0]) >= 0.0)
            yb = int(float(y_rf[1]) >= 0.0)
            ys = int(float(y_rf[2]) >= 0.0)

            # sealed_old_recording_replay: zero fresh reads; replaying Capture 1 gives no new coordinate
            pred_replay = _truth_answers_for_h(ya, 0, ys)
            eq_r = sum(int(p == t) for p, t in zip(pred_replay, t_ans))
            replay_marg += eq_r
            replay_joint += int(eq_r == 4)
            replay_a += int(ya == a_true)

            # external_soft_archive_mrc: quarantined continuous float combining y_rf[0] + x_rf[0]
            if rid in cap2_by_root:
                x_rf = cap2_by_root[rid]["x_rf"]
                a_mrc = int((float(y_rf[0]) + float(x_rf[0])) >= 0.0)
            else:
                a_mrc = ya
            pred_mrc = _truth_answers_for_h(a_mrc, yb, ys)
            eq_m = sum(int(p == t) for p, t in zip(pred_mrc, t_ans))
            mrc_marg += eq_m
            mrc_joint += int(eq_m == 4)
            mrc_a += int(a_mrc == a_true)

        quarantined_arms["sealed_old_recording_replay"] = {
            "strict_bit_compliant": True,
            "quarantined": True,
            "fresh_acquisitions": 0,
            "n_started_roots": n_roots,
            "J_emp": replay_joint / float(n_roots),
            "M_emp": replay_marg / (4.0 * n_roots),
            "coord_a_acc": replay_a / float(n_roots),
        }
        quarantined_arms["external_soft_archive_mrc"] = {
            "strict_bit_compliant": False,
            "quarantined": True,
            "effective_retained_bits": "unquantized_float_soft_archive",
            "fresh_acquisitions": 1 if cap2_by_root else 0,
            "n_started_roots": n_roots,
            "J_emp": mrc_joint / float(n_roots),
            "M_emp": mrc_marg / (4.0 * n_roots),
            "coord_a_acc": mrc_a / float(n_roots),
        }

    # Empirical joint conditional error law over (a, b, s) from truth + archive
    empirical_law: dict[str, Any] = {}
    if len(cap1_by_root) == n_roots:
        err_old = [[0, 0, 0] for _ in range(n_roots)]
        err_late_s = [0] * n_roots
        a_and_b_correct = 0
        old_s_err_given_ab = 0
        late_s_err_given_ab = 0
        for rid in range(n_roots):
            t_row = truth_by_root[rid]
            y_rf = cap1_by_root[rid]["y_rf"]
            ya, yb, ys = (int(float(v) >= 0.0) for v in y_rf)
            ea = int(ya != int(t_row["a"]))
            eb = int(yb != int(t_row["b"]))
            es = int(ys != int(t_row["s"]))
            err_old[rid] = [ea, eb, es]
            if rid in cap2_by_root:
                xs = int(float(cap2_by_root[rid]["x_rf"][2]) >= 0.0)
                es_late = int(xs != int(t_row["s"]))
            else:
                es_late = es
            err_late_s[rid] = es_late
            if ea == 0 and eb == 0:
                a_and_b_correct += 1
                old_s_err_given_ab += es
                late_s_err_given_ab += es_late

        p_A = a_and_b_correct / float(n_roots)
        p_old_s_err_given_A = (old_s_err_given_ab / float(a_and_b_correct)) if a_and_b_correct > 0 else 0.0
        p_late_s_err_given_A = (late_s_err_given_ab / float(a_and_b_correct)) if a_and_b_correct > 0 else 0.0
        empirical_delta = p_A * (p_old_s_err_given_A - p_late_s_err_given_A)

        empirical_law = {
            "p_old_emp": [sum(r[c] for r in err_old) / float(n_roots) for c in range(3)],
            "q_late_s_emp": sum(err_late_s) / float(n_roots),
            "P_A_ab_both_correct": p_A,
            "P_old_s_err_given_A": p_old_s_err_given_A,
            "P_late_s_err_given_A": p_late_s_err_given_A,
            "empirical_Delta_2bp1_minus_3b": empirical_delta,
        }

    report = {
        "status": "AUDIT_PASS" if not bad_frame_events else AUDIT_FAIL_BAD_FRAME,
        "n_started_roots": n_roots,
        "arms": arm_results,
        "quarantined_arms": quarantined_arms,
        "empirical_error_law": empirical_law,
        "bad_frame_events": bad_frame_events,
        "all_ack_chains_verified": not bad_frame_events,
    }

    if out_report_path is not None:
        out_report_path.parent.mkdir(parents=True, exist_ok=True)
        out_report_path.write_text(
            json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--truth-dir", type=Path, required=True)
    parser.add_argument("--seal-dir", type=Path, required=True)
    parser.add_argument("--archive-dir", type=Path, required=True)
    parser.add_argument("--arms-root-dir", type=Path, required=True)
    parser.add_argument("--arms", type=str, default="strict_2b_R0,strict_2b_plus_1_fresh,strict_3b_R0")
    parser.add_argument("--out-report", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        res = audit_and_score(
            truth_dir=args.truth_dir,
            seal_dir=args.seal_dir,
            archive_dir=args.archive_dir,
            arms_root_dir=args.arms_root_dir,
            arms=[a.strip() for a in args.arms.split(",") if a.strip()],
            out_report_path=args.out_report,
            raise_on_bad_frame=True,
        )
        summary = {k: v for k, v in res.items() if k != "arms"}
        summary["arm_summary"] = {
            arm: {k: v for k, v in vals.items() if k != "per_root_joint"}
            for arm, vals in res["arms"].items()
        }
        print(json.dumps(summary, sort_keys=True, allow_nan=False))
        return 0
    except AuditViolationError as exc:
        print(json.dumps({"status": "AUDIT_VIOLATION", "code": exc.code, "detail": exc.detail}, sort_keys=True))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
