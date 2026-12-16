"""Process 1 (TX & Truth Authority) OS-isolated CLI worker for LV5 Track 3."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage15_track_ca.track_c.lv5_rf_budget_bridge import _truth_answers_for_h  # noqa: E402
from research.stage16_three_tracks.track3_lv5_isolated.ipc_contracts import (  # noqa: E402
    ARM_SPECS,
    AUDIT_FAIL_OUT_OF_ORDER_ACK,
    AUDIT_FAIL_RETRIGGER_VIOLATION,
    GENESIS_ACK_SHA256,
    AckRecord,
    AuditViolationError,
    MonotonicTimebase,
    Phase2ReadPacket,
    SealReceiptRecord,
    compute_buffer_digest,
    compute_crc32,
    read_jsonl,
    sha256_json,
    validate_ack_chain,
    write_jsonl,
)
from research.stage16_three_tracks.track3_lv5_isolated.sdr_driver import (  # noqa: E402
    SimulatedCoaxSDRDriver,
    _sigma_for_bpsk_ber,
)


def run_phase1(
    *,
    n_roots: int,
    p_old: float,
    q_late: float,
    seed: int,
    arms: list[str],
    cross_carrier_corr: float,
    temporal_corr: float,
    session_drift_sigma_scale: float,
    truth_dir: Path,
    phase1_dir: Path,
    base_time_ns: int | None = None,
) -> dict[str, Any]:
    """Generate H=(a,b,s) and Phase-1 baseband capture; emit cap1_iq and cap1_done ACKs."""
    for arm in arms:
        if arm not in ARM_SPECS:
            raise ValueError(f"Unknown arm: {arm}")

    truth_dir.mkdir(parents=True, exist_ok=True)
    phase1_dir.mkdir(parents=True, exist_ok=True)

    driver = SimulatedCoaxSDRDriver(
        p_old=p_old,
        q_late=q_late,
        cross_carrier_corr=cross_carrier_corr,
        temporal_corr=temporal_corr,
        session_drift_sigma_scale=session_drift_sigma_scale,
        seed=seed,
    )
    tb = MonotonicTimebase(base_time_ns)

    rng = np.random.default_rng(int(seed))
    h = rng.integers(0, 2, size=(n_roots, 3))
    tx = 2.0 * h - 1.0
    sigma_old = _sigma_for_bpsk_ber(p_old)
    if session_drift_sigma_scale > 0.0:
        idx = np.linspace(-1.0, 1.0, n_roots, dtype=np.float64)[:, None]
        drift = 1.0 + session_drift_sigma_scale * idx
    else:
        drift = np.ones((n_roots, 1), dtype=np.float64)

    raw_old = rng.standard_normal((n_roots, 3))
    if cross_carrier_corr > 0.0:
        common = rng.standard_normal((n_roots, 1))
        n_old = (cross_carrier_corr ** 0.5) * common + ((1.0 - cross_carrier_corr) ** 0.5) * raw_old
    else:
        n_old = raw_old
    y_rf = tx + (sigma_old * drift) * n_old

    truth_rows: list[dict[str, Any]] = []
    private_rows: list[dict[str, Any]] = []
    cap1_rows: list[dict[str, Any]] = []
    ack_rows: list[dict[str, Any]] = []

    for i in range(n_roots):
        a_t, b_t, s_t = int(h[i, 0]), int(h[i, 1]), int(h[i, 2])
        samples = [float(y_rf[i, 0]), float(y_rf[i, 1]), float(y_rf[i, 2])]
        cap1_digest = compute_buffer_digest("cap1", i, samples)
        t_cap = tb.tick()
        cap1_body = {
            "root_id": i,
            "y_rf": samples,
            "buffer_digest": cap1_digest,
            "timebase_ns": t_cap,
            "frame_ok": True,
        }
        cap1_body["crc32"] = compute_crc32(cap1_body)
        cap1_rows.append(cap1_body)

        truth_rows.append(
            {
                "root_id": i,
                "a": a_t,
                "b": b_t,
                "s": s_t,
                "truth_answers": list(_truth_answers_for_h(a_t, b_t, s_t)),
                "cap1_buffer_digest": cap1_digest,
                "cap2_buffer_digest": "",
                "p_old": float(p_old),
                "q_late": float(q_late),
            }
        )
        private_rows.append(
            {
                "root_id": i,
                "a": a_t,
                "b": b_t,
                "s": s_t,
                "n_old": [float(n_old[i, 0]), float(n_old[i, 1]), float(n_old[i, 2])],
                "drift": float(drift[i, 0]),
                "cap1_buffer_digest": cap1_digest,
            }
        )

        for arm in arms:
            t_ack = tb.tick()
            ack = AckRecord.create(
                root_id=i,
                arm=arm,
                event="cap1_done",
                seq_no=1,
                timebase_ns=t_ack,
                state_sha256=cap1_digest,
                prev_ack_sha256=GENESIS_ACK_SHA256,
                buffer_digest=cap1_digest,
            )
            ack_rows.append(ack.to_dict())

    driver.close()
    write_jsonl(truth_dir / "truth_ledger.jsonl", truth_rows)
    write_jsonl(truth_dir / "tx_private_state.jsonl", private_rows)
    # Persist RNG state deterministically via seed+1 for Phase 2 so Phase 2 is strictly post-seal
    meta = {
        "n_roots": int(n_roots),
        "p_old": float(p_old),
        "q_late": float(q_late),
        "phase2_seed": int(seed) + 1000003,
        "temporal_corr": float(temporal_corr),
        "cross_carrier_corr": float(cross_carrier_corr),
        "arms": list(arms),
        "last_timebase_ns": tb.last_ns,
    }
    (truth_dir / "tx_meta.json").write_text(
        json.dumps(meta, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    write_jsonl(phase1_dir / "cap1_iq.jsonl", cap1_rows)
    write_jsonl(phase1_dir / "cap1_ack.jsonl", ack_rows)
    return {"status": "PHASE1_TX_OK", "n_roots": n_roots, "last_timebase_ns": tb.last_ns}


def run_phase2(
    *,
    truth_dir: Path,
    seal_dir: Path,
    archive_dir: Path,
    arms_root_dir: Path,
) -> dict[str, Any]:
    """Verify seal_ack, execute fresh Phase-2 TX/RX, archive raw cap2_iq, and emit hard-bit packets."""
    meta = json.loads((truth_dir / "tx_meta.json").read_text(encoding="utf-8"))
    n_roots = int(meta["n_roots"])
    q_late = float(meta["q_late"])
    temporal_corr = float(meta["temporal_corr"])
    arms: list[str] = list(meta["arms"])

    private_rows = read_jsonl(truth_dir / "tx_private_state.jsonl")
    truth_rows = read_jsonl(truth_dir / "truth_ledger.jsonl")
    seal_acks_raw = read_jsonl(seal_dir / "seal_ack.jsonl")
    seal_receipts_raw = read_jsonl(seal_dir / "seal_receipts.jsonl")

    # Group ACK records by (root_id, arm) and verify cap1_done -> seal_ack BEFORE Phase-2 TX
    ack_by_key: dict[tuple[int, str], list[AckRecord]] = {}
    for row in seal_acks_raw:
        rec = AckRecord.from_dict(row)
        ack_by_key.setdefault((rec.root_id, rec.arm), []).append(rec)

    receipt_by_key: dict[tuple[int, str], SealReceiptRecord] = {}
    for row in seal_receipts_raw:
        rec = SealReceiptRecord.from_dict(row)
        receipt_by_key[(rec.root_id, rec.arm)] = rec

    max_ack_ns = int(meta["last_timebase_ns"])
    for key, recs in ack_by_key.items():
        for r in recs:
            max_ack_ns = max(max_ack_ns, r.timebase_ns)
    tb = MonotonicTimebase(max_ack_ns)

    r1_arms = [a for a in arms if ARM_SPECS[a].rereads == 1]
    for arm in r1_arms:
        for i in range(n_roots):
            recs = ack_by_key.get((i, arm), [])
            events = [r.event for r in recs]
            if events != ["cap1_done", "seal_ack"]:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"Phase-2 blocked: missing/invalid seal_ack before tx2_trigger for root={i}, arm={arm}, events={events}",
                )
            if (i, arm) not in receipt_by_key:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"Phase-2 blocked: missing SealReceiptRecord for root={i}, arm={arm}",
                )

    # Strictly post-seal Phase-2 acquisition
    rng = np.random.default_rng(int(meta["phase2_seed"]))
    sigma_late = _sigma_for_bpsk_ber(q_late)
    raw_late = rng.standard_normal((n_roots, 3))

    cap2_archive_rows: list[dict[str, Any]] = []
    per_arm_packets: dict[str, list[dict[str, Any]]] = {a: [] for a in r1_arms}

    for i in range(n_roots):
        priv = private_rows[i]
        bits = np.array([priv["a"], priv["b"], priv["s"]], dtype=np.float64)
        tx = 2.0 * bits - 1.0
        n_old = np.array(priv["n_old"], dtype=np.float64)
        drift = float(priv["drift"])
        if temporal_corr != 0.0:
            n_late = temporal_corr * n_old + ((max(0.0, 1.0 - temporal_corr ** 2)) ** 0.5) * raw_late[i]
        else:
            n_late = raw_late[i]
        x_rf = tx + (sigma_late * drift) * n_late
        x_samples = [float(x_rf[0]), float(x_rf[1]), float(x_rf[2])]
        cap2_digest = compute_buffer_digest("cap2", i, x_samples)
        truth_rows[i]["cap2_buffer_digest"] = cap2_digest

        t_cap2 = tb.tick()
        archive_body = {
            "root_id": i,
            "x_rf": x_samples,
            "buffer_digest": cap2_digest,
            "cap1_buffer_digest": priv["cap1_buffer_digest"],
            "timebase_ns": t_cap2,
        }
        archive_body["crc32"] = compute_crc32(archive_body)
        cap2_archive_rows.append(archive_body)

        for arm in r1_arms:
            spec = ARM_SPECS[arm]
            coord = int(spec.phase2_coord)  # type: ignore[arg-type]
            hard_bit = int(x_rf[coord] >= 0.0)
            receipt = receipt_by_key[(i, arm)]
            recs = ack_by_key[(i, arm)]
            prev_ack = recs[-1]

            t_trig = tb.tick()
            trig_ack = AckRecord.create(
                root_id=i,
                arm=arm,
                event="tx2_trigger",
                seq_no=prev_ack.seq_no + 1,
                timebase_ns=t_trig,
                state_sha256=receipt.seal_sha256,
                prev_ack_sha256=prev_ack.ack_sha256(),
                buffer_digest=receipt.cap1_buffer_digest,
            )
            t_adc2 = tb.tick()
            pkt = Phase2ReadPacket.create(
                root_id=i,
                arm=arm,
                coord=coord,
                hard_bit=hard_bit,
                read_count=1,
                buffer_digest=cap2_digest,
                seal_sha256=receipt.seal_sha256,
                timebase_ns=t_adc2,
                frame_ok=True,
            )
            pkt_sha = sha256_json(pkt.to_dict())
            adc2_ack = AckRecord.create(
                root_id=i,
                arm=arm,
                event="adc2_receipt",
                seq_no=trig_ack.seq_no + 1,
                timebase_ns=t_adc2,
                state_sha256=pkt_sha,
                prev_ack_sha256=trig_ack.ack_sha256(),
                buffer_digest=cap2_digest,
            )
            recs.extend([trig_ack, adc2_ack])
            per_arm_packets[arm].append(pkt.to_dict())

    archive_dir.mkdir(parents=True, exist_ok=True)
    write_jsonl(archive_dir / "cap2_iq_archive.jsonl", cap2_archive_rows)
    write_jsonl(truth_dir / "truth_ledger.jsonl", truth_rows)

    # Deliver strictly scoped per-arm inputs into arms/<arm>/
    for arm in arms:
        arm_dir = arms_root_dir / arm
        arm_dir.mkdir(parents=True, exist_ok=True)
        arm_receipts = [receipt_by_key[(i, arm)].to_dict() for i in range(n_roots)]
        arm_acks = [r.to_dict() for i in range(n_roots) for r in ack_by_key[(i, arm)]]
        write_jsonl(arm_dir / "seal_receipts.jsonl", arm_receipts)
        write_jsonl(arm_dir / "ack_in.jsonl", arm_acks)
        if arm in per_arm_packets:
            write_jsonl(arm_dir / "phase2_packets.jsonl", per_arm_packets[arm])

    return {
        "status": "PHASE2_TX_OK",
        "n_roots": n_roots,
        "r1_arms": r1_arms,
        "last_timebase_ns": tb.last_ns,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="phase", required=True)

    p1 = sub.add_parser("phase1")
    p1.add_argument("--n-roots", type=int, required=True)
    p1.add_argument("--p-old", type=float, default=0.10)
    p1.add_argument("--q-late", type=float, default=0.10)
    p1.add_argument("--seed", type=int, default=16301)
    p1.add_argument("--arms", type=str, default="strict_2b_R0,strict_2b_plus_1_fresh,strict_3b_R0")
    p1.add_argument("--cross-carrier-corr", type=float, default=0.0)
    p1.add_argument("--temporal-corr", type=float, default=0.0)
    p1.add_argument("--session-drift-sigma-scale", type=float, default=0.0)
    p1.add_argument("--truth-dir", type=Path, required=True)
    p1.add_argument("--phase1-dir", type=Path, required=True)

    p2 = sub.add_parser("phase2")
    p2.add_argument("--truth-dir", type=Path, required=True)
    p2.add_argument("--seal-dir", type=Path, required=True)
    p2.add_argument("--archive-dir", type=Path, required=True)
    p2.add_argument("--arms-root-dir", type=Path, required=True)

    args = parser.parse_args(argv)
    try:
        if args.phase == "phase1":
            res = run_phase1(
                n_roots=args.n_roots,
                p_old=args.p_old,
                q_late=args.q_late,
                seed=args.seed,
                arms=[a.strip() for a in args.arms.split(",") if a.strip()],
                cross_carrier_corr=args.cross_carrier_corr,
                temporal_corr=args.temporal_corr,
                session_drift_sigma_scale=args.session_drift_sigma_scale,
                truth_dir=args.truth_dir,
                phase1_dir=args.phase1_dir,
            )
        else:
            res = run_phase2(
                truth_dir=args.truth_dir,
                seal_dir=args.seal_dir,
                archive_dir=args.archive_dir,
                arms_root_dir=args.arms_root_dir,
            )
        print(json.dumps(res, sort_keys=True, allow_nan=False))
        return 0
    except AuditViolationError as exc:
        print(json.dumps({"status": "AUDIT_VIOLATION", "code": exc.code, "detail": exc.detail}, sort_keys=True))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
