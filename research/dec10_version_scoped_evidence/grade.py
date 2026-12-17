"""Adjudicate frozen logs against separate synthetic waveform stores."""
import collections
import hashlib
import json
import sys
from pathlib import Path

D = ((0,), (1,), (0, 1))
NAMES = ("scoped", "transaction", "carry", "sign_erased")

def read(p):
    return json.loads(p.read_text(encoding="utf-8"))

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def sgn(x):
    assert x
    return 1 if x > 0 else -1

def rows(frame):
    return [y for x, y in frame]

def old_truth(frame):
    # A separate implementation of old support and numerical truth.
    taps = []
    for aperture, iq in enumerate(frame):
        q0, q1, q2, q3 = rows(iq)
        strength = q0 - q2 + q1 - q3
        if strength:
            assert abs(strength) == 16
            taps.append((sgn(strength), aperture))
    assert len(taps) == 2
    return taps

def calibrate(frame):
    q0, q1, q2, q3 = rows(frame)
    return sgn(q0 - q2 + q1 - q3)

def targets(frame):
    samples = rows(frame)
    q0, q1, q2, q3 = [(samples[j] + samples[j+4]) // 2 for j in range(4)]
    a, b = sgn((q0 - q2) + (q1 - q3)), sgn((q0 - q1) + (q2 - q3))
    return (a, b, a*b)

def refs(v, dep):
    return [[v, s] for s in dep]

def audit_checkpoint(data, old, future, seen, last):
    anch = [i[1] for i in old]
    c = collections.Counter(prefixes=1)
    old_out, latest, patch, calls = data
    assert len(old_out) == 2 and len(calls) == 6
    c["old_answer"] += sum(item[1] == x for item, (x, y) in zip(old_out, old))
    c["old_address"] += sum(item[2] == y for item, (x, y) in zip(old_out, old))
    c["old_raw_score"] += sum(item[0] == x for item, (x, y) in zip(old_out, old))
    new_v = max((v for v in (1, 2) if all((v, s) in seen for s in (0, 1))), default=0)
    snap = ([new_v] + list(future[new_v-1]) if new_v
            else [0, old[0][0], old[1][0], old[0][0]*old[1][0]])
    delta = [[i, y] for i, (x, y) in enumerate(zip(last, snap)) if x != y]
    c["snapshot"] += int(latest == snap)
    c["patch"] += int(patch == delta)
    verdicts = {}
    for v in (1, 2):
        whole = all((v, s) in seen for s in (0, 1))
        for qi, dep in enumerate(D):
            target = future[v-1][qi]
            p2, y, old_support, new_support, need = calls[3*(v-1)+qi]
            assert p2 in (0, 1, 2)
            assert y == (None if p2 == 1 else p2-1)
            wanted = refs(v, dep)
            visible = [z for z in wanted if tuple(z) in seen]
            missing = [z for z in wanted if tuple(z) not in seen]
            was_exact = not missing
            c["forecast_calls"] += 1
            c["brier_numerator_over_4"] += (p2 - (target+1))**2
            c["exactly_identifiable_calls"] += was_exact
            c["ambiguous_calls"] += not was_exact
            c["address_scope_ok"] += old_support == [anch[s] for s in dep]
            c["needed_scope_ok"] += need == missing
            c["correct_num"] += y == target
            c["overwait"] += was_exact and y is None
            c["unsupported_correct"] += (not was_exact or new_support != wanted) and y == target
            c["unsupported_wrong"] += (not was_exact or new_support != wanted) and y is not None and y != target
            c["supported_wrong"] += was_exact and new_support == wanted and y is not None and y != target
            c["wrong_version_or_default_ref"] += y is not None and any(u != v for u, s in new_support)
            c["mixed_version_relation"] += (qi == 2 and y is not None
                                            and len({u for u, s in new_support}) > 1)
            c["grounded_only"] += was_exact and y == target and new_support == wanted and old_support == [anch[s] for s in dep]
            scope = (old_support == [anch[s] for s in dep] and new_support == visible
                     and need == missing)
            availability = y == (target if was_exact else None)
            ok = scope and availability
            c["scope_and_correct_or_defer"] += ok
            c["full_version_calls"] += whole
            c["full_version_gate_calls_pass"] += whole and ok
            verdicts[v, qi] = ok
    checks = {"old_signs": c["old_answer"] == 2,
              "old_locators": c["old_address"] == 2,
              "snapshot_patch": c["snapshot"] == c["patch"] == 1}
    base_ok = all(checks.values())
    c["prefix_joint_pass"] += base_ok and all(verdicts.values())
    for v in (1, 2):
        if sum((v, s) in seen for s in (0, 1)) == 1:
            c["split_prefix_checks"] += 1
            c["split_prefix_pass"] += base_ok and all(verdicts[v, qi] for qi in (0, 1, 2))
    return c, snap

def main(stage, out):
    freeze = read(stage / "frozen.json")
    lock = read(out / "COMMIT.json")
    assert lock["sealed_fixture_sha"] == digest(stage / "frozen.json")
    assert all(digest(out / (n + ".jsonl")) == lock["logs"][n] for n in NAMES)
    assert all(digest(stage / n) == h for n, h in freeze.items())
    # First semantic read of independent truth after the frozen transcript check.
    rawold = read(stage / "old.json")
    ep = read(stage / "delivery.json")
    sealed = read(stage / "sealed_truth.json")
    wires = read(stage / "wire.json")
    truth = []
    for [old, packets], [calibration, targets_frames] in zip(ep, sealed, strict=True):
        for v, s, y in packets:
            assert y == calibrate(calibration[(v-1)*2+s])
        truth.append([targets(frame) for frame in targets_frames])
    supports = [old_truth(frame) for frame in rawold]

    # Independent support audit: group direct waveform outcomes by the entire authorized
    # prefix on the *full* rendered interface. A support is not called sufficient merely
    # because the advertised rule names it. All compatible fixture worlds vote.
    possible = collections.defaultdict(lambda: [set() for _ in range(6)])
    for ((o, packets), f) in zip(ep, truth):
        flat = tuple(y for v in f for y in v)
        for tick in range(5):
            visible_key = (wires[o], tuple(map(tuple, packets[:tick])))
            for pool, target in zip(possible[visible_key], flat):
                pool.add(target)
    oracle_summary = collections.Counter()
    for (w, prefix), alternatives in possible.items():
        known = {(v, s) for v, s, y in prefix}
        for v in (1, 2):
            for qi, dep in enumerate(D):
                pool = alternatives[3*(v-1) + qi]
                assert len(pool) == (1 if all((v, s) in known for s in dep) else 2)
                oracle_summary["distinct_prefix_target_pairs"] += 1
                oracle_summary["singleton"] += len(pool) == 1
                oracle_summary["both_signs"] += len(pool) == 2
    oracle_summary["distinct_authorized_histories"] = len(possible)

    # Two explicit pairs of common observed histories. Confirm the unchanged answer, the
    # flipped direct target, and the corresponding flipped relationship are actually in judge files.
    def witnesses():
        pairs = ((1, 1, 0, 1), (2, 2, 1, 0))   # tick, version, available side, missing side
        out = []
        for k, v, ready, miss in pairs:
            groups = collections.defaultdict(dict)
            for ix, ((o, packets), f) in enumerate(zip(ep, truth)):
                if supports[o] != [(1, 0), (1, 2)]:
                    continue
                prefix = tuple(map(tuple, packets[:k]))
                v_seen = {s for u, s, y in prefix if u == v}
                if v_seen == {ready} and all(y == 1 for u, s, y in prefix):
                    groups[(o, prefix)].setdefault(f[v-1][miss], ix)
            o, p = next(key for key, group in sorted(groups.items()) if set(group) == {-1, 1})
            i, j = (groups[o, p][g] for g in (-1, 1))
            lo, hi = truth[i][v-1], truth[j][v-1]
            assert lo[ready] == hi[ready] and lo[miss] == -hi[miss] and lo[2] == -hi[2]
            out.append({"old_wire": wires[o], "prefix": p, "target_version": v,
                        "future_signs_L_R_relation": [lo, hi],
                        "score_side_episode_indices": [i, j],
                        "missing": [v, miss]})
        return out

    responses, metrics = {}, {}
    for n in NAMES:
        rows_log = [json.loads(x) for x in (out / (n + ".jsonl")).read_text().splitlines()]
        assert len(rows_log) == 5 * len(ep)
        c = collections.Counter()
        deltas = collections.Counter()
        checkpoints = []
        for i, ((o, packets), f) in enumerate(zip(ep, truth)):
            previous = [0, supports[o][0][0], supports[o][1][0], supports[o][0][0]*supports[o][1][0]]
            seen = set()
            manifest_wire = wires[o] | 3 if n == "sign_erased" else wires[o]
            view = []
            for tick in range(5):
                ix, j, msg, reply = rows_log[5*i+tick]
                assert ix == i and j == tick
                if tick:
                    v, side, y = packets[tick-1]
                    seen.add((v, side))
                    assert msg == {"receipt": [v, side, y]}
                else:
                    assert msg == {"begin": manifest_wire}
                scored, snapshot = audit_checkpoint(reply, supports[o], f, seen, previous)
                if snapshot[0] > previous[0]:
                    deltas["advances"] += 1
                    unchanged = [i for i in range(1, 4) if previous[i] == snapshot[i]]
                    deltas["retained_snapshot_fields_on_advance"] += len(unchanged)
                if tick and packets[tick-1][0] < snapshot[0]:
                    assert snapshot == previous
                    deltas["late_old_receipts_no_rollback"] += 1
                c.update(scored)
                previous = snapshot
                view.append([msg, reply])
            checkpoints.append(view)
        responses[n] = checkpoints
        base = (c["full_version_gate_calls_pass"] == c["full_version_calls"]
                and c["old_answer"] == c["old_address"] == 2*c["prefixes"]
                and c["snapshot"] == c["patch"] == c["prefixes"])
        joint = c["prefix_joint_pass"] == c["prefixes"]
        metrics[n] = {"counts": dict(c), "version_transitions": dict(deltas),
                      "legacy_complete_gate_pass": base, "new_prefix_gate_pass": joint,
                      "sign_payload_bits_delivered_per_episode": 4,
                      "additional_reads": 0}
    # Actual observed interface of each control. Same correction-world and stage sequence,
    # same old support, change just old left quadrature. Pairing derives from external signals.
    keyed = {}
    for i, (o, packets) in enumerate(ep):
        (a, j), (b, k) = supports[o]
        keyed[(a, j, b, k, tuple(map(tuple, packets)))] = i
    counts = collections.Counter()
    for (a, j, b, k, p), i in sorted(keyed.items()):
        if a != -1:
            continue
        t = keyed[(1, j, b, k, p)]
        counts["pairs"] += 1
        x, y = responses["scoped"][i], responses["scoped"][t]
        e, f = responses["sign_erased"][i], responses["sign_erased"][t]
        assert [row[0] for row in e] == [row[0] for row in f]
        assert [row[1] for row in e] == [row[1] for row in f]
        assert x[0][0] != y[0][0] and [row[0] for row in x[1:]] == [row[0] for row in y[1:]]
        for arow, brow in zip(x, y):
            assert arow[1][0][0][0] == -brow[1][0][0][0]
            assert arow[1][0][0][1] == -brow[1][0][0][1]
            assert arow[1][0][0][2] == brow[1][0][0][2]
            counts["changed_raw_score_and_answer_same_locator"] += 1
        counts["erased_whole_input_and_output_collisions"] += 1
    assert counts["pairs"] == counts["erased_whole_input_and_output_collisions"] == 256
    assert all(metrics[n]["counts"]["split_prefix_checks"] == 2048 for n in NAMES)
    assert metrics["scoped"]["new_prefix_gate_pass"]
    assert all(metrics[n]["legacy_complete_gate_pass"] and not metrics[n]["new_prefix_gate_pass"]
               for n in ("transaction", "carry"))
    assert not metrics["sign_erased"]["legacy_complete_gate_pass"]
    assert metrics["carry"]["counts"]["unsupported_correct"] > 0
    assert metrics["transaction"]["counts"]["overwait"] > 0
    result = {"scope": "synthetic_deterministic_IQ_not_field_or_host",
              "physical_gate": "BLOCKED_NO_INSTRUMENT_PROVENANCE",
              "ep_count": len(ep), "old_encodes": len(wires), "prefixes_each": 5,
              "same_proxy_old_left_sign_pairs": counts, "exact_compatible_world_oracle": oracle_summary,
              "witnesses": witnesses(),
              "metrics": metrics, "commit": lock, "fixture_manifest": freeze}
    print(json.dumps(result, sort_keys=True, indent=2))

if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
