# Stage 22 Dot2API #58 Ticket V2 & Gatekeeper (`research/stage22_ticket_v2`)

Implements Dot2API #58 (Astra 6.3 Persistent) Amendments #1 and #3 together with
E1 Packages #1 and #2 strictly under `research/stage22_ticket_v2/`, leaving frozen
Round-1/Round-2 packages and sealed blind splits untouched.

## Files

- [`__init__.py`](__init__.py): Ticket V2 schema identifiers, locked Dot #58 thresholds, codec governance constants, E1 six-package keys, and the 8 poison-pill IDs.
- [`build_ticket_v2.py`](build_ticket_v2.py) / [`R2_GATE_TICKET_V2.json`](R2_GATE_TICKET_V2.json): Deterministic machine-locked pre-registration ticket generator and verifier. Exports live repo-locked constants plus Dot #58 signed thresholds (zero `null` fields, finite pure-LF JSON), explicitly rejecting superseded V1 (`stage22_r2_gate_ticket_v1`) and any `null` threshold ticket.
- [`gatekeeper_v2.py`](gatekeeper_v2.py): Fail-closed gate evaluators (`T_ORACLE` dual gate, `A-S1` strict 6-condition intersection `PASS_SIGNAL_GROUNDED`, `A-D0R` 3-seed gate, `A-S2` engineering veto gate with `DEV_ONLY` `a_s2_val64` lock, `confirm128` single frozen comparison lock, strict `V1 blind64` vs `V2 blind` isolation, E1 Package #2 role & parent-root disjointness ledger verifier), HMAC-SHA256 launch-ticket issuer/verifier, and E1 Six-Package completeness verifier (`HOLD_E1 / HOLD_BLIND` if any package is missing or invalid).
- [`dot58_8_poison_pills.py`](dot58_8_poison_pills.py): End-to-end suite verifying all 8 Dot #58 poison pills are blocked and emit zero downstream launch tickets.
- [`tests/test_ticket_v2.py`](tests/test_ticket_v2.py): CPU unit test suite (single-threaded PyTorch, determinism, boundary checks, V1 rejection, E1 hold checks, package hygiene, and POSIX-sorted `SHA256SUMS` verification).
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF SHA-256 manifest covering every file in this directory except `SHA256SUMS`.

## Key Dot #58 Locks

- **`T_ORACLE` dual gate**: `0 dB >= 58/64` AND `5 dB >= 58/64` AND each within `<= 3/64` of matched-root `10 dB` (`10 dB = 64/64 -> >= 61/64`).
- **`A-S1` strict 6-condition intersection**: `drop >= 0.30`, `gold_logit_delta >= 1.0`, `same_pred_despite_shuffle_rate < 0.50`, `PHASE >= 5/8`, `strict >= 10/40`, `tail16_single_ans <= 0.45` (plus integrity prerequisites). `FORMAT_INIT_ONLY` emits zero downstream eligibility token.
- **`A-D0R` 3-seed gate**: `comp_strict_roots` `sum >= 44/48` and `min >= 13/16`, `B|gold_A >= 15/16` per seed x intervention `{T1, T2, T12}`, `|flip_ce - clean_ce| <= 0.25`, with explicit shared-root non-independence caveat.
- **Role & blind isolation**: `a_s2_val64` locked to `DEV_ONLY`; `confirm128` locked to a single frozen comparison; `space_alpha_bijective_63` archived as negative control only; `V2` codecs/`EMFF-S22A-SUFFIX-CANON-v1` strictly blocked from `V1` `stage22_blind64`.
- **E1 Six Packages**: Any missing or failing package returns `HOLD_E1 / HOLD_BLIND` with `launch_ticket = None`.

## Quick Verification Commands

```bash
python -B research/stage22_ticket_v2/build_ticket_v2.py --check
python -B research/stage22_ticket_v2/dot58_8_poison_pills.py
python -B -m unittest -v research.stage22_ticket_v2.tests.test_ticket_v2
```
