# Independent replay

Frozen package checked on a cloud CPU, with Python 3.12.16, Node.js 24.24.0,
and Lean 4.19.0 (official commit 6caaee842e94). No GPU, no model training, no
real RF. All four JSON outputs were re-run and matched the supplied reference
outputs in this environment. Floating-point formula evaluations elsewhere may
vary in the final decimal places.

- `node check_menu_core.mjs`: 53 menu fixtures, 2,947,203 cells evaluated,
  direct opposite-pair checks versus disjoint-group packing.
- `python3 -B information/audit.py`; `python3 -B information/equal_summary.py`:
  partition/depth checks, padded adaptive replay and analytic bounds.
- `python3 -B intervention/replay.py`: exact small strategy checks, rational
  bounds and deterministic held-out synthetic histories.
- `python3 -B adaptation/replay.py`: alternative finite
  policies on the declared stress paths and exact small strategy checks.
- `lean -t 0 -DwarningAsError=true MenuBinaryCore.lean`, and the same command
  with `information/Replay.lean` and `adaptation/Credit.lean`: all passed.
  Root lemma axiom report is `[propext]`; other exact reports are in each folder.
  These are structural and finite certificates, not a formalization of the
  full statistical, rate-distortion, or asymptotic results.

The decisive comparisons are derived in the proofs, not inferred from the
CPU panel. Read the assumptions before interpreting a result as applicable to
another task or physical environment.
