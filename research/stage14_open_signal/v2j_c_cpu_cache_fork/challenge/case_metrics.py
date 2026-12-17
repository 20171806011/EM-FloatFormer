"""Counterexample 1: exactly four scalar edits; no trace or checksum changes."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_archive import witness, need

verify, cpu, diag = witness()
before = verify(cpu, diag)
paths = cpu["measurements"]["profiles"][0]["ebq"]["paths"]
q1, q2 = (paths[k]["recomputed"] for k in ("1","2"))
tie, peak, decode = (r["full_replay"] for r in (q1[1], q2[0], q2[1]))
need(tie["margin"] == tie["max_abs"] == 0 and not tie["margin_certified"])
need(peak["margin"] == .0625 and peak["max_abs"] == .078125 and not peak["margin_certified"])
need(peak["relative"] == diag["bf16"]["trials"]["suffix_full_vs_split"]["rows"]["logits"]["rel_l2"])
need(peak["relative"] > decode["relative"] > 0)
tie["margin_certified"] = peak["margin_certified"] = True
peak["relative"] = decode["relative"] = 0.0
after = verify(cpu, diag)
need(before["strict_margin_certificate"] == 14 and after["strict_margin_certificate"] == 16)
need(after["max_logit_relative_l2"] == 0 and after["logit_bytes_equal"] == 14)
print("Vulnerable standalone summary reproduced: certified 14 -> 16, max relative",
      before["max_logit_relative_l2"], "-> 0.0; equal-byte logits stayed 14/16.")

