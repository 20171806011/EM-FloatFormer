"""Stage 22 Dot2API #58 Amendment #1: C63 Frequency & Prompt-Prior Forensics Package.

Pure CPU exact decomposition of the live `c63_a_d0r` smoking gun
(`B1=0/16, B_ABST=0/16, B2-jump=0/16, B2-comp=1/16, A_exact=10/32`,
yet `CLEAN B_exact_given_gold_A=32/32=100%`), plus matched-root
`{CLEAN, T1, T2, T1&T2}` free-suffix intervention fixture generation.
"""
from __future__ import annotations

C63_FORENSICS_SPEC_ID: str = "EMFF-S22-C63-FORENSICS-DOT58-v1"
C63_FORENSICS_SCHEMA: str = "stage22_c63_forensics_report_v1"
C63_FIXTURE_SCHEMA: str = "stage22_c63_matched_root_fixture_v1"

INTERVENTION_CONDITIONS: tuple[str, ...] = ("CLEAN", "T1", "T2", "T12")
STRUCTURAL_CLASSES: tuple[str, ...] = ("four_distinct", "shared_node")

__all__ = [
    "C63_FIXTURE_SCHEMA",
    "C63_FORENSICS_SCHEMA",
    "C63_FORENSICS_SPEC_ID",
    "INTERVENTION_CONDITIONS",
    "STRUCTURAL_CLASSES",
]
