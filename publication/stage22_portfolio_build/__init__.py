"""Zero-Overlap 4-Manuscript Portfolio Build & Cross-Submission Audit Harness."""

from __future__ import annotations

PACKAGE_ID = "EMFF-S22-Q27-PORTFOLIO-BUILD-v1"
REPORT_SCHEMA_VERSION = "stage22_portfolio_build_report_v1"

# Preferred directory search order per canonical portfolio role under publication/.
PORTFOLIO_DIR_CANDIDATES: dict[str, tuple[str, ...]] = {
    "paper_a_formal": (
        "publication/stage22_paper_a_v2",
        "publication/stage22_paper_a_theory",
    ),
    "companion_frozen_note": (
        "publication/stage22_companion_note",
    ),
    "paper_b_real_rf": (
        "publication/stage22_paper_b_v2",
        "publication/stage22_paper_b_hardware",
    ),
    "main_ml_paper": (
        "publication/stage22_main_ml_v2",
        "publication/stage22_main_ml",
    ),
}

# Markdown fallback candidates when no .tex manuscript exists for a role.
PORTFOLIO_MD_FALLBACKS: dict[str, tuple[str, ...]] = {
    "main_ml_paper": (
        "publication/stage22_omnibus/EM_FLOATFORMER_MAIN_PAPER_SKELETON.md",
    ),
}

# Preferred role prefix mapping for extra discovered publication/stage22_paper_* dirs.
ROLE_DIR_PREFIXES: tuple[tuple[str, str], ...] = (
    ("stage22_paper_a", "paper_a_formal"),
    ("stage22_paper_b", "paper_b_real_rf"),
    ("stage22_companion", "companion_frozen_note"),
    ("stage22_main_ml", "main_ml_paper"),
)

# Read-only catalog of the 5 prior Zenodo preprints for non-duplication checking.
PRIOR_ZENODO_PREPRINT_CATALOG: tuple[dict[str, str], ...] = (
    {
        "id": "01-online-memory",
        "title_fragment": "online memory beyond predictive rank",
        "exclusive_scope": "Rank-2 discrete coin-mixture state-width separations and write-once binary cells",
    },
    {
        "id": "02-active-evidence",
        "title_fragment": "what survives a destructive read",
        "exclusive_scope": "Deterministic zero-error destructive-read Hall-matching and Turan bounds",
    },
    {
        "id": "03-freshness-budgets",
        "title_fragment": "when does seeing the next symbol count twice",
        "exclusive_scope": "Discrete pre/post symbol-replacement budget games",
    },
    {
        "id": "04-causal-composition",
        "title_fragment": "what must survive a memory cut",
        "exclusive_scope": "Serial finite module-table composition and two-tolerance substitution",
    },
    {
        "id": "05-safe-revision",
        "title_fragment": "the price of never writing a wrong bit",
        "exclusive_scope": "Discrete bit-flip safe-revision scheduling and median-closed codebooks",
    },
)

LATEX_ENV_VERB_NAMES: tuple[str, ...] = (
    "verbatim",
    "verbatim*",
    "lstlisting",
    "minted",
    "comment",
)

GRAPHIC_EXTENSIONS: tuple[str, ...] = (
    ".pdf",
    ".png",
    ".jpg",
    ".jpeg",
    ".eps",
    ".svg",
)
