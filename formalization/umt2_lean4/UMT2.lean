/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic

/-!
# UMT-2 Formalization Root Module (Stage 0 Foundation)

Imports `UMT2.Basic` and audits core foundational theorems via `#print axioms`.
-/

@[expose] public section

#print axioms UMT2.rowNormalize_bounds_and_zero
#print axioms UMT2.g_le_gHat
#print axioms UMT2.gHat_le_one
#print axioms UMT2.klDiv_nonneg
#print axioms UMT2.binEntropy_bounds
#print axioms UMT2.fracCover_ge_one
#print axioms UMT2.exists_exact_J_cover
#print axioms UMT2.K_J_le_K_C
#print axioms UMT2.K_C_le_K_L
#print axioms UMT2.V_b_pos
#print axioms UMT2.V_b_le_one
#print axioms UMT2.R_b_nonneg
#print axioms UMT2.R_J_nonneg
#print axioms UMT2.testValue_bounds
#print axioms UMT2.diagonal_halting_undecidable
