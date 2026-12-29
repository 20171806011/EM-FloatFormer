/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic

/-!
# UMT-3 Continuous Gauge Limits — Root Module (`UMT3.lean`)

Stage 0 smoke-test entry point importing `UMT3.Basic`.
Stage 2 will extend this root module to import all 10 chapter modules
(`UMT3.Ch01_Joint_Decoder_Edge` through `UMT3.Ch10_DeviceGroup_Peeling`)
and run `#print axioms` across all 64 claim IDs.
-/

#print axioms UMT3.dotProd_le_vecNorm_mul
#print axioms UMT3.frobSqNorm_matMul_le
#print axioms UMT3.vecSqNorm_matVec_orthogonal
#print axioms UMT3.cDotProd_cMatVec_unitary
#print axioms UMT3.normSq_phaseFactor
#print axioms UMT3.phaseFactor_mul
#print axioms UMT3.cSqNorm_ramp_invariance
#print axioms UMT3.gaussScaleKL_nonneg
#print axioms UMT3.adcLeadingSlope_pos
#print axioms UMT3.det2C_mul
#print axioms UMT3.ClosedInterval.mem_inter_iff
