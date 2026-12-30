module

public import UMT1.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# UMT-1 Chapter 12: Finite-Width Separation & Master Law (`Ch12`)

Formalizes all 14 matrix IDs in `UMT_ACCEPTANCE_MATRIX.md` §§6k–6l:
- §6k (`SF1`, `SF2`, `SF2a`, `SF2b`): Finite-width deterministic/public/private coin separation,
  exact 4-site 4-label partition on `{0,1}^4`, exact 60,000,000-sign width `11,323,325` bits,
  certified rational/Taylor gap `-0.314 < K ln 2 - n P - (1/2) ln n < -0.313`,
  tilted first-moment bound, and monotone Stirling remainder.
- §6l (`UM1`, `UM1a`, `UM2`, `UM2a`, `UM2b`, `UM2c`, `UM3`, `UM3a`, `UM3b`, `UM3c`):
  Joint amplitude-energy variational law, finite and binary-Gaussian frame separation,
  combined two-sided Master Law order, rescaling achievability, 3-regime projection & KKT optimality,
  certified fixed-allocation tangency `z = x_{2/5}` and `mixed_e4_coeff` vs additive bound,
  converse second-order residual bounds, and heterogeneous trace identity/mean bound.

Scope note (`UMT_ACCEPTANCE_MATRIX.md` §7 `O`): `UM3a` formalizes fixed-allocation tangency
constants and 3-regime projection rates only; variable scheduling leading constants are NOT claimed.

All proofs depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(or `[]`), with zero placeholders, zero external axioms, and zero uninterpreted definitions.
-/

@[expose] public section

namespace UMT1.Ch12

open scoped BigOperators
open UMT1

/-! ## Section 1: Finite-Width 4-Site 4-Label Separation (`SF1`) -/

section FiniteWidthSF1

/-- Bit `k ∈ Fin 4` of vertex `a ∈ Fin 16` in `{0, 1}^4`. -/
def bit4 (a : Fin 16) (k : Fin 4) : Bool :=
  (a.1 / 2 ^ k.1) % 2 == 1

/-- Explicit 4-cell partition of `Fin 16` for `SF1`:
`{2,3,6,11}`, `{8,10,12,14}`, `{5,7,13,15}`, `{0,1,4,9}`. -/
def sf1Cell (m : Fin 4) : Finset (Fin 16) :=
  match m with
  | ⟨0, _⟩ => Finset.univ.filter (fun a : Fin 16 => a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 6 ∨ a.1 = 11)
  | ⟨1, _⟩ => Finset.univ.filter (fun a : Fin 16 => a.1 = 8 ∨ a.1 = 10 ∨ a.1 = 12 ∨ a.1 = 14)
  | ⟨2, _⟩ => Finset.univ.filter (fun a : Fin 16 => a.1 = 5 ∨ a.1 = 7 ∨ a.1 = 13 ∨ a.1 = 15)
  | ⟨3, _⟩ => Finset.univ.filter (fun a : Fin 16 => a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 4 ∨ a.1 = 9)

/-- Deterministic 4-label assignment inducing the partition `sf1Cell`. -/
def sf1LabDet (a : Fin 16) : Fin 4 :=
  if a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 6 ∨ a.1 = 11 then 0
  else if a.1 = 8 ∨ a.1 = 10 ∨ a.1 = 12 ∨ a.1 = 14 then 1
  else if a.1 = 5 ∨ a.1 = 7 ∨ a.1 = 13 ∨ a.1 = 15 then 2
  else 3

/-- Integer cell sign sum `∑_{a ∈ sf1Cell m} (±1)` at site `i ∈ Fin 4`. -/
def sf1CellSignSum (m i : Fin 4) : ℤ :=
  ∑ a ∈ sf1Cell m, (if bit4 a i then (1 : ℤ) else -1)

/-- The 18 non-critical power-qualified profiles `(v0, v1, v2, v3)` paired with 4-digit
rational upper bounds `(s0, s1, s2, s3)` for `√(v_i * (v_i - 1/4))`. -/
def sf1Other18Profiles : List (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :=
  [ (1/4, 1/4, 1/4, 1, 0, 0, 0, 8661/10000),
    (1/4, 1/4, 11/24, 5/6, 0, 0, 3091/10000, 6973/10000),
    (1/4, 1/4, 5/8, 5/8, 0, 0, 2421/5000, 2421/5000),
    (31/120, 31/120, 17/40, 4/5, 29/625, 29/625, 341/1250, 3317/5000),
    (21/80, 21/80, 8/15, 31/48, 573/10000, 573/10000, 243/625, 5057/10000),
    (21/80, 3/10, 8/15, 31/48, 573/10000, 49/400, 243/625, 5057/10000),
    (21/80, 107/240, 9/20, 7/12, 573/10000, 591/2000, 3/10, 441/1000),
    (4/15, 4/15, 3/5, 3/5, 667/10000, 667/10000, 4583/10000, 4583/10000),
    (4/15, 2/5, 8/15, 8/15, 667/10000, 49/200, 243/625, 243/625),
    (13/48, 13/48, 23/48, 2/3, 47/625, 47/625, 1657/5000, 5271/10000),
    (13/48, 13/48, 1/2, 31/48, 47/625, 47/625, 221/625, 5057/10000),
    (13/48, 5/16, 5/16, 5/6, 47/625, 699/5000, 699/5000, 6973/10000),
    (7/24, 7/24, 7/16, 11/16, 1103/10000, 1103/10000, 573/2000, 1097/2000),
    (7/24, 7/24, 1/2, 5/8, 1103/10000, 1103/10000, 221/625, 2421/5000),
    (1/3, 1/3, 3/8, 3/4, 1667/10000, 1667/10000, 1083/5000, 1531/2500),
    (1/3, 1/3, 2/5, 2/3, 1667/10000, 1667/10000, 49/200, 5271/10000),
    (83/240, 83/240, 9/20, 9/16, 1821/10000, 1821/10000, 3/10, 4193/10000),
    (83/240, 23/60, 9/20, 9/16, 1821/10000, 2261/10000, 3/10, 4193/10000) ]

lemma sf1_all_18_real_check :
    ∀ p ∈ sf1Other18Profiles,
      0 ≤ (p.2.2.2.2.1 : ℝ) ∧ 0 ≤ (p.2.2.2.2.2.1 : ℝ) ∧
      0 ≤ (p.2.2.2.2.2.2.1 : ℝ) ∧ 0 ≤ (p.2.2.2.2.2.2.2 : ℝ) ∧
      (p.1 : ℝ) * ((p.1 : ℝ) - 1 / 4) ≤ (p.2.2.2.2.1 : ℝ) ^ 2 ∧
      (p.2.1 : ℝ) * ((p.2.1 : ℝ) - 1 / 4) ≤ (p.2.2.2.2.2.1 : ℝ) ^ 2 ∧
      (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1 / 4) ≤ (p.2.2.2.2.2.2.1 : ℝ) ^ 2 ∧
      (p.2.2.2.1 : ℝ) * ((p.2.2.2.1 : ℝ) - 1 / 4) ≤ (p.2.2.2.2.2.2.2 : ℝ) ^ 2 ∧
      (1 / 4 : ℝ) ≤ (p.1 : ℝ) ∧ (1 / 4 : ℝ) ≤ (p.2.1 : ℝ) ∧
      (1 / 4 : ℝ) ≤ (p.2.2.1 : ℝ) ∧ (1 / 4 : ℝ) ≤ (p.2.2.2.1 : ℝ) ∧
      (let cap : ℝ := 54 / 1000
       let t0 := (1 / 16 : ℝ) / (2 * (p.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.1 : ℝ))
       let t1 := (1 / 16 : ℝ) / (2 * (p.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.1 : ℝ))
       let t2 := (1 / 16 : ℝ) / (2 * (p.2.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.2.1 : ℝ))
       let t3 := (1 / 16 : ℝ) / (2 * (p.2.2.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.2.2 : ℝ))
       (2 : ℝ) < t0 / (t0 + cap) + t1 / (t1 + cap) + t2 / (t2 + cap) + t3 / (t3 + cap)) := by
  intro p hp
  simp only [sf1Other18Profiles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma sf1_rational_lb_to_real {v s : ℝ} (hv : 1 / 4 ≤ v) (hs : 0 ≤ s)
    (hsq : v * (v - 1 / 4) ≤ s ^ 2) :
    (1 / 16 : ℝ) / (2 * v - 1 / 4 + 2 * s) ≤ (Real.sqrt v - Real.sqrt (v - 1 / 4)) ^ 2 := by
  have hv_nn : 0 ≤ v := by linarith
  have hvu_nn : 0 ≤ v - 1 / 4 := sub_nonneg.mpr hv
  have hsqrt_le : Real.sqrt (v * (v - 1 / 4)) ≤ s := Real.sqrt_le_iff.mpr ⟨hs, hsq⟩
  have hprod : Real.sqrt v * Real.sqrt (v - 1 / 4) = Real.sqrt (v * (v - 1 / 4)) :=
    (Real.sqrt_mul hv_nn (v - 1 / 4)).symm
  have hsum_pos : 0 < Real.sqrt v + Real.sqrt (v - 1 / 4) := by
    have hv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr (by linarith)
    linarith [Real.sqrt_nonneg (v - 1 / 4)]
  have hmul_id : (Real.sqrt v - Real.sqrt (v - 1 / 4)) * (Real.sqrt v + Real.sqrt (v - 1 / 4)) =
      (1 / 4 : ℝ) := by
    calc
      (Real.sqrt v - Real.sqrt (v - 1 / 4)) * (Real.sqrt v + Real.sqrt (v - 1 / 4))
          = (Real.sqrt v) ^ 2 - (Real.sqrt (v - 1 / 4)) ^ 2 := by ring
      _ = v - (v - 1 / 4) := by rw [Real.sq_sqrt hv_nn, Real.sq_sqrt hvu_nn]
      _ = 1 / 4 := by ring
  have hsub_eq : Real.sqrt v - Real.sqrt (v - 1 / 4) =
      (1 / 4 : ℝ) / (Real.sqrt v + Real.sqrt (v - 1 / 4)) := by
    rw [eq_div_iff hsum_pos.ne', hmul_id]
  have hsq_id : (Real.sqrt v - Real.sqrt (v - 1 / 4)) ^ 2 =
      (1 / 16 : ℝ) / (2 * v - 1 / 4 + 2 * Real.sqrt (v * (v - 1 / 4))) := by
    rw [hsub_eq, div_pow]
    have hden_eq : (Real.sqrt v + Real.sqrt (v - 1 / 4)) ^ 2 =
        2 * v - 1 / 4 + 2 * Real.sqrt (v * (v - 1 / 4)) := by
      have hsq_sum : (Real.sqrt v + Real.sqrt (v - 1 / 4)) ^ 2 =
          (Real.sqrt v) ^ 2 + (Real.sqrt (v - 1 / 4)) ^ 2 + 2 * (Real.sqrt v * Real.sqrt (v - 1 / 4)) := by
        ring
      rw [hsq_sum, Real.sq_sqrt hv_nn, Real.sq_sqrt hvu_nn, hprod]
      ring
    rw [hden_eq]
    norm_num
  rw [hsq_id]
  have hden_pos : 0 < 2 * v - 1 / 4 + 2 * Real.sqrt (v * (v - 1 / 4)) := by
    have := Real.sqrt_nonneg (v * (v - 1 / 4))
    linarith
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)

lemma ratio_mono_nonneg {a b L : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hL : 0 < L) :
    a / (a + L) ≤ b / (b + L) := by
  have haL : 0 < a + L := by linarith
  have hbL : 0 < b + L := by linarith
  rw [div_le_div_iff₀ haL hbL]
  nlinarith

/-- `SF1` auxiliary check: all 18 non-critical power-qualified profiles strictly exceed `2`
at `L = 0.054` under `∑ t(V_i) / (t(V_i) + L)` where `t(V) = (√V - √(V - 1/4))^2`. -/
theorem sf1_all_other_18_profiles_exceed_two :
    ∀ p ∈ sf1Other18Profiles,
      let t : ℝ → ℝ := fun v => (Real.sqrt v - Real.sqrt (v - 1 / 4)) ^ 2
      let cap : ℝ := 54 / 1000
      (2 : ℝ) <
        t (p.1 : ℝ) / (t (p.1 : ℝ) + cap) +
        t (p.2.1 : ℝ) / (t (p.2.1 : ℝ) + cap) +
        t (p.2.2.1 : ℝ) / (t (p.2.2.1 : ℝ) + cap) +
        t (p.2.2.2.1 : ℝ) / (t (p.2.2.2.1 : ℝ) + cap) := by
  intro p hp
  rcases sf1_all_18_real_check p hp with
    ⟨hs0, hs1, hs2, hs3, hsq0, hsq1, hsq2, hsq3, hv0, hv1, hv2, hv3, hgt⟩
  have ht0 := sf1_rational_lb_to_real hv0 hs0 hsq0
  have ht1 := sf1_rational_lb_to_real hv1 hs1 hsq1
  have ht2 := sf1_rational_lb_to_real hv2 hs2 hsq2
  have ht3 := sf1_rational_lb_to_real hv3 hs3 hsq3
  have hden0_pos : 0 < 2 * (p.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.1 : ℝ) := by linarith
  have hden1_pos : 0 < 2 * (p.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.1 : ℝ) := by linarith
  have hden2_pos : 0 < 2 * (p.2.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.2.1 : ℝ) := by linarith
  have hden3_pos : 0 < 2 * (p.2.2.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.2.2 : ℝ) := by linarith
  have hden0 : 0 < (1 / 16 : ℝ) / (2 * (p.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.1 : ℝ)) :=
    div_pos (by norm_num) hden0_pos
  have hden1 : 0 < (1 / 16 : ℝ) / (2 * (p.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.1 : ℝ)) :=
    div_pos (by norm_num) hden1_pos
  have hden2 : 0 < (1 / 16 : ℝ) / (2 * (p.2.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.2.1 : ℝ)) :=
    div_pos (by norm_num) hden2_pos
  have hden3 : 0 < (1 / 16 : ℝ) / (2 * (p.2.2.2.1 : ℝ) - 1 / 4 + 2 * (p.2.2.2.2.2.2.2 : ℝ)) :=
    div_pos (by norm_num) hden3_pos
  have hr0 := ratio_mono_nonneg hden0.le ht0 (by norm_num : (0 : ℝ) < 54 / 1000)
  have hr1 := ratio_mono_nonneg hden1.le ht1 (by norm_num : (0 : ℝ) < 54 / 1000)
  have hr2 := ratio_mono_nonneg hden2.le ht2 (by norm_num : (0 : ℝ) < 54 / 1000)
  have hr3 := ratio_mono_nonneg hden3.le ht3 (by norm_num : (0 : ℝ) < 54 / 1000)
  dsimp only at hgt ⊢
  linarith

/-- `SF1` private-coin convexity barrier: any randomized mixture over deterministic
4-label partitions with weights `q_r ≥ 0`, `∑ q_r = 1` satisfies `p_m^2 ≤ p_m`
and preserves the deterministic power/leakage bound (private coins alone cannot break `L_det`). -/
theorem sf1_private_coin_convexity_bound {R : ℕ} (q : Fin R → ℝ)
    (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r : Fin R, q r = 1)
    (V : Fin R → Fin 4 → ℝ) (hV_nn : ∀ r i, 0 ≤ V r i)
    (L : ℝ) (hL : 0 < L)
    (hdet_lb : ∀ r : Fin R, (2 : ℝ) ≤ ∑ i : Fin 4, V r i / (V r i + L)) :
    let Vbar : Fin 4 → ℝ := fun i => ∑ r : Fin R, q r * V r i
    (2 : ℝ) ≤ ∑ i : Fin 4, Vbar i / (Vbar i + L) := by
  intro Vbar
  have hpt : ∀ (r : Fin R) (i : Fin 4),
      V r i / (V r i + L) ≤ Vbar i / (Vbar i + L) +
        (L / (Vbar i + L) ^ 2) * (V r i - Vbar i) := by
    intro r i
    have hVri : 0 ≤ V r i := hV_nn r i
    have hVbi : 0 ≤ Vbar i := Finset.sum_nonneg (fun s _ => mul_nonneg (hq0 s) (hV_nn s i))
    have hd1 : 0 < V r i + L := by linarith
    have hd2 : 0 < Vbar i + L := by linarith
    rw [← sub_nonneg]
    have hid : Vbar i / (Vbar i + L) + (L / (Vbar i + L) ^ 2) * (V r i - Vbar i) -
        V r i / (V r i + L) =
        L * (V r i - Vbar i) ^ 2 / ((Vbar i + L) ^ 2 * (V r i + L)) := by
      field_simp [hd1.ne', hd2.ne']; ring
    rw [hid]
    exact div_nonneg (mul_nonneg hL.le (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hd1.le)
  have hsum_i : ∀ i : Fin 4,
      ∑ r : Fin R, q r * (V r i / (V r i + L)) ≤ Vbar i / (Vbar i + L) := by
    intro i
    calc
      ∑ r : Fin R, q r * (V r i / (V r i + L))
          ≤ ∑ r : Fin R, q r * (Vbar i / (Vbar i + L) +
              (L / (Vbar i + L) ^ 2) * (V r i - Vbar i)) :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hpt r i) (hq0 r))
      _ = (∑ r : Fin R, q r) * (Vbar i / (Vbar i + L)) +
            (L / (Vbar i + L) ^ 2) * (∑ r : Fin R, q r * V r i - (∑ r : Fin R, q r) * Vbar i) := by
          have hid_r : ∀ r : Fin R,
              q r * (Vbar i / (Vbar i + L) + (L / (Vbar i + L) ^ 2) * (V r i - Vbar i)) =
                q r * (Vbar i / (Vbar i + L)) + (L / (Vbar i + L) ^ 2) * (q r * V r i) -
                  q r * ((L / (Vbar i + L) ^ 2) * Vbar i) := fun r => by ring
          simp_rw [hid_r, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ = Vbar i / (Vbar i + L) := by
          rw [hq1]; dsimp [Vbar]; ring
  calc
    (2 : ℝ) = ∑ r : Fin R, q r * (2 : ℝ) := by rw [← Finset.sum_mul, hq1, one_mul]
    _ ≤ ∑ r : Fin R, q r * ∑ i : Fin 4, (V r i / (V r i + L)) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hdet_lb r) (hq0 r))
    _ = ∑ i : Fin 4, ∑ r : Fin R, q r * (V r i / (V r i + L)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i : Fin 4, Vbar i / (Vbar i + L) := Finset.sum_le_sum (fun i _ => hsum_i i)

/-- `SF1`: Exact 4-site 4-label finite-width separation at `n = 4, D = 2, x = 1/2, u = 1/4, b = 1`:
1. The explicit partition `sf1Cell` partitions `Fin 16` into four size-4 cells with deterministic
   label `sf1LabDet`, achieving mean `|m_i| = 1/2` at all 4 sites and exact posterior powers
   `(1/2, 1/2, 3/8, 3/8)`.
2. With `H = (3 - 2√2)/4` (`t(1/2)`) and `J = (2 - √3)/4` (`t(3/8)`), the deterministic trace
   constraint `2 H / (H + L) + 2 J / (J + L) ≤ 2` holds iff `H * J ≤ L^2`, with explicit
   certified enclosure `0.05360317934095 < √(H*J) < 0.05360317934097 < 1/16`.
3. Public-coin shift randomization over `{0, 2}` achieves uniform `(1/2, 1/2, 1/2, 1/2)` and `L_pub = H`
   (`(1/4 + 1/16)^2 / (4 * 1/16) = 25/64 > 3/8` forbids `L = 1/16` deterministically). -/
theorem sf1_four_site_partition_and_coin_separation :
    (∀ m : Fin 4, (sf1Cell m).card = 4) ∧
    (∀ a : Fin 16, a ∈ sf1Cell (sf1LabDet a)) ∧
    (∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ → Disjoint (sf1Cell m₁) (sf1Cell m₂)) ∧
    (∀ i : Fin 4, (∑ m : Fin 4, |sf1CellSignSum m i| : ℚ) / 16 = 1 / 2) ∧
    ((∑ m : Fin 4, (sf1CellSignSum m 0) ^ 2 : ℚ) / 64 = 1 / 2 ∧
     (∑ m : Fin 4, (sf1CellSignSum m 1) ^ 2 : ℚ) / 64 = 1 / 2 ∧
     (∑ m : Fin 4, (sf1CellSignSum m 2) ^ 2 : ℚ) / 64 = 3 / 8 ∧
     (∑ m : Fin 4, (sf1CellSignSum m 3) ^ 2 : ℚ) / 64 = 3 / 8) ∧
    let H : ℝ := (3 - 2 * Real.sqrt 2) / 4
    let J : ℝ := (2 - Real.sqrt 3) / 4
    let L_det : ℝ := Real.sqrt (H * J)
    (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (1 / 2 - 1 / 4 : ℝ)) ^ 2 = H ∧
    (Real.sqrt (3 / 8 : ℝ) - Real.sqrt (3 / 8 - 1 / 4 : ℝ)) ^ 2 = J ∧
    0 < H ∧ H < J ∧
    (0.05360317934095 : ℝ) < L_det ∧ L_det < (0.05360317934097 : ℝ) ∧ L_det < 1 / 16 ∧
    (∀ L : ℝ, 0 < L → (2 * H / (H + L) + 2 * J / (J + L) ≤ 2 ↔ H * J ≤ L ^ 2)) ∧
    (∃ (v : Fin 4 → Fin 2 → ℝ) (r : Fin 4 → ℝ),
      (∀ i, (v i 0) ^ 2 + (v i 1) ^ 2 = 1) ∧
      (∀ i, 0 < r i) ∧
      let W : Fin 4 → ℝ := fun i => if i.1 < 2 then H else J
      ∀ i : Fin 4,
        (r i) ^ 2 * ∑ j ∈ Finset.univ.erase i, (W j / (r j) ^ 2) * (v j 0 * v i 0 + v j 1 * v i 1) ^ 2 = L_det) ∧
    (((1 / 4 + 1 / 16 : ℝ) ^ 2 / (4 * (1 / 16)) = 25 / 64) ∧ (3 / 8 : ℝ) < 25 / 64) := by
  have hcard : ∀ m : Fin 4, (sf1Cell m).card = 4 := by decide
  have hmem : ∀ a : Fin 16, a ∈ sf1Cell (sf1LabDet a) := by decide
  have hdisj : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ → Disjoint (sf1Cell m₁) (sf1Cell m₂) := by decide
  have habsZ : ∀ i : Fin 4, ∑ m : Fin 4, |sf1CellSignSum m i| = 8 := by decide
  have hpow0Z : ∑ m : Fin 4, (sf1CellSignSum m 0) ^ 2 = 32 := by decide
  have hpow1Z : ∑ m : Fin 4, (sf1CellSignSum m 1) ^ 2 = 32 := by decide
  have hpow2Z : ∑ m : Fin 4, (sf1CellSignSum m 2) ^ 2 = 24 := by decide
  have hpow3Z : ∑ m : Fin 4, (sf1CellSignSum m 3) ^ 2 = 24 := by decide
  have habs : ∀ i : Fin 4, (∑ m : Fin 4, |sf1CellSignSum m i| : ℚ) / 16 = 1 / 2 := by
    intro i
    have hz : ((∑ m : Fin 4, |sf1CellSignSum m i| : ℤ) : ℚ) = 8 := by exact_mod_cast habsZ i
    push_cast at hz
    rw [hz]; norm_num
  have hpow0 : (∑ m : Fin 4, (sf1CellSignSum m 0) ^ 2 : ℚ) / 64 = 1 / 2 := by
    have hz : ((∑ m : Fin 4, (sf1CellSignSum m 0) ^ 2 : ℤ) : ℚ) = 32 := by exact_mod_cast hpow0Z
    push_cast at hz; rw [hz]; norm_num
  have hpow1 : (∑ m : Fin 4, (sf1CellSignSum m 1) ^ 2 : ℚ) / 64 = 1 / 2 := by
    have hz : ((∑ m : Fin 4, (sf1CellSignSum m 1) ^ 2 : ℤ) : ℚ) = 32 := by exact_mod_cast hpow1Z
    push_cast at hz; rw [hz]; norm_num
  have hpow2 : (∑ m : Fin 4, (sf1CellSignSum m 2) ^ 2 : ℚ) / 64 = 3 / 8 := by
    have hz : ((∑ m : Fin 4, (sf1CellSignSum m 2) ^ 2 : ℤ) : ℚ) = 24 := by exact_mod_cast hpow2Z
    push_cast at hz; rw [hz]; norm_num
  have hpow3 : (∑ m : Fin 4, (sf1CellSignSum m 3) ^ 2 : ℚ) / 64 = 3 / 8 := by
    have hz : ((∑ m : Fin 4, (sf1CellSignSum m 3) ^ 2 : ℤ) : ℚ) = 24 := by exact_mod_cast hpow3Z
    push_cast at hz; rw [hz]; norm_num
  refine ⟨hcard, hmem, hdisj, habs, ⟨hpow0, hpow1, hpow2, hpow3⟩, ?_⟩
  dsimp only
  set H : ℝ := (3 - 2 * Real.sqrt 2) / 4
  set J : ℝ := (2 - Real.sqrt 3) / 4
  set L_det : ℝ := Real.sqrt (H * J)
  have hs2_lo : (1414213562373095 / 10 ^ 15 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1414213562373096 / 10 ^ 15 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_lo : (1732050807568877 / 10 ^ 15 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1732050807568878 / 10 ^ 15 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hH_pos : 0 < H := by dsimp [H]; linarith
  have hJ_pos : 0 < J := by dsimp [J]; linarith
  have hHJ_lt : H < J := by dsimp [H, J]; linarith
  have ht12 : (Real.sqrt (1 / 2 : ℝ) - Real.sqrt (1 / 2 - 1 / 4 : ℝ)) ^ 2 = H := by
    have hs12 : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hs14 : Real.sqrt (1 / 2 - 1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs12, hs14]; dsimp [H]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq2]
  have ht38 : (Real.sqrt (3 / 8 : ℝ) - Real.sqrt (3 / 8 - 1 / 4 : ℝ)) ^ 2 = J := by
    have hs38 : Real.sqrt (3 / 8 : ℝ) = Real.sqrt 6 / 4 := by
      rw [show (3 / 8 : ℝ) = 6 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hs18 : Real.sqrt (3 / 8 - 1 / 4 : ℝ) = Real.sqrt 2 / 4 := by
      rw [show (3 / 8 - 1 / 4 : ℝ) = 2 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [hs38, hs18, hs6]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [J]; nlinarith [hsq2, hsq3]
  have hH_lo : (3 - 2 * (1414213562373096 / 10 ^ 15 : ℝ)) / 4 < H := by dsimp [H]; linarith
  have hH_hi : H < (3 - 2 * (1414213562373095 / 10 ^ 15 : ℝ)) / 4 := by dsimp [H]; linarith
  have hJ_lo : (2 - (1732050807568878 / 10 ^ 15 : ℝ)) / 4 < J := by dsimp [J]; linarith
  have hJ_hi : J < (2 - (1732050807568877 / 10 ^ 15 : ℝ)) / 4 := by dsimp [J]; linarith
  have hprod_lo : (0.05360317934095 : ℝ) ^ 2 < H * J := by
    have h1 : ((3 - 2 * (1414213562373096 / 10 ^ 15 : ℝ)) / 4) *
        ((2 - (1732050807568878 / 10 ^ 15 : ℝ)) / 4) < H * J :=
      mul_lt_mul' hH_lo.le hJ_lo (by norm_num) hH_pos
    have h2 : (0.05360317934095 : ℝ) ^ 2 <
        ((3 - 2 * (1414213562373096 / 10 ^ 15 : ℝ)) / 4) *
        ((2 - (1732050807568878 / 10 ^ 15 : ℝ)) / 4) := by norm_num
    linarith
  have hprod_hi : H * J < (0.05360317934097 : ℝ) ^ 2 := by
    have h1 : H * J < ((3 - 2 * (1414213562373095 / 10 ^ 15 : ℝ)) / 4) *
        ((2 - (1732050807568877 / 10 ^ 15 : ℝ)) / 4) :=
      mul_lt_mul hH_hi hJ_hi.le hJ_pos (by norm_num)
    have h2 : ((3 - 2 * (1414213562373095 / 10 ^ 15 : ℝ)) / 4) *
        ((2 - (1732050807568877 / 10 ^ 15 : ℝ)) / 4) <
        (0.05360317934097 : ℝ) ^ 2 := by norm_num
    linarith
  have hL_lo : (0.05360317934095 : ℝ) < L_det := Real.lt_sqrt_of_sq_lt hprod_lo
  have hL_hi : L_det < (0.05360317934097 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr hprod_hi
  have hL_lt16 : L_det < 1 / 16 := by linarith
  have htrace : ∀ L : ℝ, 0 < L → (2 * H / (H + L) + 2 * J / (J + L) ≤ 2 ↔ H * J ≤ L ^ 2) := by
    intro L hL
    have hHL : 0 < H + L := by linarith
    have hJL : 0 < J + L := by linarith
    have hid : 2 * H / (H + L) + 2 * J / (J + L) - 2 =
        2 * (H * J - L ^ 2) / ((H + L) * (J + L)) := by
      field_simp [hHL.ne', hJL.ne']; ring
    constructor
    · intro hle
      have hnonpos : 2 * (H * J - L ^ 2) / ((H + L) * (J + L)) ≤ 0 := by linarith [hid]
      have hmul := mul_nonpos_of_nonpos_of_nonneg hnonpos (mul_pos hHL hJL).le
      rw [div_mul_cancel₀ _ (mul_pos hHL hJL).ne'] at hmul
      linarith
    · intro hle
      have hnum : 2 * (H * J - L ^ 2) ≤ 0 := by linarith
      have hdiv : 2 * (H * J - L ^ 2) / ((H + L) * (J + L)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hHL hJL).le
      linarith [hid]
  have hwit : ∃ (v : Fin 4 → Fin 2 → ℝ) (r : Fin 4 → ℝ),
      (∀ i, (v i 0) ^ 2 + (v i 1) ^ 2 = 1) ∧
      (∀ i, 0 < r i) ∧
      let W : Fin 4 → ℝ := fun i => if i.1 < 2 then H else J
      ∀ i : Fin 4,
        (r i) ^ 2 * ∑ j ∈ Finset.univ.erase i, (W j / (r j) ^ 2) * (v j 0 * v i 0 + v j 1 * v i 1) ^ 2 = L_det := by
    let d : ℝ := Real.sqrt (Real.sqrt (H / J))
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hH_pos hJ_pos))
    have hd2 : d ^ 2 = Real.sqrt (H / J) := Real.sq_sqrt (Real.sqrt_nonneg _)
    refine ⟨fun i k => if (i.1 % 2 = 0 ∧ k.1 = 0) ∨ (i.1 % 2 = 1 ∧ k.1 = 1) then 1 else 0,
      fun i => if i.1 < 2 then d else 1, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> simp [hd_pos]
    · dsimp only
      have hmul_J : Real.sqrt (H / J) * J = L_det := by
        dsimp [L_det]
        refine ((Real.sqrt_eq_iff_eq_sq (mul_pos hH_pos hJ_pos).le
          (mul_nonneg (Real.sqrt_nonneg _) hJ_pos.le)).mpr ?_).symm
        rw [mul_pow, Real.sq_sqrt (div_pos hH_pos hJ_pos).le]
        field_simp [hJ_pos.ne']
      have hdiv_H : H / Real.sqrt (H / J) = L_det := by
        dsimp [L_det]
        refine ((Real.sqrt_eq_iff_eq_sq (mul_pos hH_pos hJ_pos).le
          (div_nonneg hH_pos.le (Real.sqrt_nonneg _))).mpr ?_).symm
        rw [div_pow, Real.sq_sqrt (div_pos hH_pos hJ_pos).le]
        field_simp [hH_pos.ne', hJ_pos.ne']
      have hadd1 : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
      have hadd2 : ∀ a b : ℝ, a + b - b = a := fun a b => by ring
      intro i
      fin_cases i <;>
        (rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four];
         simp [Fin.isValue, hadd1, hadd2, hd2, hmul_J, hdiv_H])
  refine ⟨ht12, ht38, hH_pos, hHJ_lt, hL_lo, hL_hi, hL_lt16, htrace, hwit, by norm_num⟩

end FiniteWidthSF1

/-! ## Section 2: Exact 60,000,000-Sign Separation (`SF2a`, `SF2b`, `SF2`) -/

section FiniteWidthSF2

/-- Explicit sum of first `N` odd terms `2 * ∑_{j < N} r^(2j+1) / (2j+1)`. -/
noncomputable def oddLogPartial (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | N + 1 => oddLogPartial r N + 2 * r ^ (2 * N + 1) / (2 * N + 1 : ℝ)

lemma oddLogPartial_eq_sum (r : ℝ) (N : ℕ) :
    oddLogPartial r N = 2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
  induction N with
  | zero => simp [oddLogPartial]
  | succ k ih =>
    rw [oddLogPartial, ih, Finset.sum_range_succ, mul_add]
    ring

/-- Certified rational enclosure for `log 2` using `r = 1/3`, `N = 13`. -/
lemma log_two_certified :
    let lo : ℝ := oddLogPartial (1 / 3) 13
    let hi : ℝ := oddLogPartial (1 / 3) 13 +
      2 * (1 / 3 : ℝ) ^ 27 / (27 * (1 - (1 / 3 : ℝ) ^ 2))
    lo ≤ Real.log 2 ∧ Real.log 2 ≤ hi := by
  have hb := log_one_plus_div_sub_bounds (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 13
  rw [show ((1 + (1 / 3 : ℝ)) / (1 - 1 / 3)) = 2 by norm_num] at hb
  rw [← oddLogPartial_eq_sum] at hb
  convert hb using 2
  norm_num

/-- Certified rational enclosure for `log (3 / 2)` using `r = 1/5`, `N = 9`. -/
lemma log_three_halves_certified :
    let lo : ℝ := oddLogPartial (1 / 5) 9
    let hi : ℝ := oddLogPartial (1 / 5) 9 +
      2 * (1 / 5 : ℝ) ^ 19 / (19 * (1 - (1 / 5 : ℝ) ^ 2))
    lo ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ hi := by
  have hb := log_one_plus_div_sub_bounds (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 9
  rw [show ((1 + (1 / 5 : ℝ)) / (1 - 1 / 5)) = 3 / 2 by norm_num] at hb
  rw [← oddLogPartial_eq_sum] at hb
  convert hb using 2
  norm_num

/-- Certified rational enclosure for `log (234375 / 131072)` using `r = 103303 / 365447`, `N = 5`. -/
lemma log_ratio_60m_certified :
    let r : ℝ := 103303 / 365447
    let lo : ℝ := oddLogPartial r 5
    let hi : ℝ := oddLogPartial r 5 +
      2 * r ^ 11 / (11 * (1 - r ^ 2))
    lo ≤ Real.log (234375 / 131072) ∧ Real.log (234375 / 131072) ≤ hi := by
  have hb := log_one_plus_div_sub_bounds (r := (103303 / 365447 : ℝ)) (by norm_num) (by norm_num) 5
  rw [show ((1 + (103303 / 365447 : ℝ)) / (1 - 103303 / 365447)) = 234375 / 131072 by norm_num] at hb
  rw [← oddLogPartial_eq_sum] at hb
  convert hb using 2
  norm_num

/-- `SF2a`: Certified gap `-0.314 < K ln 2 - n P - (1/2) ln n < -0.313` at
`n = 60,000,000`, `K = 11,323,325`, `P = phiCap (1/2) = (3/4) ln 3 - ln 2`. -/
theorem sf2a_sixty_million_certified_gap :
    let n : ℕ := 60000000
    let K : ℕ := 11323325
    let P : ℝ := phiCap (1 / 2)
    (-0.314 : ℝ) < (K : ℝ) * Real.log 2 - (n : ℝ) * P - (1 / 2 : ℝ) * Real.log (n : ℝ) ∧
      (K : ℝ) * Real.log 2 - (n : ℝ) * P - (1 / 2 : ℝ) * Real.log (n : ℝ) < (-0.313 : ℝ) := by
  intro n K P
  have hP_eq : P = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    dsimp [P]
    rw [phiCap_eq_binKL_half (by norm_num) (by norm_num)]
    unfold binKL
    have hid : (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 := by norm_num
    have hid2 : 1 - (3 / 4 : ℝ) = 1 / 4 := by norm_num
    have hid3 : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
    have hid4 : (1 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [hid, hid2, hid3, hid4, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hlog3_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlogn_eq : Real.log (n : ℝ) = 25 * Real.log 2 + Real.log (234375 / 131072) := by
    have h60 : (n : ℝ) = (2 : ℝ) ^ 25 * (234375 / 131072) := by dsimp [n]; norm_num
    rw [h60, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rcases log_two_certified with ⟨hl2_lo, hl2_hi⟩
  rcases log_three_halves_certified with ⟨hl32_lo, hl32_hi⟩
  rcases log_ratio_60m_certified with ⟨hlr_lo, hlr_hi⟩
  have hgap_eq : (K : ℝ) * Real.log 2 - (n : ℝ) * P - (1 / 2 : ℝ) * Real.log (n : ℝ) =
      ((K : ℝ) + (n : ℝ) / 4 - 25 / 2) * Real.log 2 -
        (3 / 4 * (n : ℝ)) * Real.log (3 / 2) - (1 / 2 : ℝ) * Real.log (234375 / 131072) := by
    rw [hP_eq, hlog3_eq, hlogn_eq]; ring
  rw [hgap_eq]
  dsimp only [n, K]
  set L2 := oddLogPartial (1 / 3) 13
  set U2 := oddLogPartial (1 / 3) 13 + 2 * (1 / 3 : ℝ) ^ 27 / (27 * (1 - (1 / 3 : ℝ) ^ 2))
  set L32 := oddLogPartial (1 / 5) 9
  set U32 := oddLogPartial (1 / 5) 9 + 2 * (1 / 5 : ℝ) ^ 19 / (19 * (1 - (1 / 5 : ℝ) ^ 2))
  set Lr := oddLogPartial (103303 / 365447) 5
  set Ur := oddLogPartial (103303 / 365447) 5 +
    2 * (103303 / 365447 : ℝ) ^ 11 / (11 * (1 - (103303 / 365447 : ℝ) ^ 2))
  have hlo_num : (-0.314 : ℝ) <
      ((11323325 : ℝ) + (60000000 : ℝ) / 4 - 25 / 2) * L2 -
        (3 / 4 * (60000000 : ℝ)) * U32 - (1 / 2 : ℝ) * Ur := by
    simp only [L2, U32, Ur, oddLogPartial]; norm_num
  have hhi_num :
      ((11323325 : ℝ) + (60000000 : ℝ) / 4 - 25 / 2) * U2 -
        (3 / 4 * (60000000 : ℝ)) * L32 - (1 / 2 : ℝ) * Lr < (-0.313 : ℝ) := by
    simp only [U2, L32, Lr, oddLogPartial]; norm_num
  constructor <;> nlinarith

/-- Stirling remainder `A l = ln (l!) - (l + 1/2) ln l + l` for `1 ≤ l`. -/
noncomputable def stirlingRem (l : ℕ) : ℝ :=
  Real.log (Nat.factorial l) - ((l : ℝ) + 1 / 2) * Real.log (l : ℝ) + (l : ℝ)

/-- Exponential Taylor partial sum `∑_{k ≤ n} x^k / k!` matching `UMT1.exp_taylor_bounds`. -/
noncomputable def expTaylorSum (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => expTaylorSum x n + x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)

lemma expTaylorSum_eq (x : ℝ) (n : ℕ) :
    expTaylorSum x n = ∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ) := by
  induction n with
  | zero => simp [expTaylorSum]
  | succ k ih => rw [expTaylorSum, ih, ← Finset.sum_range_succ]

/-- `SF2b`: Tilted first-moment bound, single-site log-MGF drop `≤ J_0 - 1/40000` outside
`[0.53, 0.57]`, chain spacing `w = 1.06`, and monotone Stirling remainder
`0 ≤ A_l - A_{l+1} ≤ 1 / (12 l (l + 1))`. -/
theorem sf2b_tilted_first_moment_and_stirling :
    (∀ {m : ℕ} (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (S : Fin m → ℝ) → (q : ℝ) →
      ∑ i : Fin m, p i * max 0 (S i - q) ≤ Real.exp (-q) * ∑ i : Fin m, p i * Real.exp (S i)) ∧
    (let theta : ℝ := Real.log 3 / 2
     let P : ℝ := phiCap (1 / 2)
     let J0 : ℝ := theta / 4 - P
     let F : ℝ → ℝ := fun t => Real.log (Real.cosh t) - t ^ 2 / (4 * theta)
     (∀ t : ℝ, F t ≤ J0) ∧
     (∀ t : ℝ, |t| ≤ 0.53 ∨ 0.57 ≤ |t| → F t ≤ J0 - 1 / 40000)) ∧
    ((1.06 : ℝ) ^ 2 / 4 = 2809 / 10000) ∧
    (∀ l : ℕ, 1 ≤ l →
      0 ≤ stirlingRem l - stirlingRem (l + 1) ∧
      stirlingRem l - stirlingRem (l + 1) ≤ 1 / (12 * (l : ℝ) * ((l : ℝ) + 1))) := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · intro m p hp S q
    have hpt : ∀ i : Fin m, p i * max 0 (S i - q) ≤ p i * (Real.exp (-q) * Real.exp (S i)) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      rw [← Real.exp_add]
      have h1 : (0 : ℝ) ≤ Real.exp (-q + S i) := (Real.exp_pos _).le
      have h2 : S i - q ≤ Real.exp (-q + S i) := by
        linarith [Real.add_one_le_exp (-q + S i)]
      exact max_le h1 h2
    calc
      ∑ i : Fin m, p i * max 0 (S i - q)
          ≤ ∑ i : Fin m, p i * (Real.exp (-q) * Real.exp (S i)) := Finset.sum_le_sum (fun i _ => hpt i)
      _ = Real.exp (-q) * ∑ i : Fin m, p i * Real.exp (S i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
  · dsimp only
    set theta : ℝ := Real.log 3 / 2
    set P : ℝ := phiCap (1 / 2)
    set J0 : ℝ := theta / 4 - P
    set F : ℝ → ℝ := fun t => Real.log (Real.cosh t) - t ^ 2 / (4 * theta)
    have hl2_b := log_two_certified
    have hl32_b := log_three_halves_certified
    have hlog3_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hP_eq : P = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
      dsimp [P]; rw [phiCap_eq_binKL_half (by norm_num) (by norm_num)]
      unfold binKL
      rw [show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num,
        show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num,
        show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num,
        show (1 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    have hth_pos : 0 < theta := by
      dsimp [theta]; exact div_pos (Real.log_pos (by norm_num)) two_pos
    have hF_even : ∀ t : ℝ, F (-t) = F t := by
      intro t; dsimp [F]; rw [Real.cosh_neg]; ring
    have hexp_th : Real.exp theta = Real.sqrt 3 := by
      dsimp [theta]
      have : Real.log 3 / 2 = Real.log 3 * (1 / 2 : ℝ) := by ring
      rw [this, Real.exp_mul, Real.exp_log (by norm_num), Real.sqrt_eq_rpow]
    have hF_at_th : F theta = J0 := by
      have hcosh : Real.cosh theta = 2 / Real.sqrt 3 := by
        rw [Real.cosh_eq, Real.exp_neg, hexp_th]
        have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        field_simp [hpos3.ne']; nlinarith [hs3]
      dsimp [F, J0]
      rw [hcosh, Real.log_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
        Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
      have hth_sq : theta ^ 2 / (4 * theta) = theta / 4 := by field_simp [hth_pos.ne']
      rw [hth_sq, hP_eq]
      ring
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (Real.tanh t - t / (2 * theta)) t := by
      intro t
      have hcosh : HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh t
      have hlog := hcosh.log (Real.cosh_pos t).ne'
      have hq := (hasDerivAt_pow 2 t).div_const (4 * theta)
      convert hlog.fun_sub hq using 1
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hth_pos.ne', (Real.cosh_pos t).ne']; ring
    have hderiv_tanh : ∀ y : ℝ, HasDerivAt Real.tanh (1 / (Real.cosh y) ^ 2) y := by
      intro y
      have ht : Real.tanh = fun z : ℝ => Real.sinh z / Real.cosh z :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [ht]
      have hd := (Real.hasDerivAt_sinh y).fun_div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
      convert hd using 1
      have hsq : Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y = 1 := by
        rw [Real.cosh_eq, Real.sinh_eq]
        have hmul : Real.exp y * Real.exp (-y) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [hmul]
      rw [hsq]
    have htanh_th : Real.tanh theta = 1 / 2 := by
      rw [Real.tanh_eq, Real.exp_neg, hexp_th]
      have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp [hpos3.ne']; nlinarith [hs3]
    have hsinh_pos : ∀ {y : ℝ}, 0 < y → 0 < Real.sinh y := by
      intro y hy; rw [Real.sinh_eq]
      have : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hy
      have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hstrict_anti_cosh_inv : StrictAntiOn (fun y : ℝ => 1 / (Real.cosh y) ^ 2) (Set.Ici 0) := by
      intro a ha b _ hab
      have hca : 0 < Real.cosh a := Real.cosh_pos a
      have hlt_cosh : Real.cosh a < Real.cosh b := by
        have hd : ∀ x : ℝ, HasDerivAt Real.cosh (Real.sinh x) x := Real.hasDerivAt_cosh
        have hm := strictMonoOn_of_hasDerivWithinAt_pos (f' := Real.sinh) (convex_Icc a b)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).hasDerivWithinAt)
          (fun x hx => by
            have hx' : a < x := (by simpa [interior_Icc] using hx : x ∈ Set.Ioo a b).1
            exact hsinh_pos (lt_of_le_of_lt ha hx'))
        exact hm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
      exact div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos hca) (sq_lt_sq' (by linarith [Real.cosh_pos b]) hlt_cosh)
    have hF'_pos_left : ∀ {t : ℝ}, 0 < t → t < theta → 0 < Real.tanh t - t / (2 * theta) := by
      intro t ht0 ht_th
      have h1 : ∃ c1 ∈ Set.Ioo 0 t, 1 / (Real.cosh c1) ^ 2 = (Real.tanh t - Real.tanh 0) / (t - 0) :=
        exists_hasDerivAt_eq_slope Real.tanh _ ht0
          (fun x _ => (hderiv_tanh x).continuousAt.continuousWithinAt)
          (fun x _ => hderiv_tanh x)
      have h2 : ∃ c2 ∈ Set.Ioo t theta, 1 / (Real.cosh c2) ^ 2 = (Real.tanh theta - Real.tanh t) / (theta - t) :=
        exists_hasDerivAt_eq_slope Real.tanh _ ht_th
          (fun x _ => (hderiv_tanh x).continuousAt.continuousWithinAt)
          (fun x _ => hderiv_tanh x)
      rcases h1 with ⟨c1, hc1, hs1⟩
      rcases h2 with ⟨c2, hc2, hs2⟩
      rw [Real.tanh_zero, sub_zero, sub_zero] at hs1
      rw [htanh_th] at hs2
      have hc12 : 1 / (Real.cosh c2) ^ 2 < 1 / (Real.cosh c1) ^ 2 :=
        hstrict_anti_cosh_inv (Set.mem_Ici.mpr hc1.1.le)
          (Set.mem_Ici.mpr (lt_trans hc1.1 (lt_trans hc1.2 hc2.1)).le)
          (lt_trans hc1.2 hc2.1)
      have hcmp : (1 / 2 - Real.tanh t) / (theta - t) < Real.tanh t / t := by
        rw [← hs1, ← hs2]; exact hc12
      rw [div_lt_div_iff₀ (sub_pos.mpr ht_th) ht0] at hcmp
      have : t / 2 < theta * Real.tanh t := by nlinarith
      rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 2 * theta)]
      linarith
    have hF'_neg_right : ∀ {t : ℝ}, theta < t → Real.tanh t - t / (2 * theta) < 0 := by
      intro t hth_t
      have h1 : ∃ c1 ∈ Set.Ioo 0 theta, 1 / (Real.cosh c1) ^ 2 = (Real.tanh theta - Real.tanh 0) / (theta - 0) :=
        exists_hasDerivAt_eq_slope Real.tanh _ hth_pos
          (fun x _ => (hderiv_tanh x).continuousAt.continuousWithinAt)
          (fun x _ => hderiv_tanh x)
      have h2 : ∃ c2 ∈ Set.Ioo theta t, 1 / (Real.cosh c2) ^ 2 = (Real.tanh t - Real.tanh theta) / (t - theta) :=
        exists_hasDerivAt_eq_slope Real.tanh _ hth_t
          (fun x _ => (hderiv_tanh x).continuousAt.continuousWithinAt)
          (fun x _ => hderiv_tanh x)
      rcases h1 with ⟨c1, hc1, hs1⟩
      rcases h2 with ⟨c2, hc2, hs2⟩
      rw [Real.tanh_zero, sub_zero, sub_zero, htanh_th] at hs1
      rw [htanh_th] at hs2
      have hc12 : 1 / (Real.cosh c2) ^ 2 < 1 / (Real.cosh c1) ^ 2 :=
        hstrict_anti_cosh_inv (Set.mem_Ici.mpr hc1.1.le)
          (Set.mem_Ici.mpr (lt_trans hc1.1 (lt_trans hc1.2 hc2.1)).le)
          (lt_trans hc1.2 hc2.1)
      have hcmp : (Real.tanh t - 1 / 2) / (t - theta) < (1 / 2) / theta := by
        rw [← hs1, ← hs2]; exact hc12
      rw [div_lt_div_iff₀ (sub_pos.mpr hth_t) hth_pos] at hcmp
      rw [sub_neg, lt_div_iff₀ (by positivity : 0 < 2 * theta)]
      nlinarith
    have hF_mono_left : MonotoneOn F (Set.Icc 0 theta) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.tanh t - t / (2 * theta))
        (convex_Icc 0 theta) (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hF_deriv t).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Ioo 0 theta := by simpa [interior_Icc] using ht
      exact (hF'_pos_left ht'.1 ht'.2).le
    have hF_anti_right : AntitoneOn F (Set.Ici theta) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => Real.tanh t - t / (2 * theta))
        (convex_Ici theta) (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hF_deriv t).hasDerivWithinAt) ?_
      intro t ht
      have ht' : theta < t := by simpa [interior_Ici] using ht
      exact (hF'_neg_right ht').le
    have hF_le_J0 : ∀ t : ℝ, F t ≤ J0 := by
      intro t
      have ha : F |t| = F t := by
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht, hF_even]
      rw [← ha, ← hF_at_th]
      rcases le_total |t| theta with hle | hge
      · exact hF_mono_left ⟨abs_nonneg t, hle⟩ ⟨hth_pos.le, le_rfl⟩ hle
      · exact hF_anti_right (le_rfl : theta ∈ Set.Ici theta) hge hge
    have hth_lo : (0.549306 : ℝ) < theta := by
      dsimp [theta]; rw [hlog3_eq]
      have hnum : (1.098612 : ℝ) < oddLogPartial (1 / 3) 13 + oddLogPartial (1 / 5) 9 := by
        simp only [oddLogPartial]; norm_num
      linarith [hl2_b.1, hl32_b.1]
    have hth_hi : theta < (0.549307 : ℝ) := by
      dsimp [theta]; rw [hlog3_eq]
      have hnum : oddLogPartial (1 / 3) 13 +
          2 * (1 / 3 : ℝ) ^ 27 / (27 * (1 - (1 / 3 : ℝ) ^ 2)) +
          (oddLogPartial (1 / 5) 9 + 2 * (1 / 5 : ℝ) ^ 19 / (19 * (1 - (1 / 5 : ℝ) ^ 2))) <
          (1.098614 : ℝ) := by
        simp only [oddLogPartial]; norm_num
      linarith [hl2_b.2, hl32_b.2]
    have hJ0_lo : (0.006514 : ℝ) < J0 := by
      dsimp [J0]; rw [hP_eq]
      have hid : theta / 4 - ((3 / 4 : ℝ) * Real.log 3 - Real.log 2) =
          Real.log 2 - (5 / 8 : ℝ) * (Real.log 2 + Real.log (3 / 2)) := by
        dsimp [theta]; rw [hlog3_eq]; ring
      rw [hid]
      have hnum : (0.006514 : ℝ) < oddLogPartial (1 / 3) 13 - (5 / 8 : ℝ) *
          (oddLogPartial (1 / 3) 13 + 2 * (1 / 3 : ℝ) ^ 27 / (27 * (1 - (1 / 3 : ℝ) ^ 2)) +
           oddLogPartial (1 / 5) 9 + 2 * (1 / 5 : ℝ) ^ 19 / (19 * (1 - (1 / 5 : ℝ) ^ 2))) := by
        simp only [oddLogPartial]; norm_num
      linarith [hl2_b.1, hl2_b.2, hl32_b.2]
    have hF_eval_ub : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (cosh_hi : ℝ), Real.cosh t ≤ cosh_hi →
        1 ≤ cosh_hi →
        let r : ℝ := (cosh_hi - 1) / (cosh_hi + 1)
        F t ≤ oddLogPartial r 3 + 2 * r ^ 7 / (7 * (1 - r ^ 2)) - t ^ 2 / (4 * theta) := by
      intro t _ _ cosh_hi hc_le hc1 r
      have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have hr1 : r < 1 := (div_lt_one (by linarith : 0 < cosh_hi + 1)).mpr (by linarith)
      have hlog := log_one_plus_div_sub_bounds hr0 hr1 3
      have hid : (1 + r) / (1 - r) = cosh_hi := by
        dsimp [r]; field_simp [(by linarith : cosh_hi + 1 ≠ 0)]; ring
      rw [hid, ← oddLogPartial_eq_sum] at hlog
      have hlc : Real.log (Real.cosh t) ≤ Real.log cosh_hi :=
        Real.log_le_log (Real.cosh_pos t) hc_le
      dsimp [F]; linarith
    have hcosh_53 : Real.cosh 0.53 ≤ 1.14377 := by
      have heb := exp_taylor_bounds (x := (0.53 : ℝ)) (by norm_num) (by norm_num) (n := 9) (by norm_num)
      have hs_eq : ∑ k ∈ Finset.range 9, (0.53 : ℝ) ^ k / (Nat.factorial k : ℝ) =
          expTaylorSum 0.53 8 := (expTaylorSum_eq 0.53 8).symm
      rw [hs_eq] at heb
      have he_lo : (1.698932 : ℝ) ≤ Real.exp 0.53 := by
        have h1 : (1.698932 : ℝ) ≤ expTaylorSum 0.53 8 := by
          simp only [expTaylorSum, Nat.factorial]; norm_num
        linarith only [heb.1, h1]
      have he_hi : Real.exp 0.53 ≤ (1.698933 : ℝ) := by
        have h1 : expTaylorSum 0.53 8 + (0.53 : ℝ) ^ 9 * (9 + 1 : ℝ) / ((Nat.factorial 9 : ℝ) * 9) ≤
            (1.698933 : ℝ) := by
          simp only [expTaylorSum, Nat.factorial]; norm_num
        linarith only [heb.2, h1]
      rw [Real.cosh_eq, Real.exp_neg]
      have hinv : (Real.exp 0.53)⁻¹ ≤ (1.698932 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he_lo
      have hnum_c53 : ((1.698933 : ℝ) + (1.698932 : ℝ)⁻¹) / 2 ≤ 1.14377 := by norm_num
      linarith only [hinv, he_hi, hnum_c53]
    have hcosh_57 : Real.cosh 0.57 ≤ 1.16690 := by
      have heb := exp_taylor_bounds (x := (0.57 : ℝ)) (by norm_num) (by norm_num) (n := 9) (by norm_num)
      have hs_eq : ∑ k ∈ Finset.range 9, (0.57 : ℝ) ^ k / (Nat.factorial k : ℝ) =
          expTaylorSum 0.57 8 := (expTaylorSum_eq 0.57 8).symm
      rw [hs_eq] at heb
      have he_lo : (1.768267 : ℝ) ≤ Real.exp 0.57 := by
        have h1 : (1.768267 : ℝ) ≤ expTaylorSum 0.57 8 := by
          simp only [expTaylorSum, Nat.factorial]; norm_num
        linarith only [heb.1, h1]
      have he_hi : Real.exp 0.57 ≤ (1.768268 : ℝ) := by
        have h1 : expTaylorSum 0.57 8 + (0.57 : ℝ) ^ 9 * (9 + 1 : ℝ) / ((Nat.factorial 9 : ℝ) * 9) ≤
            (1.768268 : ℝ) := by
          simp only [expTaylorSum, Nat.factorial]; norm_num
        linarith only [heb.2, h1]
      rw [Real.cosh_eq, Real.exp_neg]
      have hinv : (Real.exp 0.57)⁻¹ ≤ (1.768267 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he_lo
      have hnum_c57 : ((1.768268 : ℝ) + (1.768267 : ℝ)⁻¹) / 2 ≤ 1.16690 := by norm_num
      linarith only [hinv, he_hi, hnum_c57]
    have hF_53 : F 0.53 ≤ J0 - 1 / 40000 := by
      have h1 := hF_eval_ub 0.53 (by norm_num) (by norm_num) 1.14377 hcosh_53 (by norm_num)
      dsimp only at h1
      have hth_inv : (0.53 : ℝ) ^ 2 / (4 * 0.549307) ≤ (0.53 : ℝ) ^ 2 / (4 * theta) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hth_hi])
      have hnum : oddLogPartial ((1.14377 - 1) / (1.14377 + 1)) 3 +
          2 * ((1.14377 - 1) / (1.14377 + 1) : ℝ) ^ 7 /
            (7 * (1 - ((1.14377 - 1) / (1.14377 + 1)) ^ 2)) -
          (0.53 : ℝ) ^ 2 / (4 * 0.549307) ≤ 0.006514 - 1 / 40000 := by
        simp only [oddLogPartial]; norm_num
      linarith only [h1, hth_inv, hnum, hJ0_lo]
    have hF_57 : F 0.57 ≤ J0 - 1 / 40000 := by
      have h1 := hF_eval_ub 0.57 (by norm_num) (by norm_num) 1.16690 hcosh_57 (by norm_num)
      dsimp only at h1
      have hth_inv : (0.57 : ℝ) ^ 2 / (4 * 0.549307) ≤ (0.57 : ℝ) ^ 2 / (4 * theta) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hth_hi])
      have hnum : oddLogPartial ((1.16690 - 1) / (1.16690 + 1)) 3 +
          2 * ((1.16690 - 1) / (1.16690 + 1) : ℝ) ^ 7 /
            (7 * (1 - ((1.16690 - 1) / (1.16690 + 1)) ^ 2)) -
          (0.57 : ℝ) ^ 2 / (4 * 0.549307) ≤ 0.006514 - 1 / 40000 := by
        simp only [oddLogPartial]; norm_num
      linarith only [h1, hth_inv, hnum, hJ0_lo]
    refine ⟨hF_le_J0, fun t ht => ?_⟩
    have ha : F |t| = F t := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hF_even]
    change F t ≤ J0 - 1 / 40000
    rw [← ha]
    rcases ht with hle | hge
    · exact le_trans (hF_mono_left ⟨abs_nonneg t, by linarith only [hle, hth_lo]⟩
        ⟨by norm_num, by linarith only [hth_lo]⟩ hle) hF_53
    · exact le_trans (hF_anti_right (show theta ≤ 0.57 by linarith only [hth_hi])
        (show theta ≤ |t| by linarith only [hth_hi, hge]) hge) hF_57
  · intro l hl
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    have hdiff : stirlingRem l - stirlingRem (l + 1) =
        ((l : ℝ) + 1 / 2) * Real.log (((l : ℝ) + 1) / (l : ℝ)) - 1 := by
      unfold stirlingRem
      push_cast
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hl1_pos.ne' hfac_pos.ne', Real.log_div hl1_pos.ne' hl_pos.ne']
      ring
    rw [hdiff]
    set r : ℝ := 1 / (2 * (l : ℝ) + 1)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := by
      dsimp [r]; rw [div_lt_one (by linarith)]; linarith
    have hb := log_one_plus_div_sub_bounds hr0 hr1 1
    norm_num at hb
    have hid : (1 + r) / (1 - r) = ((l : ℝ) + 1) / (l : ℝ) := by
      dsimp [r]; field_simp [(by linarith : 2 * (l : ℝ) + 1 ≠ 0), hl_pos.ne']; ring
    have htail : 2 * r ^ 3 / (3 * (1 - r ^ 2)) =
        1 / (6 * (l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1)) := by
      have hne1 : 2 * (l : ℝ) + 1 ≠ 0 := by linarith
      have hid_r : 1 - r ^ 2 = 4 * (l : ℝ) * ((l : ℝ) + 1) / (2 * (l : ℝ) + 1) ^ 2 := by
        dsimp [r]; field_simp [hne1]; ring
      rw [hid_r]
      dsimp [r]
      field_simp [hne1, hl_pos.ne', hl1_pos.ne']
      ring
    rw [hid, htail] at hb
    have h1 : ((l : ℝ) + 1 / 2) * (2 * r) = 1 := by
      dsimp [r]; field_simp [(by linarith : 2 * (l : ℝ) + 1 ≠ 0)]
    have h2 : ((l : ℝ) + 1 / 2) * (2 * r + 1 / (6 * (l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1))) - 1 =
        1 / (12 * (l : ℝ) * ((l : ℝ) + 1)) := by
      dsimp [r]; field_simp [(by linarith : 2 * (l : ℝ) + 1 ≠ 0), hl_pos.ne', hl1_pos.ne']; ring
    constructor
    · have := mul_le_mul_of_nonneg_left hb.1 (by linarith : 0 ≤ (l : ℝ) + 1 / 2)
      linarith [h1]
    · have := mul_le_mul_of_nonneg_left hb.2 (by linarith : 0 ≤ (l : ℝ) + 1 / 2)
      linarith [h2]

/-- `SF2`: Exact 60,000,000-sign converse at `N ≤ 2^(K-1)` (using `SF2a`) and deterministic
`2^K`-label existence from a finite tilted expectation margin (`SF2b`). -/
theorem sf2_finite_width_converse_and_achievability :
    (let n : ℕ := 60000000
     let K : ℕ := 11323325
     let P : ℝ := phiCap (1 / 2)
     ∀ N : ℕ, 1 ≤ N → N ≤ 2 ^ (K - 1) →
       (N : ℝ) * Real.exp (1 - (n : ℝ) * P) / Real.sqrt (n : ℝ) < 1) ∧
    (∀ {M : ℕ}, 0 < M → ∀ (S : Fin M → ℝ) (q : ℝ),
      (∑ m : Fin M, Real.exp (S m - q)) / (M : ℝ) < 1 →
      ∃ m : Fin M, S m < q) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    intro N hN1 hNK
    have hn_pos : (0 : ℝ) < (60000000 : ℝ) := by norm_num
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hlhs_pos : 0 < (N : ℝ) * Real.exp (1 - (60000000 : ℝ) * phiCap (1 / 2)) /
        Real.sqrt (60000000 : ℝ) := by positivity
    have hlog_lhs : Real.log ((N : ℝ) * Real.exp (1 - (60000000 : ℝ) * phiCap (1 / 2)) /
        Real.sqrt (60000000 : ℝ)) < 0 := by
      rw [Real.log_div (mul_pos hN_pos (Real.exp_pos _)).ne' (Real.sqrt_pos.mpr hn_pos).ne',
        Real.log_mul hN_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.sqrt_eq_rpow,
        Real.log_rpow hn_pos]
      have hN_log : Real.log (N : ℝ) ≤ ((11323325 : ℝ) - 1) * Real.log 2 := by
        have hle : (N : ℝ) ≤ (2 : ℝ) ^ (11323325 - 1 : ℕ) := by exact_mod_cast hNK
        have := Real.log_le_log hN_pos hle
        rw [Real.log_pow] at this
        norm_num at this ⊢
        exact this
      have hgap := sf2a_sixty_million_certified_gap.2
      have hl2 : (0.693 : ℝ) < Real.log 2 := by
        have := log_two_certified.1
        have hnum : (0.693 : ℝ) < oddLogPartial (1 / 3) 13 := by
          simp only [oddLogPartial]; norm_num
        linarith
      linarith
    have hn_cast : ((60000000 : ℕ) : ℝ) = (60000000 : ℝ) := by norm_num
    rw [hn_cast, ← Real.exp_log hlhs_pos]
    exact Real.exp_lt_one_iff.mpr hlog_lhs
  · intro M hM S q hexp
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [div_lt_one hM_pos] at hexp
    by_contra hnone
    have hge : ∀ m : Fin M, q ≤ S m := fun m => not_lt.mp (fun hm => hnone ⟨m, hm⟩)
    have h1 : ∀ m : Fin M, (1 : ℝ) ≤ Real.exp (S m - q) := fun m => by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact sub_nonneg.mpr (hge m)
    have hsum : (M : ℝ) ≤ ∑ m : Fin M, Real.exp (S m - q) := by
      calc
        (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
        _ ≤ ∑ m : Fin M, Real.exp (S m - q) := Finset.sum_le_sum (fun m _ => h1 m)
    linarith

end FiniteWidthSF2

/-! ## Section 3: Joint Amplitude-Energy Variational Law & Separation (`UM1`, `UM1a`) -/

section MasterLawUM1

/-- Optimal clipped-linear test function `f*(v) = min lam (α * v)` for `UM1`. -/
noncomputable def optClippedFun (lam alpha v : ℝ) : ℝ :=
  min lam (alpha * v)

/-- `UM1`: Exact variational optimality of `f*(v) = min lam (α * v)` for
`H_K(lam, B) = sup_{0 ≤ f ≤ lam, E[f^2] ≤ B} E[2 V f - f^2]` via square completion
with shadow price `1 / α - 1`, together with the non-trivial `SL3` tight-frame leakage
feasibility equivalence between primal `((n - D)/D) E[f^2] ≤ L_bud, E[2 V f - f^2] ≥ U`
and the scalar threshold `U ≤ H`. -/
theorem um1_joint_variational_optimality {m : ℕ} (p V : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hV : ∀ i, 0 ≤ V i)
    (lam alpha : ℝ) (hlam : 0 ≤ lam) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    let fStar : Fin m → ℝ := fun i => optClippedFun lam alpha (V i)
    let B : ℝ := ∑ i : Fin m, p i * (fStar i) ^ 2
    let H : ℝ := ∑ i : Fin m, p i * (2 * V i * fStar i - (fStar i) ^ 2)
    (∀ i, 0 ≤ fStar i ∧ fStar i ≤ lam) ∧
    (∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ lam) →
      (∑ i : Fin m, p i * (f i) ^ 2 ≤ B) →
      ∑ i : Fin m, p i * (2 * V i * f i - (f i) ^ 2) ≤ H) ∧
    (∀ f_unconstr : Fin m → ℝ, (∀ i, 0 ≤ f_unconstr i ∧ f_unconstr i ≤ lam) →
      ∑ i : Fin m, p i * (2 * V i * f_unconstr i - (f_unconstr i) ^ 2) ≤
        ∑ i : Fin m, p i * (2 * V i * min lam (V i) - (min lam (V i)) ^ 2)) ∧
    (∀ U L_bud : ℝ, ∀ n D : ℕ, 1 ≤ D → D < n →
      B = L_bud * (D : ℝ) / ((n - D : ℕ) : ℝ) →
      ((∃ f : Fin m → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ lam) ∧
        (((n - D : ℕ) : ℝ) / (D : ℝ) * (∑ i : Fin m, p i * (f i) ^ 2) ≤ L_bud) ∧
        U ≤ ∑ i : Fin m, p i * (2 * V i * f i - (f i) ^ 2)) ↔
       U ≤ H)) := by
  intro fStar B H
  have hfStar_b : ∀ i, 0 ≤ fStar i ∧ fStar i ≤ lam := fun i =>
    ⟨le_min hlam (mul_nonneg hα0.le (hV i)), min_le_left _ _⟩
  have hprice_nn : 0 ≤ 1 / alpha - 1 := by
    rw [sub_nonneg, one_le_div hα0]; exact hα1
  have hpt_priced : ∀ i (y : ℝ), 0 ≤ y → y ≤ lam →
      2 * V i * y - y ^ 2 - (1 / alpha - 1) * y ^ 2 ≤
        2 * V i * fStar i - (fStar i) ^ 2 - (1 / alpha - 1) * (fStar i) ^ 2 := by
    intro i y hy0 hylam
    have hid : ∀ z : ℝ, 2 * V i * z - z ^ 2 - (1 / alpha - 1) * z ^ 2 =
        alpha * (V i) ^ 2 - (z - alpha * V i) ^ 2 / alpha := by
      intro z; field_simp [hα0.ne']; ring
    rw [hid y, hid (fStar i)]
    refine sub_le_sub_left ?_ _
    refine div_le_div_of_nonneg_right ?_ hα0.le
    -- `fStar i = min lam (alpha * V i)` is closest to `alpha * V i` on `[0, lam]`
    dsimp [fStar, optClippedFun]
    rcases le_total (alpha * V i) lam with hle | hge
    · rw [min_eq_right hle, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [min_eq_left hge]
      have hord : 0 ≤ alpha * V i - lam := sub_nonneg.mpr hge
      have hdist : alpha * V i - lam ≤ alpha * V i - y := by linarith
      rw [← sq_abs (y - alpha * V i), ← sq_abs (lam - alpha * V i)]
      have h1 : |lam - alpha * V i| = alpha * V i - lam := by
        rw [abs_of_nonpos (by linarith)]; ring
      have h2 : |y - alpha * V i| = alpha * V i - y := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [h1, h2]
      exact pow_le_pow_left₀ hord hdist 2
  have hopt_le : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ lam) →
      (∑ i : Fin m, p i * (f i) ^ 2 ≤ B) →
      ∑ i : Fin m, p i * (2 * V i * f i - (f i) ^ 2) ≤ H := by
    intro f hf hE
    have hpriced_sum :
        ∑ i : Fin m, p i * (2 * V i * f i - (f i) ^ 2 - (1 / alpha - 1) * (f i) ^ 2) ≤
        ∑ i : Fin m, p i * (2 * V i * fStar i - (fStar i) ^ 2 - (1 / alpha - 1) * (fStar i) ^ 2) :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hpt_priced i (f i) (hf i).1 (hf i).2) (hp i))
    have hs1 :
        ∑ i : Fin m, p i * (2 * V i * f i - (f i) ^ 2 - (1 / alpha - 1) * (f i) ^ 2) =
        (∑ i : Fin m, p i * (2 * V i * f i - (f i) ^ 2)) -
          (1 / alpha - 1) * ∑ i : Fin m, p i * (f i) ^ 2 := by
      have hring : ∀ i : Fin m,
          p i * (2 * V i * f i - (f i) ^ 2 - (1 / alpha - 1) * (f i) ^ 2) =
            p i * (2 * V i * f i - (f i) ^ 2) - (1 / alpha - 1) * (p i * (f i) ^ 2) :=
        fun i => by ring
      simp_rw [hring, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs2 :
        ∑ i : Fin m, p i * (2 * V i * fStar i - (fStar i) ^ 2 - (1 / alpha - 1) * (fStar i) ^ 2) =
        H - (1 / alpha - 1) * B := by
      have hring : ∀ i : Fin m,
          p i * (2 * V i * fStar i - (fStar i) ^ 2 - (1 / alpha - 1) * (fStar i) ^ 2) =
            p i * (2 * V i * fStar i - (fStar i) ^ 2) - (1 / alpha - 1) * (p i * (fStar i) ^ 2) :=
        fun i => by ring
      simp_rw [hring, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hs1, hs2] at hpriced_sum
    have hpen : (1 / alpha - 1) * ∑ i : Fin m, p i * (f i) ^ 2 ≤ (1 / alpha - 1) * B :=
      mul_le_mul_of_nonneg_left hE hprice_nn
    linarith
  refine ⟨hfStar_b, hopt_le, ?_, ?_⟩
  · intro f_u hfu
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
    have hid : ∀ z : ℝ, 2 * V i * z - z ^ 2 = (V i) ^ 2 - (z - V i) ^ 2 := by intro z; ring
    rw [hid (f_u i), hid (min lam (V i))]
    refine sub_le_sub_left ?_ _
    rcases le_total (V i) lam with hle | hge
    · rw [min_eq_right hle, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [min_eq_left hge]
      have h1 : |lam - V i| = V i - lam := by rw [abs_of_nonpos (by linarith)]; ring
      have h2 : |f_u i - V i| = V i - f_u i := by rw [abs_of_nonpos (by linarith [(hfu i).2])]; ring
      rw [← sq_abs (f_u i - V i), ← sq_abs (lam - V i), h1, h2]
      exact pow_le_pow_left₀ (by linarith) (by linarith [(hfu i).2]) 2
  · intro U L_bud n D hD hDn hB
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hnD_pos : (0 : ℝ) < ((n - D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hDn)
    constructor
    · rintro ⟨f, hf, hleak, hU⟩
      have hEB : ∑ i : Fin m, p i * (f i) ^ 2 ≤ B := by
        have hmul := mul_le_mul_of_nonneg_left hleak (div_nonneg hD_pos.le hnD_pos.le)
        have hm1 : ((n - D : ℕ) : ℝ) / (D : ℝ) * (D : ℝ) = ((n - D : ℕ) : ℝ) :=
          div_mul_cancel₀ _ hD_pos.ne'
        have hm2 : (D : ℝ) / ((n - D : ℕ) : ℝ) * ((n - D : ℕ) : ℝ) = (D : ℝ) :=
          div_mul_cancel₀ _ hnD_pos.ne'
        have hm3 : L_bud * (D : ℝ) / ((n - D : ℕ) : ℝ) * ((n - D : ℕ) : ℝ) = L_bud * (D : ℝ) :=
          div_mul_cancel₀ _ hnD_pos.ne'
        have hidL : (D : ℝ) / ((n - D : ℕ) : ℝ) *
            (((n - D : ℕ) : ℝ) / (D : ℝ) * ∑ i : Fin m, p i * (f i) ^ 2) =
            ∑ i : Fin m, p i * (f i) ^ 2 := by
          apply mul_right_cancel₀ (mul_ne_zero hD_pos.ne' hnD_pos.ne')
          calc
            (D : ℝ) / ((n - D : ℕ) : ℝ) *
                (((n - D : ℕ) : ℝ) / (D : ℝ) * ∑ i : Fin m, p i * (f i) ^ 2) *
                ((D : ℝ) * ((n - D : ℕ) : ℝ))
                = ((D : ℝ) / ((n - D : ℕ) : ℝ) * ((n - D : ℕ) : ℝ)) *
                    (((n - D : ℕ) : ℝ) / (D : ℝ) * (D : ℝ)) * ∑ i : Fin m, p i * (f i) ^ 2 := by ring
            _ = (D : ℝ) * ((n - D : ℕ) : ℝ) * ∑ i : Fin m, p i * (f i) ^ 2 := by rw [hm2, hm1]
            _ = (∑ i : Fin m, p i * (f i) ^ 2) * ((D : ℝ) * ((n - D : ℕ) : ℝ)) := by ring
        have hidR : (D : ℝ) / ((n - D : ℕ) : ℝ) * L_bud = B := by
          apply mul_right_cancel₀ hnD_pos.ne'
          calc
            (D : ℝ) / ((n - D : ℕ) : ℝ) * L_bud * ((n - D : ℕ) : ℝ)
                = ((D : ℝ) / ((n - D : ℕ) : ℝ) * ((n - D : ℕ) : ℝ)) * L_bud := by ring
            _ = (D : ℝ) * L_bud := by rw [hm2]
            _ = L_bud * (D : ℝ) := by ring
            _ = B * ((n - D : ℕ) : ℝ) := by rw [hB, hm3]
        rw [hidL, hidR] at hmul
        exact hmul
      exact le_trans hU (hopt_le f hf hEB)
    · intro hUH
      refine ⟨fStar, hfStar_b, ?_, hUH⟩
      change ((n - D : ℕ) : ℝ) / (D : ℝ) * B ≤ L_bud
      have hm1 : ((n - D : ℕ) : ℝ) / (D : ℝ) * (D : ℝ) = ((n - D : ℕ) : ℝ) :=
        div_mul_cancel₀ _ hD_pos.ne'
      have hm2 : L_bud * (D : ℝ) / ((n - D : ℕ) : ℝ) * ((n - D : ℕ) : ℝ) = L_bud * (D : ℝ) :=
        div_mul_cancel₀ _ hnD_pos.ne'
      have hid : ((n - D : ℕ) : ℝ) / (D : ℝ) * (L_bud * (D : ℝ) / ((n - D : ℕ) : ℝ)) = L_bud := by
        apply mul_right_cancel₀ (mul_ne_zero hD_pos.ne' hnD_pos.ne')
        calc
          ((n - D : ℕ) : ℝ) / (D : ℝ) * (L_bud * (D : ℝ) / ((n - D : ℕ) : ℝ)) *
              ((D : ℝ) * ((n - D : ℕ) : ℝ))
              = (((n - D : ℕ) : ℝ) / (D : ℝ) * (D : ℝ)) *
                  (L_bud * (D : ℝ) / ((n - D : ℕ) : ℝ) * ((n - D : ℕ) : ℝ)) := by ring
          _ = ((n - D : ℕ) : ℝ) * (L_bud * (D : ℝ)) := by rw [hm1, hm2]
          _ = L_bud * ((D : ℝ) * ((n - D : ℕ) : ℝ)) := by ring
      rw [hB, hid]
      exact le_rfl

/-- `UM1a`: Strict separation between relaxed marginal constraints and the joint `(lam, B)`
constraint, proven for BOTH:
1. An explicit 2-point rational law `[(1/4, 1/2), (1, 1/2)]` at `lam = 1/2, α = 3/4, u = 415/1024`;
2. The binary-Gaussian frame regime (`β = 3/5, U = 9223/25600, d = 10^-4, ε = 10^-15`), both
   universally (for any law with `E[V^2] ≥ U`, `P(V ≥ 4/5) ≥ 1/36`, `P(|c V - ...| ≥ d/2) ≥ 1/(2*3^9)`)
   and via an explicit finite realization proving joint non-vacuity. -/
theorem um1a_finite_and_gaussian_joint_separation :
    -- Part 1: Exact rational 2-point witness
    (let p : Fin 2 → ℝ := fun _ => 1 / 2
     let V : Fin 2 → ℝ := fun i => if i.1 = 0 then 1 / 4 else 1
     let lam : ℝ := 1 / 2
     let alpha : ℝ := 3 / 4
     let fStar : Fin 2 → ℝ := fun i => min lam (alpha * V i)
     let B : ℝ := ∑ i : Fin 2, p i * (fStar i) ^ 2
     let u : ℝ := 415 / 1024
     -- Amplitude-only strictly passes:
     (u < ∑ i : Fin 2, p i * (2 * V i * min lam (V i) - (min lam (V i)) ^ 2)) ∧
     -- Energy-only strictly passes (`4 * E[V^2] * B > (u + B)^2`):
     ((u + B) ^ 2 < 4 * (∑ i : Fin 2, p i * (V i) ^ 2) * B) ∧
     -- Joint constraint strictly fails for all feasible `f`:
     (∀ f : Fin 2 → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ lam) → (∑ i : Fin 2, p i * (f i) ^ 2 ≤ B) →
       ∑ i : Fin 2, p i * (2 * V i * f i - (f i) ^ 2) < u)) ∧
    -- Part 2: Binary-Gaussian frame inequalities (U = 9223/25600, β = 3/5, d = 10^-4, ε = 10^-15)
    (let β : ℝ := 3 / 5
     let w : ℝ := 1 / 1024
     let U : ℝ := β ^ 2 + w * ((4 * β / 3) ^ 2 - β ^ 2)
     let d : ℝ := 1 / 10 ^ 4
     let eps : ℝ := 1 / 10 ^ 15
     let p_tail : ℝ := 1 / 36
     let q_gap : ℝ := 1 / (2 * 3 ^ 9)
     U = 9223 / 25600 ∧
     (∀ c : ℝ, 1 / 5 ≤ c → c ≤ 12 / 25 →
       (1 / 9000 : ℝ) ≤ c * (1 - 4 / 5) * (2 * (4 / 5) - c * (1 + 4 / 5)) * p_tail - 2 * d ∧
       (1 / 10 ^ 13 : ℝ) < 2 * (d / 2) ^ 2 * q_gap - 4 * eps) ∧
     -- Universal joint failure under `1/c - 1` shadow price:
     (∀ {m : ℕ} (law : Fin m → ℝ) (V : Fin m → ℝ) (_hlaw0 : ∀ i, 0 ≤ law i)
       (_hlaw1 : ∑ i : Fin m, law i = 1) (_hV0 : ∀ i, 0 ≤ V i)
       (c : ℝ) (_hc_lo : 1 / 5 ≤ c) (_hc_hi : c ≤ 12 / 25)
       (_hEV : (2 * c - c ^ 2) * (∑ i : Fin m, law i * (V i) ^ 2) = U)
       (S_gap : Finset (Fin m)) (_hS_prob : q_gap ≤ ∑ i ∈ S_gap, law i),
       let A : ℝ := ∑ i : Fin m, law i * (V i) ^ 2
       let lam : ℝ := c - d
       let B : ℝ := c ^ 2 * A + eps
       ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ lam) →
         (∑ i : Fin m, law i * (f i) ^ 2 ≤ B) →
         (∀ i ∈ S_gap, d / 2 ≤ |f i - c * V i|) →
         ∑ i : Fin m, law i * (2 * V i * f i - (f i) ^ 2) < U - 1 / 10 ^ 13) ∧
     -- Explicit concrete 3-point distribution satisfying all Gaussian-frame separation conditions:
     (∃ (law V : Fin 3 → ℝ),
       (∀ i, 0 ≤ law i) ∧ (∑ i : Fin 3, law i = 1) ∧ (∀ i, 0 ≤ V i) ∧
       let c : ℝ := 1 / 4
       let A : ℝ := ∑ i : Fin 3, law i * (V i) ^ 2
       (2 * c - c ^ 2) * A = U ∧
       let lam : ℝ := c - d
       let B : ℝ := c ^ 2 * A + eps
       -- Amplitude-only passes by > 1/9000:
       U + 1 / 9000 < ∑ i : Fin 3, law i * (2 * V i * min lam (V i) - (min lam (V i)) ^ 2) ∧
       -- Energy-only passes by > eps (`(U + eps + B)^2 < 4 * A * B`):
       (U + eps + B) ^ 2 < 4 * A * B ∧
       -- Joint constraint strictly fails (`H < U - 1/10^13`):
       ∀ f : Fin 3 → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ lam) → (∑ i : Fin 3, law i * (f i) ^ 2 ≤ B) →
         ∑ i : Fin 3, law i * (2 * V i * f i - (f i) ^ 2) < U - 1 / 10 ^ 13)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, Fin.isValue]; norm_num
    · simp only [Fin.sum_univ_two, Fin.isValue]; norm_num
    · intro f hf hB
      have hopt := um1_joint_variational_optimality (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun i : Fin 2 => if i.1 = 0 then (1 / 4 : ℝ) else 1)
        (fun _ => by norm_num) (fun i => by fin_cases i <;> norm_num)
        (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
      have hle := hopt.2.1 f hf hB
      have hval : ∑ i : Fin 2, (1 / 2 : ℝ) * (2 * (if i.1 = 0 then (1 / 4 : ℝ) else 1) *
            optClippedFun (1 / 2) (3 / 4) (if i.1 = 0 then (1 / 4 : ℝ) else 1) -
            (optClippedFun (1 / 2) (3 / 4) (if i.1 = 0 then (1 / 4 : ℝ) else 1)) ^ 2) =
          414 / 1024 := by
        simp only [Fin.sum_univ_two, Fin.isValue, optClippedFun]; norm_num
      linarith
  · dsimp only
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro c hc_lo hc_hi
      constructor <;> nlinarith only [hc_lo, hc_hi]
    · intro m law V hlaw0 _hlaw1 _hV0 c hc_lo hc_hi hEV S_gap hS_prob f _hf hB hf_sep
      set A : ℝ := ∑ i : Fin m, law i * (V i) ^ 2
      have hc_pos : 0 < c := by linarith only [hc_lo]
      have hc_le1 : c ≤ 1 := by linarith only [hc_hi]
      have hprice_nn : 0 ≤ 1 / c - 1 := by rw [sub_nonneg, one_le_div hc_pos]; exact hc_le1
      have hpt : ∀ i : Fin m,
          2 * V i * f i - (f i) ^ 2 - (1 / c - 1) * (f i) ^ 2 =
            c * (V i) ^ 2 - (f i - c * V i) ^ 2 / c := by
        intro i; field_simp [hc_pos.ne']; ring
      have hpen_S : ∑ i ∈ S_gap, law i * ((f i - c * V i) ^ 2 / c) ≥
          (1 / (2 * 3 ^ 9) : ℝ) * ((1 / 10 ^ 4 / 2) ^ 2 / c) := by
        have hterm : ∀ i ∈ S_gap,
            law i * ((1 / 10 ^ 4 / 2) ^ 2 / c) ≤ law i * ((f i - c * V i) ^ 2 / c) := by
          intro i hi
          refine mul_le_mul_of_nonneg_left ?_ (hlaw0 i)
          refine div_le_div_of_nonneg_right ?_ hc_pos.le
          rw [← sq_abs (f i - c * V i)]
          exact pow_le_pow_left₀ (by norm_num) (hf_sep i hi) 2
        calc
          (1 / (2 * 3 ^ 9) : ℝ) * ((1 / 10 ^ 4 / 2) ^ 2 / c)
              ≤ (∑ i ∈ S_gap, law i) * ((1 / 10 ^ 4 / 2) ^ 2 / c) :=
                mul_le_mul_of_nonneg_right hS_prob (by positivity)
          _ = ∑ i ∈ S_gap, law i * ((1 / 10 ^ 4 / 2) ^ 2 / c) := Finset.sum_mul _ _ _
          _ ≤ ∑ i ∈ S_gap, law i * ((f i - c * V i) ^ 2 / c) := Finset.sum_le_sum hterm
      have hpen_all :
          (1 / (2 * 3 ^ 9) : ℝ) * ((1 / 10 ^ 4 / 2) ^ 2 / c) ≤
            ∑ i : Fin m, law i * ((f i - c * V i) ^ 2 / c) := by
        refine le_trans hpen_S (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_gap) ?_)
        intro i _ _; exact mul_nonneg (hlaw0 i) (div_nonneg (sq_nonneg _) hc_pos.le)
      have hsum_id :
          ∑ i : Fin m, law i * (2 * V i * f i - (f i) ^ 2) -
              (1 / c - 1) * ∑ i : Fin m, law i * (f i) ^ 2 =
            c * (∑ i : Fin m, law i * (V i) ^ 2) -
              ∑ i : Fin m, law i * ((f i - c * V i) ^ 2 / c) := by
        have h1 : ∀ i, law i * (2 * V i * f i - (f i) ^ 2) - (1 / c - 1) * (law i * (f i) ^ 2) =
            c * (law i * (V i) ^ 2) - law i * ((f i - c * V i) ^ 2 / c) := by
          intro i; have := hpt i; linear_combination law i * this
        calc
          ∑ i : Fin m, law i * (2 * V i * f i - (f i) ^ 2) -
              (1 / c - 1) * ∑ i : Fin m, law i * (f i) ^ 2
              = ∑ i : Fin m, (law i * (2 * V i * f i - (f i) ^ 2) -
                  (1 / c - 1) * (law i * (f i) ^ 2)) := by
                rw [Finset.mul_sum, Finset.sum_sub_distrib]
          _ = ∑ i : Fin m, (c * (law i * (V i) ^ 2) - law i * ((f i - c * V i) ^ 2 / c)) :=
                Finset.sum_congr rfl (fun i _ => h1 i)
          _ = c * A - ∑ i : Fin m, law i * ((f i - c * V i) ^ 2 / c) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
      have hU_eq : ((3 / 5 : ℝ) ^ 2 + (1 / 1024) * ((4 * (3 / 5) / 3) ^ 2 - (3 / 5) ^ 2)) =
          9223 / 25600 := by norm_num
      have hc_cancel : c * A + (1 / c - 1) * (c ^ 2 * A) = (2 * c - c ^ 2) * A := by
        field_simp [hc_pos.ne']; ring
      have hE_f : (1 / c - 1) * ∑ i : Fin m, law i * (f i) ^ 2 ≤
          (1 / c - 1) * (c ^ 2 * A + 1 / 10 ^ 15) := mul_le_mul_of_nonneg_left hB hprice_nn
      have h_upper : ∑ i : Fin m, law i * (2 * V i * f i - (f i) ^ 2) ≤
          9223 / 25600 + (1 / c - 1) * (1 / 10 ^ 15) -
            (1 / (2 * 3 ^ 9) : ℝ) * ((1 / 10 ^ 4 / 2) ^ 2 / c) := by
        rw [hU_eq] at hEV
        linarith only [hsum_id, hE_f, hpen_all, hc_cancel, hEV]
      have h1c_le4 : 1 / c - 1 ≤ 4 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hc_pos]; linarith only [hc_lo]
      have h1c_ge2 : 2 ≤ 1 / c := (le_div_iff₀ hc_pos).mpr (by linarith only [hc_hi])
      have hterm1 : (1 / c - 1) * (1 / 10 ^ 15 : ℝ) ≤ 4 * (1 / 10 ^ 15) :=
        mul_le_mul_of_nonneg_right h1c_le4 (by positivity)
      have hterm2 : (1 / (2 * 3 ^ 9) : ℝ) * ((1 / 10 ^ 4 / 2) ^ 2 * 2) ≤
          (1 / (2 * 3 ^ 9) : ℝ) * ((1 / 10 ^ 4 / 2) ^ 2 / c) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by simpa [one_div] using h1c_ge2) (by positivity)) (by positivity)
      have hnum_strict : (4 : ℝ) * (1 / 10 ^ 15) -
          (1 / (2 * 3 ^ 9) : ℝ) * ((1 / 10 ^ 4 / 2) ^ 2 * 2) < -(1 / 10 ^ 13 : ℝ) := by norm_num
      linarith only [h_upper, hterm1, hterm2, hnum_strict, hU_eq]
    · refine ⟨fun i => if i.1 = 0 then 257 / 448 else if i.1 = 1 then 4663 / 11200 else 1 / 100,
        fun i => if i.1 = 0 then 4 / 5 else if i.1 = 1 then 1 else 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp only [Fin.sum_univ_three, Fin.isValue]; norm_num
      · intro i; fin_cases i <;> norm_num
      · dsimp only; simp only [Fin.sum_univ_three, Fin.isValue]; norm_num
      · dsimp only; simp only [Fin.sum_univ_three, Fin.isValue]; norm_num
      · dsimp only; simp only [Fin.sum_univ_three, Fin.isValue]; norm_num
      · dsimp only
        intro f hf hB
        set law' : Fin 3 → ℝ := fun i => if i.1 = 0 then 257 / 448 else if i.1 = 1 then 4663 / 11200 else 1 / 100
        set V' : Fin 3 → ℝ := fun i => if i.1 = 0 then 4 / 5 else if i.1 = 1 then 1 else 2
        have hEV_val : ∑ i : Fin 3, law' i * (V' i) ^ 2 = 9223 / 11200 := by
          simp only [Fin.sum_univ_three, Fin.isValue, law', V']; norm_num
        have hU_eq : ((3 / 5 : ℝ) ^ 2 + (1 / 1024) * ((4 * (3 / 5) / 3) ^ 2 - (3 / 5) ^ 2)) =
            9223 / 25600 := by norm_num
        have hpt : ∀ i : Fin 3,
            2 * V' i * f i - (f i) ^ 2 - 3 * (f i) ^ 2 =
              (1 / 4 : ℝ) * (V' i) ^ 2 - (f i - (1 / 4 : ℝ) * V' i) ^ 2 / (1 / 4 : ℝ) := by
          intro i; ring
        have hpen2 : (1 / 400 : ℝ) ≤
            ∑ i : Fin 3, law' i * ((f i - (1 / 4 : ℝ) * V' i) ^ 2 / (1 / 4)) := by
          have hf2_le : f 2 ≤ 1 / 4 - 1 / 10 ^ 4 := (hf 2).2
          have hsq2 : (1 / 4 : ℝ) ^ 2 ≤ (f 2 - (1 / 4 : ℝ) * V' 2) ^ 2 := by
            have hV2 : V' 2 = 2 := by simp [V']
            rw [hV2, ← sq_abs (f 2 - (1 / 4 : ℝ) * 2), abs_of_nonpos (by linarith only [hf2_le])]
            exact pow_le_pow_left₀ (by norm_num) (by linarith only [hf2_le]) 2
          have hnn0 : 0 ≤ law' 0 * ((f 0 - (1 / 4 : ℝ) * V' 0) ^ 2 / (1 / 4)) := by
            have : 0 ≤ law' 0 := by simp [law']; norm_num
            positivity
          have hnn1 : 0 ≤ law' 1 * ((f 1 - (1 / 4 : ℝ) * V' 1) ^ 2 / (1 / 4)) := by
            have : 0 ≤ law' 1 := by simp [law']; norm_num
            positivity
          have hl2 : law' 2 = 1 / 100 := by simp [law']
          have hitem2 : (1 / 400 : ℝ) ≤ law' 2 * ((f 2 - (1 / 4 : ℝ) * V' 2) ^ 2 / (1 / 4)) := by
            rw [hl2]; nlinarith only [hsq2]
          simp only [Fin.sum_univ_three, Fin.isValue]
          linarith only [hnn0, hnn1, hitem2]
        have hsum_id :
            ∑ i : Fin 3, law' i * (2 * V' i * f i - (f i) ^ 2) -
                3 * ∑ i : Fin 3, law' i * (f i) ^ 2 =
              (1 / 4 : ℝ) * ∑ i : Fin 3, law' i * (V' i) ^ 2 -
                ∑ i : Fin 3, law' i * ((f i - (1 / 4 : ℝ) * V' i) ^ 2 / (1 / 4)) := by
          have h1 : ∀ i, law' i * (2 * V' i * f i - (f i) ^ 2) - 3 * (law' i * (f i) ^ 2) =
              (1 / 4 : ℝ) * (law' i * (V' i) ^ 2) - law' i * ((f i - (1 / 4 : ℝ) * V' i) ^ 2 / (1 / 4)) := by
            intro i; linear_combination law' i * (hpt i)
          calc
            ∑ i : Fin 3, law' i * (2 * V' i * f i - (f i) ^ 2) -
                3 * ∑ i : Fin 3, law' i * (f i) ^ 2
                = ∑ i : Fin 3, (law' i * (2 * V' i * f i - (f i) ^ 2) - 3 * (law' i * (f i) ^ 2)) := by
                  rw [Finset.mul_sum, Finset.sum_sub_distrib]
            _ = ∑ i : Fin 3, ((1 / 4 : ℝ) * (law' i * (V' i) ^ 2) -
                  law' i * ((f i - (1 / 4 : ℝ) * V' i) ^ 2 / (1 / 4))) :=
                  Finset.sum_congr rfl (fun i _ => h1 i)
            _ = (1 / 4 : ℝ) * ∑ i : Fin 3, law' i * (V' i) ^ 2 -
                  ∑ i : Fin 3, law' i * ((f i - (1 / 4 : ℝ) * V' i) ^ 2 / (1 / 4)) := by
                  rw [Finset.sum_sub_distrib, Finset.mul_sum]
        have hB' : ∑ i : Fin 3, law' i * (f i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * (9223 / 11200) + 1 / 10 ^ 15 := by
          dsimp [law', V'] at hB hEV_val ⊢
          linarith only [hB, hEV_val]
        rw [hEV_val] at hsum_id
        dsimp [law', V'] at hsum_id hpen2 ⊢
        linarith only [hB', hsum_id, hpen2, hU_eq]

end MasterLawUM1

/-! ## Section 4: Combined Two-Sided Master Law & Rescaling (`UM2`, `UM2a`, `UM2b`, `UM2c`) -/

section MasterLawUM2

/-- Combined regime price `P_1(X) = X` (`k = 1`) and `P_2(X) = min X (X^2 / β^2)` (`k = 2`). -/
noncomputable def regimePrice (k : ℕ) (β X : ℝ) : ℝ :=
  if k = 1 then X else min X (X ^ 2 / β ^ 2)

lemma regimePrice_mono {k : ℕ} {β X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    regimePrice k β X ≤ regimePrice k β Y := by
  dsimp [regimePrice]; split_ifs
  · exact hXY
  · refine min_le_min hXY (div_le_div_of_nonneg_right (pow_le_pow_left₀ hX hXY 2) (sq_nonneg β))

lemma regimePrice_subadd_four {k : ℕ} {β A C : ℝ} (_hβ : 0 < β) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    max (regimePrice k β A) (regimePrice k β C) ≤ regimePrice k β (A + C) ∧
    regimePrice k β (A + C) ≤ 4 * max (regimePrice k β A) (regimePrice k β C) := by
  constructor
  · exact max_le (regimePrice_mono hA (le_add_of_nonneg_right hC))
      (regimePrice_mono hC (le_add_of_nonneg_left hA))
  · set M := max A C
    have hAM : A ≤ M := le_max_left _ _
    have hCM : C ≤ M := le_max_right _ _
    have hM_nn : 0 ≤ M := le_trans hA hAM
    have hmax_eq : max (regimePrice k β A) (regimePrice k β C) = regimePrice k β M := by
      rcases le_total A C with h | h
      · have h1 : regimePrice k β A ≤ regimePrice k β C := regimePrice_mono hA h
        dsimp [M]
        rw [max_eq_right h, max_eq_right h1]
      · have h1 : regimePrice k β C ≤ regimePrice k β A := regimePrice_mono hC h
        dsimp [M]
        rw [max_eq_left h, max_eq_left h1]
    rw [hmax_eq]
    have hsum : A + C ≤ 2 * M := by linarith
    have h1 := regimePrice_mono (k := k) (β := β) (by linarith : 0 ≤ A + C) hsum
    refine le_trans h1 ?_
    dsimp [regimePrice]; split_ifs
    · linarith
    · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      refine min_le_min (by linarith) ?_
      rw [show (2 * M) ^ 2 / β ^ 2 = 4 * (M ^ 2 / β ^ 2) by ring]

/-- `UM2`: Combined two-sided rank/width, energy, and amplitude Master Law order:
with `ζ = (max 0 (U - B))^2 / (4 B)`, `X = η + ζ + (max 0 (z - λ))^2`, and `S_i = P_k(X)`,
the joint price is within a constant factor `4` of the maximum of the three separate regimes. -/
theorem um2_combined_two_sided_order (k : ℕ) (β η U B z lam : ℝ)
    (hβ : 0 < β) (hη : 0 ≤ η) (_hB : 0 < B) :
    let ζ : ℝ := (max 0 (U - B)) ^ 2 / (4 * B)
    let ampEx : ℝ := (max 0 (z - lam)) ^ 2
    let X : ℝ := η + ζ + ampEx
    have _hζ : 0 ≤ ζ := div_nonneg (sq_nonneg _) (by positivity)
    have _hA : 0 ≤ ampEx := sq_nonneg _
    max (regimePrice k β η) (max (regimePrice k β ζ) (regimePrice k β ampEx)) ≤
      regimePrice k β X ∧
    regimePrice k β X ≤
      16 * max (regimePrice k β η) (max (regimePrice k β ζ) (regimePrice k β ampEx)) := by
  intro ζ ampEx X hζ hA
  have h1 := regimePrice_subadd_four (k := k) hβ hη hζ
  have h2 := regimePrice_subadd_four (k := k) hβ (add_nonneg hη hζ) hA
  constructor
  · have h_ez : regimePrice k β (η + ζ) ≤ regimePrice k β X := le_trans (le_max_left _ _) h2.1
    refine max_le ?_ (max_le ?_ ?_)
    · exact le_trans (le_max_left _ _) (le_trans h1.1 h_ez)
    · exact le_trans (le_max_right _ _) (le_trans h1.1 h_ez)
    · exact le_trans (le_max_right _ _) h2.1
  · have hM : max (regimePrice k β (η + ζ)) (regimePrice k β ampEx) ≤
        4 * max (regimePrice k β η) (max (regimePrice k β ζ) (regimePrice k β ampEx)) := by
      refine max_le ?_ ?_
      · refine le_trans h1.2 (mul_le_mul_of_nonneg_left (max_le (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _))) (by norm_num))
      · have hamp_nn : 0 ≤ regimePrice k β ampEx := by
          dsimp [regimePrice]; split_ifs
          · exact hA
          · exact le_min hA (div_nonneg (sq_nonneg _) (sq_nonneg _))
        have hle_max : regimePrice k β ampEx ≤
            max (regimePrice k β η) (max (regimePrice k β ζ) (regimePrice k β ampEx)) :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        linarith only [hamp_nn, hle_max]
    linarith only [h2.2, hM]

/-- `UM2a`: Baseline comparison against `r_old` (`η` alone vs `η + ζ`, plus `P_k(ζ)` vs `P_k(η)`). -/
theorem um2a_baseline_r_old_comparison (k : ℕ) (β η U B z lam : ℝ)
    (_hβ : 0 < β) (hη : 0 ≤ η) (_hB : 0 < B) :
    let ζ : ℝ := (max 0 (U - B)) ^ 2 / (4 * B)
    let r_old : ℝ := regimePrice k β η
    let r_new : ℝ := regimePrice k β (η + ζ + (max 0 (z - lam)) ^ 2)
    r_old ≤ r_new ∧
    (0 ≤ r_old ∧ r_old ≤ η) ∧
    (B < U → 0 < ζ) := by
  intro ζ r_old r_new
  have hζ : 0 ≤ ζ := div_nonneg (sq_nonneg _) (by positivity)
  have hamp : 0 ≤ (max 0 (z - lam)) ^ 2 := sq_nonneg _
  refine ⟨regimePrice_mono hη (by linarith), ⟨?_, ?_⟩, fun hBU => ?_⟩
  · dsimp [r_old, regimePrice]; split_ifs
    · exact hη
    · exact le_min hη (div_nonneg (sq_nonneg _) (sq_nonneg _))
  · dsimp [r_old, regimePrice]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · dsimp [ζ]; rw [max_eq_right (sub_nonneg.mpr hBU.le)]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hBU)) (by positivity)

/-- `UM2b`: Active energy lower bound: when `c^2 = min lam^2 (min B U)` and `0 < c`,
`(U + c^2)^2 / (4 c^2) = U + (max 0 (U - c^2))^2 / (4 c^2) ≥ U + (max 0 (U - B))^2 / (4 B)`. -/
theorem um2b_active_energy_lower_bound (U B lam : ℝ) (_hU : 0 ≤ U) (_hB : 0 < B) (_hlam : 0 < lam) :
    let c2 : ℝ := min (lam ^ 2) (min B U)
    let ζ : ℝ := (max 0 (U - B)) ^ 2 / (4 * B)
    0 < c2 ∨ U = 0 →
    (0 < c2 → (U + c2) ^ 2 / (4 * c2) = U + (max 0 (U - c2)) ^ 2 / (4 * c2) ∧
      U + ζ ≤ (U + c2) ^ 2 / (4 * c2)) := by
  intro c2 ζ _ hc2_pos
  have hc2_le_B : c2 ≤ B := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc2_le_U : c2 ≤ U := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmax : max 0 (U - c2) = U - c2 := max_eq_right (sub_nonneg.mpr hc2_le_U)
  have hid : (U + c2) ^ 2 / (4 * c2) = U + (U - c2) ^ 2 / (4 * c2) := by
    field_simp [hc2_pos.ne']; ring
  refine ⟨by rw [hmax, hid], ?_⟩
  rw [hid]
  refine add_le_add_right ?_ U
  rcases le_total U B with hUB | hBU
  · have hζ0 : ζ = 0 := by dsimp [ζ]; rw [max_eq_left (sub_nonpos.mpr hUB)]; ring
    rw [hζ0]; exact div_nonneg (sq_nonneg _) (by positivity)
  · dsimp [ζ]
    rw [max_eq_right (sub_nonneg.mpr hBU)]
    have hnum : (U - B) ^ 2 ≤ (U - c2) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hBU) (by linarith) 2
    exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))

/-- `UM2c`: Rescaling achievability: given an un-normalized solution of squared norm `W > B`
with gain `G ≥ U + ζ` where `ζ = (max 0 (U - B))^2 / (4 B)`, scaling by `√(B / W)` preserves
the `[0, lam]` cap, achieves exact squared norm `B`, and attains gain `≥ 2 √(B G) - B ≥ U`. -/
theorem um2c_rescaled_gain_achievability {m : ℕ} (p V f : Fin m → ℝ)
    (_hp : ∀ i, 0 ≤ p i) (_hV : ∀ i, 0 ≤ V i) (lam U B : ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ lam) (hB : 0 < B) (hU : 0 ≤ U)
    (W : ℝ) (hW_eq : ∑ i : Fin m, p i * (f i) ^ 2 = W) (hWB : B < W)
    (G : ℝ) (hG_eq : ∑ i : Fin m, p i * (2 * V i * f i - (f i) ^ 2) = G)
    (hG_lb : U + (max 0 (U - B)) ^ 2 / (4 * B) ≤ G) :
    let s : ℝ := Real.sqrt (B / W)
    let f' : Fin m → ℝ := fun i => s * f i
    (∀ i, 0 ≤ f' i ∧ f' i ≤ lam) ∧
    (∑ i : Fin m, p i * (f' i) ^ 2 = B) ∧
    U ≤ ∑ i : Fin m, p i * (2 * V i * f' i - (f' i) ^ 2) := by
  intro s f'
  have hW_pos : 0 < W := lt_trans hB hWB
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hB hW_pos)
  have hs_lt1 : s < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by rw [one_pow]; exact (div_lt_one hW_pos).mpr hWB)
  have hs_sq : s ^ 2 = B / W := Real.sq_sqrt (div_pos hB hW_pos).le
  have hf'_b : ∀ i, 0 ≤ f' i ∧ f' i ≤ lam := fun i =>
    ⟨mul_nonneg hs_pos.le (hf i).1,
     le_trans (mul_le_of_le_one_left (hf i).1 hs_lt1.le) (hf i).2⟩
  have hB' : ∑ i : Fin m, p i * (f' i) ^ 2 = B := by
    have h1 : ∀ i, p i * (f' i) ^ 2 = s ^ 2 * (p i * (f i) ^ 2) := fun i => by dsimp [f']; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum, hW_eq, hs_sq]
    field_simp [hW_pos.ne']
  have hG' : ∑ i : Fin m, p i * (2 * V i * f' i - (f' i) ^ 2) = s * (G + W) - B := by
    have hEVf : ∑ i : Fin m, p i * (2 * V i * f i) = G + W := by
      have hid : ∀ i, p i * (2 * V i * f i) =
          p i * (2 * V i * f i - (f i) ^ 2) + p i * (f i) ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => hid i), Finset.sum_add_distrib, hG_eq, hW_eq]
    have hs1 : ∑ i : Fin m, p i * (2 * V i * f' i - (f' i) ^ 2) =
        s * (∑ i : Fin m, p i * (2 * V i * f i)) - ∑ i : Fin m, p i * (f' i) ^ 2 := by
      have hid : ∀ i, p i * (2 * V i * f' i - (f' i) ^ 2) =
          s * (p i * (2 * V i * f i)) - p i * (f' i) ^ 2 := fun i => by dsimp [f']; ring
      rw [Finset.sum_congr rfl (fun i _ => hid i), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs1, hEVf, hB']
  have hG_nn : 0 ≤ G := le_trans (add_nonneg hU (div_nonneg (sq_nonneg _) (by positivity))) hG_lb
  have hGW_pos : 0 < G + W := by linarith
  have hgain_ge : U ≤ s * (G + W) - B := by
    rw [← sub_nonneg, show s * (G + W) - B - U = s * (G + W) - (U + B) by ring, sub_nonneg]
    have hsq_ge : (U + B) ^ 2 ≤ (s * (G + W)) ^ 2 := by
      rcases le_total U B with hUB | hBU
      · have hU_le_G : U ≤ G := by
          have hz0 : (max 0 (U - B)) ^ 2 / (4 * B) = 0 := by
            rw [max_eq_left (sub_nonpos.mpr hUB)]; ring
          linarith only [hG_lb, hz0]
        have hid_ub : (s * (G + W)) ^ 2 - (U + B) ^ 2 ≥
            ((W - B) * (B * W - U ^ 2)) / W := by
          rw [mul_pow, hs_sq]
          have h1 : (U + W) ^ 2 ≤ (G + W) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          have h2 : B / W * (U + W) ^ 2 - (U + B) ^ 2 = (W - B) * (B * W - U ^ 2) / W := by
            field_simp [hW_pos.ne']; ring
          have h3 : B / W * (U + W) ^ 2 ≤ B / W * (G + W) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (div_pos hB hW_pos).le
          linarith
        have hBW : 0 ≤ (W - B) * (B * W - U ^ 2) :=
          mul_nonneg (sub_nonneg.mpr hWB.le) (by nlinarith only [hU, hUB, hB, hWB])
        exact le_of_sub_nonneg (le_trans (div_nonneg hBW hW_pos.le) hid_ub)
      · have hid : (s * (G + W)) ^ 2 - (U + B) ^ 2 =
            (B / W) * (G - W) ^ 2 + 4 * B * (G - (U + (U - B) ^ 2 / (4 * B))) := by
          rw [mul_pow, hs_sq]; field_simp [hB.ne', hW_pos.ne']; ring
        have hG_ge : U + (U - B) ^ 2 / (4 * B) ≤ G := by
          rw [max_eq_right (sub_nonneg.mpr hBU)] at hG_lb; exact hG_lb
        exact le_of_sub_nonneg (by
          rw [hid]
          exact add_nonneg (mul_nonneg (div_pos hB hW_pos).le (sq_nonneg _))
            (mul_nonneg (by positivity) (by linarith)))
    exact le_of_sq_le_sq hsq_ge (by positivity)
  refine ⟨hf'_b, hB', by linarith [hG', hgain_ge]⟩

end MasterLawUM2

/-! ## Section 5: 3-Regime Projection, Fixed-Allocation Tangency & Trace Law (`UM3`, `UM3a`, `UM3b`, `UM3c`) -/

section MasterLawUM3

/-- Exact 3-regime projection value `D(e, l)` for `u = (1 - w) β^2 + w z^2`:
- Regime I (`l ≤ 2 w z e`): `w e^2`
- Regime II (`2 w z e < l < 2 u e / z`): `w e^2 + (l/2 - w z e)^2 / ((1 - w) β^2)`
- Regime III (`l ≥ 2 u e / z`): `l^2 / (4 u)` -/
noncomputable def projD (w β z e l : ℝ) : ℝ :=
  let u := (1 - w) * β ^ 2 + w * z ^ 2
  if l ≤ 2 * w * z * e then w * e ^ 2
  else if l < 2 * u * e / z then w * e ^ 2 + (l / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2)
  else l ^ 2 / (4 * u)

/-- `UM3`: Exact 3-regime projection `projD`:
1. Continuity across the regime thresholds `l = 2 w z e` and `l = 2 u e / z`;
2. KKT primal-dual optimality over `(h, k)` satisfying `0 ≤ h`, `e ≤ k`, `2 ((1 - w) β h + w z k) ≥ l`
   with scalar Lagrange dual `sup_{s ≥ 0} (s l - u s^2 + w (max 0 (e - z s))^2)`;
3. Two-sided comparability with `w e^2 + l^2 / (4 u)` (`max (w e^2) (l^2/(4u)) ≤ projD ≤ w e^2 + l^2/(4u)`)
   and hence uniform equivalence to `e^2 + l^2 / β^2`. -/
private lemma um3_kinks (w β z e : ℝ) (hw0 : 0 < w) (hw1 : w < 1) (hβ : 0 < β) (hz : 0 < z) :
    let u := (1 - w) * β ^ 2 + w * z ^ 2
    (w * e ^ 2 + (2 * w * z * e / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2) = w * e ^ 2) ∧
    (w * e ^ 2 + ((2 * u * e / z) / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2) = (2 * u * e / z) ^ 2 / (4 * u)) := by
  intro u
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  refine ⟨by ring, ?_⟩
  have hdiff : (2 * u * e / z) / 2 - w * z * e = (1 - w) * β ^ 2 * e / z := by
    dsimp [u]; field_simp [hz.ne']; ring
  rw [hdiff]
  dsimp [u]
  field_simp [hz.ne', h1w.ne', hβ.ne', hu_pos.ne']
  ring

private lemma um3_kkt (w β z e l : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1) (hβ : 0 < β) (hz : 0 < z) (he : 0 ≤ e) (hl : 0 ≤ l) :
    let u := (1 - w) * β ^ 2 + w * z ^ 2
    ∃ h k : ℝ, 0 ≤ h ∧ e ≤ k ∧ l ≤ 2 * ((1 - w) * β * h + w * z * k) ∧
      (1 - w) * h ^ 2 + w * k ^ 2 = projD w β z e l ∧
      (∀ h' k' : ℝ, 0 ≤ h' → e ≤ k' → l ≤ 2 * ((1 - w) * β * h' + w * z * k') →
        projD w β z e l ≤ (1 - w) * h' ^ 2 + w * k' ^ 2) ∧
      (∃ s : ℝ, 0 ≤ s ∧
        s * l - u * s ^ 2 + w * (max 0 (e - z * s)) ^ 2 = projD w β z e l ∧
        (∀ s' : ℝ, 0 ≤ s' →
          s' * l - u * s' ^ 2 + w * (max 0 (e - z * s')) ^ 2 ≤ projD w β z e l)) := by
  intro u
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hweak : ∀ (h' k' s' : ℝ), 0 ≤ h' → e ≤ k' → l ≤ 2 * ((1 - w) * β * h' + w * z * k') →
      0 ≤ s' → s' * l - u * s' ^ 2 + w * (max 0 (e - z * s')) ^ 2 ≤ (1 - w) * h' ^ 2 + w * k' ^ 2 := by
    intro h' k' s' _hh' hk' hcon hs'
    have h1 : s' * l ≤ 2 * s' * ((1 - w) * β * h' + w * z * k') := by
      have := mul_le_mul_of_nonneg_left hcon hs'
      linarith only [this]
    have h2 : (1 - w) * h' ^ 2 + w * k' ^ 2 - (2 * s' * ((1 - w) * β * h' + w * z * k') -
        u * s' ^ 2 + w * (max 0 (e - z * s')) ^ 2) =
        (1 - w) * (h' - s' * β) ^ 2 + w * ((k' - s' * z) ^ 2 - (max 0 (e - z * s')) ^ 2) := by
      dsimp [u]; ring
    have h3 : (max 0 (e - z * s')) ^ 2 ≤ (k' - s' * z) ^ 2 := by
      rcases le_total e (z * s') with hez | hze
      · rw [max_eq_left (sub_nonpos.mpr hez)]; norm_num; exact sq_nonneg _
      · rw [max_eq_right (sub_nonneg.mpr hze)]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hze) (by linarith only [hk']) 2
    have h4 : 0 ≤ (1 - w) * (h' - s' * β) ^ 2 + w * ((k' - s' * z) ^ 2 - (max 0 (e - z * s')) ^ 2) :=
      add_nonneg (mul_nonneg h1w.le (sq_nonneg _)) (mul_nonneg hw0.le (sub_nonneg.mpr h3))
    linarith only [h1, h2, h4]
  dsimp [projD]
  split_ifs with hr1 hr2
  · refine ⟨0, e, le_rfl, le_rfl, by linarith only [hr1], by ring,
      fun h' k' _ hk' _ => ?_, 0, le_rfl, by simp [he], fun s' hs' => ?_⟩
    · have ha : w * e ^ 2 ≤ w * k' ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hk' 2) hw0.le
      have hb : 0 ≤ (1 - w) * h' ^ 2 := mul_nonneg h1w.le (sq_nonneg h')
      linarith only [ha, hb]
    · have hw0e := hweak 0 e s' le_rfl le_rfl (by linarith only [hr1]) hs'
      have hid0 : (1 - w) * (0 : ℝ) ^ 2 + w * e ^ 2 = w * e ^ 2 := by ring
      linarith only [hw0e, hid0]
  · set s0 : ℝ := (l / 2 - w * z * e) / ((1 - w) * β ^ 2)
    have hs0_pos : 0 < s0 := div_pos (by linarith only [lt_of_not_ge hr1]) (by positivity)
    have hs0_lt : z * s0 < e := by
      rw [show z * s0 = z * (l / 2 - w * z * e) / ((1 - w) * β ^ 2) by dsimp [s0]; ring,
        div_lt_iff₀ (by positivity)]
      have hlz : l * z < 2 * u * e := (lt_div_iff₀ hz).mp hr2
      dsimp [u] at hlz
      nlinarith only [hlz]
    set h0 : ℝ := s0 * β
    have hh0_nn : 0 ≤ h0 := mul_nonneg hs0_pos.le hβ.le
    have hcon0 : 2 * ((1 - w) * β * h0 + w * z * e) = l := by
      dsimp [h0, s0]; field_simp [h1w.ne', hβ.ne']; ring
    have hobj0 : (1 - w) * h0 ^ 2 + w * e ^ 2 =
        w * e ^ 2 + (l / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2) := by
      dsimp [h0, s0]; field_simp [h1w.ne', hβ.ne']; ring
    have hdual0 : s0 * l - u * s0 ^ 2 + w * (max 0 (e - z * s0)) ^ 2 =
        w * e ^ 2 + (l / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2) := by
      rw [max_eq_right (sub_nonneg.mpr hs0_lt.le)]
      dsimp [s0, u]; field_simp [h1w.ne', hβ.ne']; ring
    refine ⟨h0, e, hh0_nn, le_rfl, hcon0.ge, hobj0, ?_, s0, hs0_pos.le, hdual0, ?_⟩
    · intro h' k' hh' hk' hc'
      linarith only [hweak h' k' s0 hh' hk' hc' hs0_pos.le, hdual0]
    · intro s' hs'
      linarith only [hweak h0 e s' hh0_nn le_rfl hcon0.ge hs', hobj0]
  · have hr2' : 2 * u * e / z ≤ l := le_of_not_gt hr2
    set s0 : ℝ := l / (2 * u)
    have hs0_nn : 0 ≤ s0 := div_nonneg hl (by positivity)
    have he_le_zs : e ≤ z * s0 := by
      have h1 : 2 * u * e ≤ l * z := (div_le_iff₀ hz).mp hr2'
      dsimp [s0]; rw [show z * (l / (2 * u)) = l * z / (2 * u) by ring, le_div_iff₀ (by positivity)]
      linarith only [h1]
    set h0 : ℝ := s0 * β
    set k0 : ℝ := s0 * z
    have hh0_nn : 0 ≤ h0 := mul_nonneg hs0_nn hβ.le
    have hk0_ge : e ≤ k0 := by dsimp [k0]; linarith only [he_le_zs]
    have hcon0 : 2 * ((1 - w) * β * h0 + w * z * k0) = l := by
      dsimp [h0, k0, s0, u]; field_simp [hu_pos.ne']
    have hobj0 : (1 - w) * h0 ^ 2 + w * k0 ^ 2 = l ^ 2 / (4 * u) := by
      dsimp [h0, k0, s0, u]; field_simp [hu_pos.ne']; ring
    have hdual0 : s0 * l - u * s0 ^ 2 + w * (max 0 (e - z * s0)) ^ 2 = l ^ 2 / (4 * u) := by
      rw [max_eq_left (sub_nonpos.mpr he_le_zs)]
      dsimp [s0]; field_simp [hu_pos.ne']; ring
    refine ⟨h0, k0, hh0_nn, hk0_ge, hcon0.ge, hobj0, ?_, s0, hs0_nn, hdual0, ?_⟩
    · intro h' k' hh' hk' hc'
      linarith only [hweak h' k' s0 hh' hk' hc' hs0_nn, hdual0]
    · intro s' hs'
      linarith only [hweak h0 k0 s' hh0_nn hk0_ge hcon0.ge hs', hobj0]

private lemma um3_comparability (w β z e l : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1) (hβ : 0 < β) (hz : 0 < z) (he : 0 ≤ e) (hl : 0 ≤ l)
    (h k : ℝ) (_hh_nn : 0 ≤ h) (hk_ge : e ≤ k) (hcon : l ≤ 2 * ((1 - w) * β * h + w * z * k))
    (hobj : (1 - w) * h ^ 2 + w * k ^ 2 = projD w β z e l) :
    let u := (1 - w) * β ^ 2 + w * z ^ 2
    max (w * e ^ 2) (l ^ 2 / (4 * u)) ≤ projD w β z e l ∧
    projD w β z e l ≤ 2 * max (w * e ^ 2) (l ^ 2 / (4 * u)) ∧
    min w (β ^ 2 / (4 * u)) * (e ^ 2 + l ^ 2 / β ^ 2) / 2 ≤ projD w β z e l ∧
    projD w β z e l ≤ (w + β ^ 2 / (4 * u)) * (e ^ 2 + l ^ 2 / β ^ 2) := by
  intro u
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hcomp_lo : max (w * e ^ 2) (l ^ 2 / (4 * u)) ≤ projD w β z e l := by
    refine max_le ?_ ?_
    · rw [← hobj]
      have ha : w * e ^ 2 ≤ w * k ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hk_ge 2) hw0.le
      have hb : 0 ≤ (1 - w) * h ^ 2 := mul_nonneg h1w.le (sq_nonneg h)
      linarith only [ha, hb]
    · rw [← hobj]
      have hsq : l ^ 2 ≤ (2 * ((1 - w) * β * h + w * z * k)) ^ 2 :=
        pow_le_pow_left₀ hl hcon 2
      have hcs : ((1 - w) * β * h + w * z * k) ^ 2 ≤ u * ((1 - w) * h ^ 2 + w * k ^ 2) := by
        dsimp [u]; nlinarith only [mul_nonneg (mul_nonneg h1w.le hw0.le) (sq_nonneg (β * k - z * h))]
      have h4 : l ^ 2 ≤ 4 * u * ((1 - w) * h ^ 2 + w * k ^ 2) := by
        nlinarith only [hsq, hcs]
      exact (div_le_iff₀ (by positivity : 0 < 4 * u)).mpr (by linarith only [h4])
  have hcomp_hi : projD w β z e l ≤ w * e ^ 2 + l ^ 2 / (4 * u) := by
    dsimp [projD]; split_ifs with hr1 hr2
    · linarith only [div_nonneg (sq_nonneg l) (by positivity : 0 ≤ 4 * u)]
    · have hid : (l / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2) ≤ l ^ 2 / (4 * u) := by
        set a : ℝ := (1 - w) * β ^ 2
        have ha_pos : 0 < a := by dsimp [a]; positivity
        have ha_le_u : a ≤ u := by dsimp [a, u]; linarith only [mul_nonneg hw0.le (sq_nonneg z)]
        have hl_lt : l * z ≤ 2 * u * e := ((lt_div_iff₀ hz).mp hr2).le
        have hA_nn : 0 ≤ l / 2 - w * z * e := by linarith only [lt_of_not_ge hr1]
        have h2wz : (u - a) * l ≤ 2 * u * (w * z * e) := by
          have hua : u - a = w * z ^ 2 := by dsimp [a, u]; ring
          rw [hua]
          have hmul := mul_le_mul_of_nonneg_left hl_lt (mul_pos hw0 hz).le
          linarith only [hmul, show w * z ^ 2 * l = w * z * (l * z) by ring,
            show 2 * u * (w * z * e) = w * z * (2 * u * e) by ring]
        have h2A : 2 * u * (l / 2 - w * z * e) ≤ a * l := by linarith only [h2wz]
        have hsq : (2 * u * (l / 2 - w * z * e)) ^ 2 ≤ (a * l) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) hA_nn) h2A 2
        have h1 : 4 * u ^ 2 * (l / 2 - w * z * e) ^ 2 ≤ a ^ 2 * l ^ 2 := by
          linarith only [hsq,
            show (2 * u * (l / 2 - w * z * e)) ^ 2 = 4 * u ^ 2 * (l / 2 - w * z * e) ^ 2 by ring,
            show (a * l) ^ 2 = a ^ 2 * l ^ 2 by ring]
        have h2 : a ^ 2 * l ^ 2 ≤ (u * a) * l ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [ha_pos, ha_le_u]) (sq_nonneg l)
        have h4u : 4 * u * (l / 2 - w * z * e) ^ 2 ≤ a * l ^ 2 := by
          have h3 : u * (4 * u * (l / 2 - w * z * e) ^ 2) ≤ u * (a * l ^ 2) := by
            linarith only [h1, h2,
              show u * (4 * u * (l / 2 - w * z * e) ^ 2) = 4 * u ^ 2 * (l / 2 - w * z * e) ^ 2 by ring,
              show u * (a * l ^ 2) = (u * a) * l ^ 2 by ring]
          exact le_of_mul_le_mul_left h3 hu_pos
        rw [div_le_div_iff₀ ha_pos (by positivity : 0 < 4 * u)]
        linarith only [h4u,
          show (l / 2 - w * z * e) ^ 2 * (4 * u) = 4 * u * (l / 2 - w * z * e) ^ 2 by ring,
          show l ^ 2 * a = a * l ^ 2 by ring]
      linarith only [hid]
    · linarith only [mul_nonneg hw0.le (sq_nonneg e)]
  have hcomp_equiv1 : min w (β ^ 2 / (4 * u)) * (e ^ 2 + l ^ 2 / β ^ 2) / 2 ≤ projD w β z e l := by
    set m := min w (β ^ 2 / (4 * u))
    have hmw : m ≤ w := min_le_left _ _
    have hmb : m ≤ β ^ 2 / (4 * u) := min_le_right _ _
    have h1 : m * e ^ 2 ≤ w * e ^ 2 := mul_le_mul_of_nonneg_right hmw (sq_nonneg e)
    have h2 : m * (l ^ 2 / β ^ 2) ≤ l ^ 2 / (4 * u) := by
      have hid : (β ^ 2 / (4 * u)) * (l ^ 2 / β ^ 2) = l ^ 2 / (4 * u) := by
        field_simp [hβ.ne', hu_pos.ne']
      calc
        m * (l ^ 2 / β ^ 2) ≤ (β ^ 2 / (4 * u)) * (l ^ 2 / β ^ 2) :=
          mul_le_mul_of_nonneg_right hmb (div_nonneg (sq_nonneg l) (sq_nonneg β))
        _ = l ^ 2 / (4 * u) := hid
    have h3 : m * (e ^ 2 + l ^ 2 / β ^ 2) / 2 ≤ (w * e ^ 2 + l ^ 2 / (4 * u)) / 2 := by
      linarith only [h1, h2, show m * (e ^ 2 + l ^ 2 / β ^ 2) = m * e ^ 2 + m * (l ^ 2 / β ^ 2) by ring]
    have h4 : (w * e ^ 2 + l ^ 2 / (4 * u)) / 2 ≤ max (w * e ^ 2) (l ^ 2 / (4 * u)) := by
      linarith only [le_max_left (w * e ^ 2) (l ^ 2 / (4 * u)),
        le_max_right (w * e ^ 2) (l ^ 2 / (4 * u))]
    exact le_trans h3 (le_trans h4 hcomp_lo)
  have hcomp_equiv2 : projD w β z e l ≤ (w + β ^ 2 / (4 * u)) * (e ^ 2 + l ^ 2 / β ^ 2) := by
    have hid : (β ^ 2 / (4 * u)) * (l ^ 2 / β ^ 2) = l ^ 2 / (4 * u) := by
      field_simp [hβ.ne', hu_pos.ne']
    have h1 : w * e ^ 2 ≤ (w + β ^ 2 / (4 * u)) * e ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [div_nonneg (sq_nonneg β) (by positivity : 0 ≤ 4 * u)]) (sq_nonneg e)
    have h2 : l ^ 2 / (4 * u) ≤ (w + β ^ 2 / (4 * u)) * (l ^ 2 / β ^ 2) := by
      rw [← hid]
      exact mul_le_mul_of_nonneg_right (by linarith only [hw0]) (div_nonneg (sq_nonneg l) (sq_nonneg β))
    linarith only [hcomp_hi, h1, h2,
      show (w + β ^ 2 / (4 * u)) * (e ^ 2 + l ^ 2 / β ^ 2) =
        (w + β ^ 2 / (4 * u)) * e ^ 2 + (w + β ^ 2 / (4 * u)) * (l ^ 2 / β ^ 2) by ring]
  have hcomp_hi2 : projD w β z e l ≤ 2 * max (w * e ^ 2) (l ^ 2 / (4 * u)) :=
    le_trans hcomp_hi (by
      linarith only [le_max_left (w * e ^ 2) (l ^ 2 / (4 * u)), le_max_right (w * e ^ 2) (l ^ 2 / (4 * u))])
  exact ⟨hcomp_lo, hcomp_hi2, hcomp_equiv1, hcomp_equiv2⟩

theorem um3_three_regime_projection_and_kkt (w β z e l : ℝ)
    (hw0 : 0 < w) (hw1 : w < 1) (hβ : 0 < β) (hz : 0 < z) (_hβz : β ≤ z)
    (he : 0 ≤ e) (hl : 0 ≤ l) :
    let u := (1 - w) * β ^ 2 + w * z ^ 2
    -- 1. Continuity at both regime transitions
    ((w * e ^ 2 + (2 * w * z * e / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2) = w * e ^ 2) ∧
     (w * e ^ 2 + ((2 * u * e / z) / 2 - w * z * e) ^ 2 / ((1 - w) * β ^ 2) = (2 * u * e / z) ^ 2 / (4 * u))) ∧
    -- 2. Primal feasibility and KKT optimality of `(h*, k*)` attaining `projD`
    (∃ h k : ℝ, 0 ≤ h ∧ e ≤ k ∧ l ≤ 2 * ((1 - w) * β * h + w * z * k) ∧
      (1 - w) * h ^ 2 + w * k ^ 2 = projD w β z e l ∧
      (∀ h' k' : ℝ, 0 ≤ h' → e ≤ k' → l ≤ 2 * ((1 - w) * β * h' + w * z * k') →
        projD w β z e l ≤ (1 - w) * h' ^ 2 + w * k' ^ 2) ∧
      (∃ s : ℝ, 0 ≤ s ∧
        s * l - u * s ^ 2 + w * (max 0 (e - z * s)) ^ 2 = projD w β z e l ∧
        (∀ s' : ℝ, 0 ≤ s' →
          s' * l - u * s' ^ 2 + w * (max 0 (e - z * s')) ^ 2 ≤ projD w β z e l))) ∧
    -- 3. Two-sided comparability: `max (w e^2) (l^2/(4u)) ≤ projD ≤ w e^2 + l^2/(4u)`
    (max (w * e ^ 2) (l ^ 2 / (4 * u)) ≤ projD w β z e l ∧
     projD w β z e l ≤ 2 * max (w * e ^ 2) (l ^ 2 / (4 * u)) ∧
     min w (β ^ 2 / (4 * u)) * (e ^ 2 + l ^ 2 / β ^ 2) / 2 ≤ projD w β z e l ∧
     projD w β z e l ≤ (w + β ^ 2 / (4 * u)) * (e ^ 2 + l ^ 2 / β ^ 2)) := by
  intro u
  have hk := um3_kinks w β z e hw0 hw1 hβ hz
  have hkkt := um3_kkt w β z e l hw0 hw1 hβ hz he hl
  rcases hkkt with ⟨h, k, hh_nn, hk_ge, hcon, hobj, hprimal_opt, s, hs_nn, hdual, hdual_opt⟩
  have hcomp := um3_comparability w β z e l hw0 hw1 hβ hz he hl h k hh_nn hk_ge hcon hobj
  exact ⟨hk, ⟨h, k, hh_nn, hk_ge, hcon, hobj, hprimal_opt, s, hs_nn, hdual, hdual_opt⟩, hcomp⟩

/-- Tangency polynomial `tanPoly z = (1 + z)^7 * (1 - z)^3` for `b = 2/5`. -/
noncomputable def tanPolyTwoFifths (z : ℝ) : ℝ :=
  (1 + z) ^ 7 * (1 - z) ^ 3

/-- Mixed e^4 leading coefficient at `(w = 1/1024, β = 3/5, t = 2/5)` as a function of `z`. -/
noncomputable def mixedE4Coeff (z : ℝ) : ℝ :=
  let w : ℝ := 1 / 1024
  let β : ℝ := 3 / 5
  let t : ℝ := 2 / 5
  let mixed : ℝ := w + ((1 / 2 - w) * z) ^ 2 / ((1 - w) * β ^ 2)
  let d : ℝ := z - t + (β ^ 2 - t ^ 2) / (z - t)
  mixed ^ 2 / (2 * w * d ^ 2 * (1 - z ^ 2))

/-- Additive e^4 leading coefficient at `(w = 1/1024, β = 3/5, t = 2/5)` as a function of `z`. -/
noncomputable def additiveE4Coeff (z : ℝ) : ℝ :=
  let w : ℝ := 1 / 1024
  let β : ℝ := 3 / 5
  let t : ℝ := 2 / 5
  let u : ℝ := (1 - w) * β ^ 2 + w * z ^ 2
  let alone : ℝ := z ^ 2 / (4 * u)
  let d : ℝ := z - t + (β ^ 2 - t ^ 2) / (z - t)
  (w + alone) ^ 2 / (2 * w * d ^ 2 * (1 - z ^ 2))

/-- `UM3a`: Fixed-allocation tangency & 3-regime e^4 coefficient at `b = 2/5`
(`β = 3/5, w = 1/1024`).

**Explicit scope note (`UMT_ACCEPTANCE_MATRIX.md` §7 `O`)**: This theorem establishes
fixed-allocation tangency and 3-regime constants only; variable scheduling leading
constants are NOT claimed.

1. Certifies existence and uniqueness of `z = x_{2/5} ∈ (0.716558703073, 0.716558703074)`
   satisfying `(z - 2/5) * phiCapDeriv z = phiCap z` (via `tanRoot_two_fifths_poly_equiv`
   and 15-digit polynomial bracketing).
2. Certifies `148.70487321165 ≤ mixedE4Coeff z ≤ 148.70487321167` strictly below the
   additive bound `[149.45323472231, 149.45323472233]`.
3. Establishes the near-contact second-order rate bracket `(1 - 4 * margin, 1 + 4 * margin)`. -/
theorem um3a_fixed_allocation_tangency_and_e4_coeff :
    -- 1. Existence & uniqueness of z = x_{2/5} in (0.716558703073, 0.716558703074)
    (∃! z : ℝ, (2 / 5 : ℝ) < z ∧ z < 1 ∧ (z - 2 / 5) * phiCapDeriv z = phiCap z) ∧
    (∀ z : ℝ, (2 / 5 : ℝ) < z → z < 1 → (z - 2 / 5) * phiCapDeriv z = phiCap z →
      (0.716558703073 : ℝ) < z ∧ z < (0.716558703074 : ℝ) ∧
      (148.70487321165 : ℝ) ≤ mixedE4Coeff z ∧ mixedE4Coeff z ≤ (148.70487321167 : ℝ) ∧
      (149.45323472231 : ℝ) ≤ additiveE4Coeff z ∧ additiveE4Coeff z ≤ (149.45323472233 : ℝ) ∧
      mixedE4Coeff z < additiveE4Coeff z) ∧
    -- 2. Near-contact second-order rate bracket around tangent z
    (∀ (w z t alpha d margin : ℝ),
      0 < w → 0 < d → 0 < t → t < z → z < 1 → 0 < alpha → 0 < margin → margin ≤ 1 / 100 →
      let dx : ℝ := alpha / (w * d)
      let left : ℝ := z + dx * (1 - margin)
      let right : ℝ := z + dx * (1 + margin)
      right < 1 →
      dx / (z - t) ≤ margin / 10 →
      2 * z * dx / (1 - z ^ 2) ≤ margin / 10 →
      let lead : ℝ := alpha ^ 2 / (2 * w * d ^ 2 * (1 - z ^ 2))
      let low : ℝ := w * (z - t) * (left - z) ^ 2 / (2 * (right - t) * (1 - z ^ 2))
      let high : ℝ := w * (z - t) * (right - z) ^ 2 / (2 * (left - t) * (1 - right ^ 2))
      (1 - 4 * margin) * lead < low ∧ low < high ∧ high < (1 + 4 * margin) * lead) := by
  have hpoly_deriv : ∀ x : ℝ,
      HasDerivAt tanPolyTwoFifths ((1 + x) ^ 6 * (1 - x) ^ 2 * (4 - 10 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ 7) (7 * (1 + x) ^ 6) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      simpa using ha.fun_pow 7
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 3) (-3 * (1 - x) ^ 2) x := by
      have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hp := hb.fun_pow 3
      convert hp using 1; ring
    have hm := h1.fun_mul h2
    unfold tanPolyTwoFifths
    convert hm using 1
    ring
  have hpoly_anti : StrictAntiOn tanPolyTwoFifths (Set.Icc (2 / 5 : ℝ) 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun x => (1 + x) ^ 6 * (1 - x) ^ 2 * (4 - 10 * x))
      (convex_Icc (2 / 5) 1)
      (fun x _ => (hpoly_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hpoly_deriv x).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Set.Ioo (2 / 5 : ℝ) 1 := by simpa [interior_Icc] using hx
    have h1 : 0 < (1 + x) ^ 6 := pow_pos (by linarith [hx'.1]) 6
    have h2 : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith [hx'.2])
    have h3 : 4 - 10 * x < 0 := by linarith [hx'.1]
    exact mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
  set zlo : ℝ := 716558703073962 / 10 ^ 15
  set zhi : ℝ := 716558703073963 / 10 ^ 15
  have hzlo_gt : 1 < tanPolyTwoFifths zlo := by
    dsimp [tanPolyTwoFifths, zlo]; norm_num
  have hzhi_lt : tanPolyTwoFifths zhi < 1 := by
    dsimp [tanPolyTwoFifths, zhi]; norm_num
  have hbracket : ∀ z : ℝ, (2 / 5 : ℝ) < z → z < 1 →
      (z - 2 / 5) * phiCapDeriv z = phiCap z → zlo < z ∧ z < zhi := by
    intro z hz25 hz1 htan
    have heq1 : tanPolyTwoFifths z = 1 :=
      (tanRoot_two_fifths_poly_equiv (by linarith) hz1).mp htan
    have hmem_z : z ∈ Set.Icc (2 / 5 : ℝ) 1 := ⟨hz25.le, hz1.le⟩
    have hmem_lo : zlo ∈ Set.Icc (2 / 5 : ℝ) 1 := by dsimp [zlo]; constructor <;> norm_num
    have hmem_hi : zhi ∈ Set.Icc (2 / 5 : ℝ) 1 := by dsimp [zhi]; constructor <;> norm_num
    constructor
    · by_contra hle
      have hle' : z ≤ zlo := le_of_not_gt hle
      rcases eq_or_lt_of_le hle' with rfl | hlt
      · linarith
      · have := hpoly_anti hmem_z hmem_lo hlt; linarith
    · by_contra hge
      have hge' : zhi ≤ z := le_of_not_gt hge
      rcases eq_or_lt_of_le hge' with rfl | hlt
      · linarith
      · have := hpoly_anti hmem_hi hmem_z hlt; linarith
  have hex_uniq : ∃! z : ℝ, (2 / 5 : ℝ) < z ∧ z < 1 ∧ (z - 2 / 5) * phiCapDeriv z = phiCap z := by
    have hcont : Continuous tanPolyTwoFifths := by unfold tanPolyTwoFifths; fun_prop
    have hmem1 : (1 : ℝ) ∈ Set.Icc (tanPolyTwoFifths zhi) (tanPolyTwoFifths zlo) :=
      ⟨hzhi_lt.le, hzlo_gt.le⟩
    obtain ⟨z0, hz0_icc, hz0_eq⟩ := intermediate_value_Icc'
      (by dsimp [zlo, zhi]; norm_num) hcont.continuousOn hmem1
    have hz0_25 : (2 / 5 : ℝ) < z0 := lt_of_lt_of_le (by dsimp [zlo]; norm_num) hz0_icc.1
    have hz0_1 : z0 < 1 := lt_of_le_of_lt hz0_icc.2 (by dsimp [zhi]; norm_num)
    have hz0_tan : (z0 - 2 / 5) * phiCapDeriv z0 = phiCap z0 :=
      (tanRoot_two_fifths_poly_equiv (by linarith) hz0_1).mpr hz0_eq
    refine ⟨z0, ⟨hz0_25, hz0_1, hz0_tan⟩, ?_⟩
    rintro z' ⟨hz'_25, hz'_1, hz'_tan⟩
    have hp0 : tanPolyTwoFifths z0 = 1 := hz0_eq
    have hp' : tanPolyTwoFifths z' = 1 := (tanRoot_two_fifths_poly_equiv (by linarith) hz'_1).mp hz'_tan
    exact hpoly_anti.injOn ⟨hz'_25.le, hz'_1.le⟩ ⟨hz0_25.le, hz0_1.le⟩ (hp'.trans hp0.symm)
  refine ⟨hex_uniq, ?_, ?_⟩
  · intro z hz25 hz1 htan
    obtain ⟨hz_lo, hz_hi⟩ := hbracket z hz25 hz1 htan
    have h12_lo : (0.716558703073 : ℝ) < z := by dsimp [zlo] at hz_lo; linarith
    have h12_hi : z < (0.716558703074 : ℝ) := by dsimp [zhi] at hz_hi; linarith
    set w : ℝ := 1 / 1024
    set β : ℝ := 3 / 5
    set t : ℝ := 2 / 5
    -- Monotonicity bounds on `[zlo, zhi]` for `mixed`, `u`, `alone`, `d`, `1 - z^2`
    have hz_pos : 0 < z := by linarith
    have hzlo_pos : 0 < zlo := by dsimp [zlo]; norm_num
    have hzhi_lt1 : zhi < 1 := by dsimp [zhi]; norm_num
    have hzt_pos : 0 < z - t := by dsimp [t, zlo] at hz_lo ⊢; linarith
    have hzt_lo_pos : 0 < zlo - t := by dsimp [t, zlo]; norm_num
    have hzt_hi_pos : 0 < zhi - t := by dsimp [t, zhi]; norm_num
    have hmixed_b : w + ((1 / 2 - w) * zlo) ^ 2 / ((1 - w) * β ^ 2) ≤
        w + ((1 / 2 - w) * z) ^ 2 / ((1 - w) * β ^ 2) ∧
        w + ((1 / 2 - w) * z) ^ 2 / ((1 - w) * β ^ 2) ≤
        w + ((1 / 2 - w) * zhi) ^ 2 / ((1 - w) * β ^ 2) := by
      have hsq : zlo ^ 2 ≤ z ^ 2 ∧ z ^ 2 ≤ zhi ^ 2 :=
        ⟨pow_le_pow_left₀ hzlo_pos.le hz_lo.le 2, pow_le_pow_left₀ hz_pos.le hz_hi.le 2⟩
      have hden_pos : 0 < (1 - w) * β ^ 2 := by dsimp [w, β]; norm_num
      have hc_nn : 0 ≤ (1 / 2 - w) ^ 2 := sq_nonneg _
      have h1 : ((1 / 2 - w) * zlo) ^ 2 ≤ ((1 / 2 - w) * z) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hsq.1 hc_nn
      have h2 : ((1 / 2 - w) * z) ^ 2 ≤ ((1 / 2 - w) * zhi) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hsq.2 hc_nn
      exact ⟨add_le_add_right (div_le_div_of_nonneg_right h1 hden_pos.le) w,
        add_le_add_right (div_le_div_of_nonneg_right h2 hden_pos.le) w⟩
    have hu_b : (1 - w) * β ^ 2 + w * zlo ^ 2 ≤ (1 - w) * β ^ 2 + w * z ^ 2 ∧
        (1 - w) * β ^ 2 + w * z ^ 2 ≤ (1 - w) * β ^ 2 + w * zhi ^ 2 := by
      have hsq : zlo ^ 2 ≤ z ^ 2 ∧ z ^ 2 ≤ zhi ^ 2 :=
        ⟨pow_le_pow_left₀ hzlo_pos.le hz_lo.le 2, pow_le_pow_left₀ hz_pos.le hz_hi.le 2⟩
      have hw_nn : 0 ≤ w := by dsimp [w]; norm_num
      exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hsq.1 hw_nn) _,
        add_le_add_right (mul_le_mul_of_nonneg_left hsq.2 hw_nn) _⟩
    have halone_b :
        zlo ^ 2 / (4 * ((1 - w) * β ^ 2 + w * zhi ^ 2)) ≤
          z ^ 2 / (4 * ((1 - w) * β ^ 2 + w * z ^ 2)) ∧
        z ^ 2 / (4 * ((1 - w) * β ^ 2 + w * z ^ 2)) ≤
          zhi ^ 2 / (4 * ((1 - w) * β ^ 2 + w * zlo ^ 2)) := by
      have hsq : zlo ^ 2 ≤ z ^ 2 ∧ z ^ 2 ≤ zhi ^ 2 :=
        ⟨pow_le_pow_left₀ hzlo_pos.le hz_lo.le 2, pow_le_pow_left₀ hz_pos.le hz_hi.le 2⟩
      have hu_lo_pos : 0 < (1 - w) * β ^ 2 + w * zlo ^ 2 := by dsimp [w, β, zlo]; norm_num
      have hu_z_pos : 0 < (1 - w) * β ^ 2 + w * z ^ 2 := by linarith [hu_b.1]
      have hu_hi_pos : 0 < (1 - w) * β ^ 2 + w * zhi ^ 2 := by linarith [hu_b.2]
      constructor
      · exact div_le_div₀ (sq_nonneg z) hsq.1 (mul_pos (by norm_num) hu_z_pos) (by linarith [hu_b.2])
      · exact div_le_div₀ (sq_nonneg zhi) hsq.2 (mul_pos (by norm_num) hu_lo_pos) (by linarith [hu_b.1])
    -- `d(z) = z - t + (β^2 - t^2)/(z - t)` is decreasing on `[zlo, zhi]` because `(z1 - t)*(z2 - t) < 1/5 = β^2 - t^2`!
    have hd_anti : ∀ {z1 z2 : ℝ}, zlo ≤ z1 → z1 ≤ z2 → z2 ≤ zhi →
        z2 - t + (β ^ 2 - t ^ 2) / (z2 - t) ≤ z1 - t + (β ^ 2 - t ^ 2) / (z1 - t) := by
      intro z1 z2 h1 h12 h2
      have h1t : 0 < z1 - t := by linarith [hzt_lo_pos]
      have h2t : 0 < z2 - t := by linarith [h1t, h12]
      have hid : z1 - t + (β ^ 2 - t ^ 2) / (z1 - t) - (z2 - t + (β ^ 2 - t ^ 2) / (z2 - t)) =
          (z2 - z1) * ((β ^ 2 - t ^ 2) - (z1 - t) * (z2 - t)) / ((z1 - t) * (z2 - t)) := by
        field_simp [h1t.ne', h2t.ne']; ring
      have hprod : (z1 - t) * (z2 - t) ≤ β ^ 2 - t ^ 2 := by
        have h1_hi : z1 - t ≤ zhi - t := by linarith
        have h2_hi : z2 - t ≤ zhi - t := by linarith
        have hle : (z1 - t) * (z2 - t) ≤ (zhi - t) ^ 2 := by
          rw [sq]; exact mul_le_mul h1_hi h2_hi h2t.le hzt_hi_pos.le
        have hnum : (zhi - t) ^ 2 ≤ β ^ 2 - t ^ 2 := by dsimp [zhi, t, β]; norm_num
        exact le_trans hle hnum
      have hdiff_nn : 0 ≤ (z2 - z1) * ((β ^ 2 - t ^ 2) - (z1 - t) * (z2 - t)) / ((z1 - t) * (z2 - t)) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hprod)) (mul_pos h1t h2t).le
      linarith [hid, hdiff_nn]
    have hd_b : zhi - t + (β ^ 2 - t ^ 2) / (zhi - t) ≤ z - t + (β ^ 2 - t ^ 2) / (z - t) ∧
        z - t + (β ^ 2 - t ^ 2) / (z - t) ≤ zlo - t + (β ^ 2 - t ^ 2) / (zlo - t) :=
      ⟨hd_anti hz_lo.le hz_hi.le le_rfl, hd_anti le_rfl hz_lo.le hz_hi.le⟩
    have hd_lo_pos : 0 < zhi - t + (β ^ 2 - t ^ 2) / (zhi - t) := by
      dsimp [zhi, t, β]; norm_num
    have h1z2_b : 1 - zhi ^ 2 ≤ 1 - z ^ 2 ∧ 1 - z ^ 2 ≤ 1 - zlo ^ 2 := by
      have hsq : zlo ^ 2 ≤ z ^ 2 ∧ z ^ 2 ≤ zhi ^ 2 :=
        ⟨pow_le_pow_left₀ hzlo_pos.le hz_lo.le 2, pow_le_pow_left₀ hz_pos.le hz_hi.le 2⟩
      constructor <;> linarith
    have h1z2_lo_pos : 0 < 1 - zhi ^ 2 := by dsimp [zhi]; norm_num
    have hmix_lo_num : (148.70487321165 : ℝ) ≤
        (w + ((1 / 2 - w) * zlo) ^ 2 / ((1 - w) * β ^ 2)) ^ 2 /
          (2 * w * (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 * (1 - zlo ^ 2)) := by
      dsimp [w, β, t, zlo]; norm_num
    have hmix_hi_num :
        (w + ((1 / 2 - w) * zhi) ^ 2 / ((1 - w) * β ^ 2)) ^ 2 /
          (2 * w * (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 * (1 - zhi ^ 2)) ≤
          (148.70487321167 : ℝ) := by
      dsimp [w, β, t, zhi]; norm_num
    have hadd_lo_num : (149.45323472231 : ℝ) ≤
        (w + zlo ^ 2 / (4 * ((1 - w) * β ^ 2 + w * zhi ^ 2))) ^ 2 /
          (2 * w * (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 * (1 - zlo ^ 2)) := by
      dsimp [w, β, t, zlo, zhi]; norm_num
    have hadd_hi_num :
        (w + zhi ^ 2 / (4 * ((1 - w) * β ^ 2 + w * zlo ^ 2))) ^ 2 /
          (2 * w * (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 * (1 - zhi ^ 2)) ≤
          (149.45323472233 : ℝ) := by
      dsimp [w, β, t, zlo, zhi]; norm_num
    have hmixed_eval :
        (w + ((1 / 2 - w) * zlo) ^ 2 / ((1 - w) * β ^ 2)) ^ 2 /
          (2 * w * (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 * (1 - zlo ^ 2)) ≤ mixedE4Coeff z ∧
        mixedE4Coeff z ≤
        (w + ((1 / 2 - w) * zhi) ^ 2 / ((1 - w) * β ^ 2)) ^ 2 /
          (2 * w * (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 * (1 - zhi ^ 2)) := by
      dsimp [mixedE4Coeff]
      have hmn : 0 ≤ w + ((1 / 2 - w) * zlo) ^ 2 / ((1 - w) * β ^ 2) := by
        dsimp [w, β]; positivity
      have hw_pos : 0 < w := by dsimp [w]; norm_num
      have hden_lo : 2 * w * (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 * (1 - zhi ^ 2) ≤
          2 * w * (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 * (1 - z ^ 2) := by
        have hsq : (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 ≤
            (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 :=
          pow_le_pow_left₀ hd_lo_pos.le hd_b.1 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) h1z2_b.1
          h1z2_lo_pos.le (by positivity)
      have hden_hi : 2 * w * (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 * (1 - z ^ 2) ≤
          2 * w * (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 * (1 - zlo ^ 2) := by
        have hsq : (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 ≤
            (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 :=
          pow_le_pow_left₀ (le_trans hd_lo_pos.le hd_b.1) hd_b.2 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) h1z2_b.2
          (by linarith) (by positivity)
      constructor
      · refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hmn hmixed_b.1 2)
          (mul_pos (mul_pos (by positivity) (sq_pos_of_pos (lt_of_lt_of_le hd_lo_pos hd_b.1)))
            (by linarith)) hden_hi
      · refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (le_trans hmn hmixed_b.1) hmixed_b.2 2)
          (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hd_lo_pos)) h1z2_lo_pos) hden_lo
    have hadd_eval :
        (w + zlo ^ 2 / (4 * ((1 - w) * β ^ 2 + w * zhi ^ 2))) ^ 2 /
          (2 * w * (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 * (1 - zlo ^ 2)) ≤ additiveE4Coeff z ∧
        additiveE4Coeff z ≤
        (w + zhi ^ 2 / (4 * ((1 - w) * β ^ 2 + w * zlo ^ 2))) ^ 2 /
          (2 * w * (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 * (1 - zhi ^ 2)) := by
      dsimp [additiveE4Coeff]
      have hw_pos : 0 < w := by dsimp [w]; norm_num
      have han : 0 ≤ w + zlo ^ 2 / (4 * ((1 - w) * β ^ 2 + w * zhi ^ 2)) := by
        dsimp [w, β, zlo, zhi]; positivity
      have hden_lo : 2 * w * (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 * (1 - zhi ^ 2) ≤
          2 * w * (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 * (1 - z ^ 2) := by
        have hsq : (zhi - t + (β ^ 2 - t ^ 2) / (zhi - t)) ^ 2 ≤
            (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 :=
          pow_le_pow_left₀ hd_lo_pos.le hd_b.1 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) h1z2_b.1
          h1z2_lo_pos.le (by positivity)
      have hden_hi : 2 * w * (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 * (1 - z ^ 2) ≤
          2 * w * (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 * (1 - zlo ^ 2) := by
        have hsq : (z - t + (β ^ 2 - t ^ 2) / (z - t)) ^ 2 ≤
            (zlo - t + (β ^ 2 - t ^ 2) / (zlo - t)) ^ 2 :=
          pow_le_pow_left₀ (le_trans hd_lo_pos.le hd_b.1) hd_b.2 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) h1z2_b.2
          (by linarith) (by positivity)
      constructor
      · refine div_le_div₀ (sq_nonneg _)
          (pow_le_pow_left₀ han (add_le_add_right halone_b.1 w) 2)
          (mul_pos (mul_pos (by positivity) (sq_pos_of_pos (lt_of_lt_of_le hd_lo_pos hd_b.1)))
            (by linarith)) hden_hi
      · refine div_le_div₀ (sq_nonneg _)
          (pow_le_pow_left₀ (le_trans han (add_le_add_right halone_b.1 w)) (add_le_add_right halone_b.2 w) 2)
          (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hd_lo_pos)) h1z2_lo_pos) hden_lo
    exact ⟨h12_lo, h12_hi, le_trans hmix_lo_num hmixed_eval.1, le_trans hmixed_eval.2 hmix_hi_num,
      le_trans hadd_lo_num hadd_eval.1, le_trans hadd_eval.2 hadd_hi_num,
      lt_of_le_of_lt (le_trans hmixed_eval.2 hmix_hi_num) (by linarith [hadd_lo_num, hadd_eval.1])⟩
  · intro w z t alpha d margin hw hd ht htz hz1 hα hm0 hm1 dx left right hright1 hdx1 hdx2 lead low high
    have hdx_pos : 0 < dx := div_pos hα (mul_pos hw hd)
    have hz_pos : 0 < z := lt_trans ht htz
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith only [hz_pos, hz1]
    have hzt : 0 < z - t := sub_pos.mpr htz
    have hleft_gt : z < left := by
      dsimp [left]; linarith only [mul_pos hdx_pos (by linarith only [hm1] : 0 < 1 - margin)]
    have hright_gt_left : left < right := by
      dsimp [left, right]; linarith only [mul_pos hdx_pos hm0]
    have hright_gt : z < right := lt_trans hleft_gt hright_gt_left
    have hr_t : 0 < right - t := by linarith only [hzt, hright_gt]
    have hl_t : 0 < left - t := by linarith only [hzt, hleft_gt]
    have h1r2 : 0 < 1 - right ^ 2 := by nlinarith only [hz_pos, hright_gt, hright1]
    have hlead_pos : 0 < lead := by dsimp [lead]; positivity
    have hlow_eq : low = lead * ((1 - margin) ^ 2 * (z - t) / (right - t)) := by
      dsimp [low, lead, left, dx]
      field_simp [hw.ne', hd.ne', h1z2.ne', hr_t.ne']; ring
    have hhigh_eq : high = lead * ((1 + margin) ^ 2 * ((z - t) / (left - t)) * ((1 - z ^ 2) / (1 - right ^ 2))) := by
      dsimp [high, lead, right, dx]
      field_simp [hw.ne', hd.ne', h1z2.ne', hl_t.ne', h1r2.ne']; ring
    have hlow_lt : (1 - 4 * margin) * lead < low := by
      rw [hlow_eq]
      have hratio : 1 - margin / 5 < (z - t) / (right - t) := by
        rw [lt_div_iff₀ hr_t]
        have hr_eq : right - t = (z - t) + dx * (1 + margin) := by dsimp [right]; ring
        rw [hr_eq]
        have hdx_le : dx ≤ (margin / 10) * (z - t) := (div_le_iff₀ hzt).mp hdx1
        have h1 : dx * (1 + margin) ≤ (margin / 10) * (1 + margin) * (z - t) := by
          have := mul_le_mul_of_nonneg_right hdx_le (by linarith only [hm0] : 0 ≤ 1 + margin)
          linarith only [this]
        have hcoef : (1 - margin / 5) * (1 + (margin / 10) * (1 + margin)) < 1 := by
          have hm2 : margin ^ 2 ≤ margin / 100 := by nlinarith only [hm0, hm1]
          have hm10 : margin / 10 * (1 + margin) ≤ margin * 101 / 1000 := by
            linarith only [hm0, hm1, hm2,
              show margin / 10 * (1 + margin) = margin / 10 + margin ^ 2 / 10 by ring]
          have h1m5_nn : 0 ≤ 1 - margin / 5 := by linarith only [hm1]
          have hmul : (1 - margin / 5) * (1 + (margin / 10) * (1 + margin)) ≤
              (1 - margin / 5) * (1 + margin * 101 / 1000) :=
            mul_le_mul_of_nonneg_left (by linarith only [hm10]) h1m5_nn
          have hquad : (1 - margin / 5) * (1 + margin * 101 / 1000) < 1 := by
            nlinarith only [hm0, hm1]
          linarith only [hmul, hquad]
        have hmul1 : (1 - margin / 5) * ((z - t) + dx * (1 + margin)) ≤
            (1 - margin / 5) * (1 + (margin / 10) * (1 + margin)) * (z - t) := by
          have h1m5 : 0 ≤ 1 - margin / 5 := by linarith only [hm1]
          nlinarith only [h1m5, h1]
        have hmul2 : (1 - margin / 5) * (1 + (margin / 10) * (1 + margin)) * (z - t) < 1 * (z - t) :=
          mul_lt_mul_of_pos_right hcoef hzt
        linarith only [hmul1, hmul2]
      have h2 : (1 - 4 * margin) < (1 - margin) ^ 2 * (1 - margin / 5) := by
        have hsq_m : 1 - 2 * margin ≤ (1 - margin) ^ 2 := by nlinarith only [sq_nonneg margin]
        have h1m5_pos : 0 < 1 - margin / 5 := by linarith only [hm1]
        have hmul : (1 - 2 * margin) * (1 - margin / 5) ≤ (1 - margin) ^ 2 * (1 - margin / 5) :=
          mul_le_mul_of_nonneg_right hsq_m h1m5_pos.le
        have hquad : 1 - 4 * margin < (1 - 2 * margin) * (1 - margin / 5) := by
          nlinarith only [hm0, hm1]
        linarith only [hmul, hquad]
      have h3 : (1 - margin) ^ 2 * (1 - margin / 5) < (1 - margin) ^ 2 * ((z - t) / (right - t)) :=
        mul_lt_mul_of_pos_left hratio (sq_pos_of_pos (by linarith only [hm1] : 0 < 1 - margin))
      have hmul_eq : (1 - margin) ^ 2 * ((z - t) / (right - t)) =
          (1 - margin) ^ 2 * (z - t) / (right - t) := by ring
      rw [← hmul_eq, mul_comm lead _]
      exact mul_lt_mul_of_pos_right (lt_trans h2 h3) hlead_pos
    have hlow_high : low < high := by
      dsimp [low, high]
      have hnum : (left - z) ^ 2 < (right - z) ^ 2 := by
        have h1 : left - z = dx * (1 - margin) := by dsimp [left]; ring
        have h2 : right - z = dx * (1 + margin) := by dsimp [right]; ring
        rw [h1, h2]
        have ha_nn : 0 ≤ dx * (1 - margin) := mul_nonneg hdx_pos.le (by linarith only [hm1])
        have hab : dx * (1 - margin) < dx * (1 + margin) := by nlinarith only [hdx_pos, hm0]
        exact pow_lt_pow_left₀ hab ha_nn (by norm_num)
      have hden1 : left - t < right - t := sub_lt_sub_right hright_gt_left t
      have hden2 : 1 - right ^ 2 < 1 - z ^ 2 := by nlinarith only [hz_pos, hright_gt]
      have hden : 2 * (left - t) * (1 - right ^ 2) < 2 * (right - t) * (1 - z ^ 2) := by
        have hden0 : (left - t) * (1 - right ^ 2) < (right - t) * (1 - z ^ 2) :=
          mul_lt_mul'' hden1 hden2 hl_t.le h1r2.le
        linarith only [hden0]
      exact div_lt_div₀ (mul_lt_mul_of_pos_left hnum (mul_pos hw hzt)) hden.le
        (by positivity) (mul_pos (mul_pos two_pos hl_t) h1r2)
    have hhigh_lt : high < (1 + 4 * margin) * lead := by
      rw [hhigh_eq]
      have hzt_le : (z - t) / (left - t) ≤ 1 := (div_le_one hl_t).mpr (sub_le_sub_right hleft_gt.le t)
      have hz_den : (1 - z ^ 2) / (1 - right ^ 2) < 1 + margin / 2 := by
        rw [div_lt_iff₀ h1r2]
        have h1 : 1 - right ^ 2 = (1 - z ^ 2) - dx * (1 + margin) * (2 * z + dx * (1 + margin)) := by
          dsimp [right]; ring
        have h2 : 2 * z * dx ≤ (margin / 10) * (1 - z ^ 2) := (div_le_iff₀ h1z2).mp hdx2
        have hdx_le : dx ≤ (margin / 10) * (z - t) := (div_le_iff₀ hzt).mp hdx1
        have hdx_lt_z : dx ≤ (margin / 10) * z := by nlinarith only [hdx_le, ht, hm0]
        have hdx_sq : dx ^ 2 ≤ (margin / 10) ^ 2 * (1 - z ^ 2) := by
          have hsq1 : dx ^ 2 ≤ (margin / 10) * (z * dx) := by
            rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hdx_lt_z hdx_pos.le
          nlinarith only [hsq1, h2, hm0]
        have hdiff_bound : dx * (1 + margin) * (2 * z + dx * (1 + margin)) =
            (1 + margin) * (2 * z * dx) + (1 + margin) ^ 2 * dx ^ 2 := by ring
        have hcoef_b : (1 + margin) * (margin / 10) + (1 + margin) ^ 2 * (margin / 10) ^ 2 ≤
            margin / 6 := by
          have hm2 : margin ^ 2 ≤ margin / 100 := by nlinarith only [hm0, hm1]
          have h1m_sq : (1 + margin) ^ 2 ≤ 2 := by nlinarith only [hm0, hm1]
          have hm10_sq : (margin / 10) ^ 2 ≤ margin / 1000 := by
            rw [show (margin / 10) ^ 2 = margin ^ 2 / 100 by ring]
            linarith only [hm2, hm0]
          have hp1 : (1 + margin) * (margin / 10) ≤ margin * 101 / 1000 := by
            nlinarith only [hm0, hm1]
          have hp2 : (1 + margin) ^ 2 * (margin / 10) ^ 2 ≤ 2 * (margin / 1000) := by
            nlinarith only [h1m_sq, hm10_sq, hm0]
          linarith only [hp1, hp2, hm0]
        have hdb1 : dx * (1 + margin) * (2 * z + dx * (1 + margin)) ≤ (margin / 6) * (1 - z ^ 2) := by
          rw [hdiff_bound]
          have ha : (1 + margin) * (2 * z * dx) ≤ (1 + margin) * ((margin / 10) * (1 - z ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith only [hm0])
          have hb : (1 + margin) ^ 2 * dx ^ 2 ≤ (1 + margin) ^ 2 * ((margin / 10) ^ 2 * (1 - z ^ 2)) :=
            mul_le_mul_of_nonneg_left hdx_sq (sq_nonneg _)
          have hc : (1 + margin) * ((margin / 10) * (1 - z ^ 2)) +
              (1 + margin) ^ 2 * ((margin / 10) ^ 2 * (1 - z ^ 2)) =
              ((1 + margin) * (margin / 10) + (1 + margin) ^ 2 * (margin / 10) ^ 2) * (1 - z ^ 2) := by
            ring
          have hd : ((1 + margin) * (margin / 10) + (1 + margin) ^ 2 * (margin / 10) ^ 2) * (1 - z ^ 2) ≤
              (margin / 6) * (1 - z ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef_b h1z2.le
          linarith only [ha, hb, hc, hd]
        have hcomb : (1 + margin / 2) * (1 - margin / 6) > 1 := by nlinarith only [hm0, hm1]
        have hlb_r : (1 - margin / 6) * (1 - z ^ 2) ≤ 1 - right ^ 2 := by linarith only [h1, hdb1]
        have hmul1 : (1 + margin / 2) * ((1 - margin / 6) * (1 - z ^ 2)) ≤ (1 + margin / 2) * (1 - right ^ 2) :=
          mul_le_mul_of_nonneg_left hlb_r (by linarith only [hm0])
        have hmul2 : 1 * (1 - z ^ 2) < (1 + margin / 2) * (1 - margin / 6) * (1 - z ^ 2) :=
          mul_lt_mul_of_pos_right hcomb h1z2
        linarith only [hmul1, hmul2]
      have h1 : (1 + margin) ^ 2 * ((z - t) / (left - t)) * ((1 - z ^ 2) / (1 - right ^ 2)) ≤
          (1 + margin) ^ 2 * 1 * ((1 - z ^ 2) / (1 - right ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg h1z2.le h1r2.le)
        have := mul_le_mul_of_nonneg_left hzt_le (sq_nonneg (1 + margin))
        linarith only [this]
      have h2 : (1 + margin) ^ 2 * 1 * ((1 - z ^ 2) / (1 - right ^ 2)) <
          (1 + margin) ^ 2 * (1 + margin / 2) := by
        have hmul := mul_lt_mul_of_pos_left hz_den (sq_pos_of_pos (by linarith only [hm0] : 0 < 1 + margin))
        linarith only [hmul]
      have h3 : (1 + margin) ^ 2 * (1 + margin / 2) < 1 + 4 * margin := by
        have h1m_ub : (1 + margin) ^ 2 ≤ 1 + 201 / 100 * margin := by nlinarith only [hm0, hm1]
        have h1m2_pos : 0 < 1 + margin / 2 := by linarith only [hm0]
        have hmul : (1 + margin) ^ 2 * (1 + margin / 2) ≤ (1 + 201 / 100 * margin) * (1 + margin / 2) :=
          mul_le_mul_of_nonneg_right h1m_ub h1m2_pos.le
        have hquad : (1 + 201 / 100 * margin) * (1 + margin / 2) < 1 + 4 * margin := by
          nlinarith only [hm0, hm1]
        linarith only [hmul, hquad]
      rw [mul_comm lead _]
      exact mul_lt_mul_of_pos_right (lt_trans (lt_of_le_of_lt h1 h2) h3) hlead_pos
    exact ⟨hlow_lt, hlow_high, hhigh_lt⟩

/-- `UM3b`: Converse second-order residual lower bounds for `phiCap`:
1. On `[z, 1)`, the Bregman divergence of `phiCap` at `z` satisfies
   `phiCap x - phiCap z - phiCapDeriv z * (x - z) ≥ (x - z)^2 / (2 * (1 - z^2))`
   (by monotonicity of `phiCapSecondDeriv x = 1 / (1 - x^2)`).
2. On any finite law `(p_i, R_i)` with `z ≤ R_i < 1`, the Bregman residual bounds
   `∑ p_i (R_i - z)^2 ≤ 2 (1 - z^2) Δ` and second-moment excess
   `∑ p_i R_i^2 ≥ (∑ p_i R_i)^2 + ∑ p_i (R_i - ∑ p_j R_j)^2`; and for any two-group
   partition `(A, B)` of weights `1 - w, w` with `∑_{i ∈ A} p_i D'_i / (1 - w) ≥ 0`,
   `∑_{i ∈ B} p_i D'_i / w ≥ e`, and `2 (β ∑_A p_i D'_i + z ∑_B p_i D'_i) ≥ l`,
   Cauchy-Schwarz and `UM3` KKT optimality imply `∑ p_i (D'_i)^2 ≥ projD w β z e l`. -/
theorem um3b_converse_second_order_residual_bounds :
    (∀ z x : ℝ, 0 ≤ z → z ≤ x → x < 1 →
      (x - z) ^ 2 / (2 * (1 - z ^ 2)) ≤
        phiCap x - phiCap z - phiCapDeriv z * (x - z)) ∧
    (∀ {m : ℕ} (p R : Fin m → ℝ) (_hp : ∀ i, 0 ≤ p i) (_hp1 : ∑ i : Fin m, p i = 1)
      (z : ℝ) (_hz0 : 0 ≤ z) (_hzR : ∀ i, z ≤ R i) (_hR1 : ∀ i, R i < 1),
      let rBar : ℝ := ∑ i : Fin m, p i * R i
      let breg : ℝ := ∑ i : Fin m, p i * (phiCap (R i) - phiCap z - phiCapDeriv z * (R i - z))
      ∑ i : Fin m, p i * (R i - z) ^ 2 ≤ 2 * (1 - z ^ 2) * breg ∧
      rBar ^ 2 ≤ ∑ i : Fin m, p i * (R i) ^ 2) ∧
    (∀ {m : ℕ} (p D' : Fin m → ℝ) (A B : Finset (Fin m))
      (_hp : ∀ i, 0 ≤ p i) (_hAB_disj : Disjoint A B) (_hAB_un : A ∪ B = Finset.univ)
      (w β z e l : ℝ),
      0 < w → w < 1 → 0 < β → 0 < z → β ≤ z → 0 ≤ e → 0 ≤ l →
      ∑ i ∈ A, p i = 1 - w → ∑ i ∈ B, p i = w →
      0 ≤ ∑ i ∈ A, p i * D' i →
      w * e ≤ ∑ i ∈ B, p i * D' i →
      l ≤ 2 * (β * (∑ i ∈ A, p i * D' i) + z * (∑ i ∈ B, p i * D' i)) →
      projD w β z e l ≤ ∑ i : Fin m, p i * (D' i) ^ 2) := by
  have hbreg_pt : ∀ z x : ℝ, 0 ≤ z → z ≤ x → x < 1 →
      (x - z) ^ 2 / (2 * (1 - z ^ 2)) ≤
        phiCap x - phiCap z - phiCapDeriv z * (x - z) := by
    intro z x hz0 hzx hx1
    have hz1 : z < 1 := lt_of_le_of_lt hzx hx1
    let g : ℝ → ℝ := fun y =>
      phiCap y - phiCap z - phiCapDeriv z * (y - z) - (y - z) ^ 2 / (2 * (1 - z ^ 2))
    let g' : ℝ → ℝ := fun y =>
      phiCapDeriv y - phiCapDeriv z - (y - z) / (1 - z ^ 2)
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
    have hg_deriv : ∀ y ∈ Set.Icc z x, HasDerivAt g (g' y) y := by
      intro y hy
      have hy0 : -1 < y := by linarith [hy.1]
      have hy1 : y < 1 := lt_of_le_of_lt hy.2 hx1
      have hphi := hasDerivAt_phiCap hy0 hy1
      have hlin : HasDerivAt (fun v : ℝ => phiCapDeriv z * (v - z)) (phiCapDeriv z) y := by
        have := ((hasDerivAt_id' y).fun_sub (hasDerivAt_const y z)).const_mul (phiCapDeriv z)
        convert this using 1; ring
      have hq : HasDerivAt (fun v : ℝ => (v - z) ^ 2 / (2 * (1 - z ^ 2))) ((y - z) / (1 - z ^ 2)) y := by
        have hsq := ((hasDerivAt_id' y).fun_sub (hasDerivAt_const y z)).fun_pow 2
        have hd := hsq.div_const (2 * (1 - z ^ 2))
        convert hd using 1
        field_simp [h1z2.ne']; ring
      dsimp [g, g']
      convert ((hphi.fun_sub (hasDerivAt_const y (phiCap z))).fun_sub hlin).fun_sub hq using 1
      ring
    have hg'_nonneg : ∀ y ∈ Set.Icc z x, 0 ≤ g' y := by
      intro y hy
      have hy1 : y < 1 := lt_of_le_of_lt hy.2 hx1
      have hg'_deriv : ∀ v ∈ Set.Icc z y,
          HasDerivAt g' (1 / (1 - v ^ 2) - 1 / (1 - z ^ 2)) v := by
        intro v hv
        have hv1 : v < 1 := lt_of_le_of_lt hv.2 hy1
        have hv_pos : 0 ≤ v := le_trans hz0 hv.1
        have h1pv : 0 < 1 + v := by linarith
        have h1mv : 0 < 1 - v := by linarith
        have h1v2 : 1 - v ^ 2 ≠ 0 := (by nlinarith only [h1pv, h1mv] : 0 < 1 - v ^ 2).ne'
        have hd_phi : HasDerivAt phiCapDeriv (1 / (1 - v ^ 2)) v := by
          unfold phiCapDeriv
          have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 v := by
            simpa using (hasDerivAt_const v (1 : ℝ)).fun_add (hasDerivAt_id' v)
          have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) v := by
            simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)
          have hm := ((ha.fun_div hb h1mv.ne').log (div_pos h1pv h1mv).ne').const_mul (1 / 2 : ℝ)
          convert hm using 1
          field_simp [h1pv.ne', h1mv.ne', h1v2]; ring
        have hd_lin : HasDerivAt (fun t : ℝ => (t - z) / (1 - z ^ 2)) (1 / (1 - z ^ 2)) v := by
          have := ((hasDerivAt_id' v).fun_sub (hasDerivAt_const v z)).div_const (1 - z ^ 2)
          convert this using 1; ring
        dsimp [g']
        convert (hd_phi.fun_sub (hasDerivAt_const v (phiCapDeriv z))).fun_sub hd_lin using 1
        ring
      have hg'_mono : MonotoneOn g' (Set.Icc z y) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => 1 / (1 - v ^ 2) - 1 / (1 - z ^ 2))
          (convex_Icc z y)
          (fun v hv => (hg'_deriv v hv).continuousAt.continuousWithinAt)
          (fun v hv => (hg'_deriv v (interior_subset hv)).hasDerivWithinAt) ?_
        intro v hv
        have hv' : v ∈ Set.Ioo z y := by simpa [interior_Icc] using hv
        have hv1 : v < 1 := lt_trans hv'.2 hy1
        have h1v2 : 0 < 1 - v ^ 2 := by nlinarith [le_trans hz0 hv'.1.le]
        have hle : 1 - v ^ 2 ≤ 1 - z ^ 2 := by nlinarith [hz0, hv'.1]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one h1v2 hle)
      have hg'z : g' z = 0 := by dsimp [g']; simp
      rw [← hg'z]
      exact hg'_mono (Set.left_mem_Icc.mpr hy.1) (Set.right_mem_Icc.mpr hy.1) hy.1
    have hg_mono : MonotoneOn g (Set.Icc z x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc z x)
        (fun y hy => (hg_deriv y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hg_deriv y (interior_subset hy)).hasDerivWithinAt)
        (fun y hy => hg'_nonneg y (interior_subset hy))
    have hgz : g z = 0 := by dsimp [g]; simp
    have hge := hg_mono (Set.left_mem_Icc.mpr hzx) (Set.right_mem_Icc.mpr hzx) hzx
    rw [hgz] at hge
    dsimp [g] at hge
    linarith
  refine ⟨hbreg_pt, ?_, ?_⟩
  · intro m p R hp hp1 z hz0 hzR hR1 rBar breg
    have hz1 : z < 1 := by
      rcases eq_or_lt_of_le hz0 with rfl | _
      · norm_num
      · by_cases hm : 0 < m
        · exact lt_of_le_of_lt (hzR ⟨0, hm⟩) (hR1 ⟨0, hm⟩)
        · have hm0 : m = 0 := by omega
          subst hm0; simp at hp1
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
    have hbreg_sum :
        ∑ i : Fin m, p i * ((R i - z) ^ 2 / (2 * (1 - z ^ 2))) ≤ breg := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact mul_le_mul_of_nonneg_left (hbreg_pt z (R i) hz0 (hzR i) (hR1 i)) (hp i)
    have hpull : ∑ i : Fin m, p i * ((R i - z) ^ 2 / (2 * (1 - z ^ 2))) =
        (∑ i : Fin m, p i * (R i - z) ^ 2) / (2 * (1 - z ^ 2)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hpull, div_le_iff₀ (by positivity)] at hbreg_sum
    refine ⟨by linarith, ?_⟩
    have hvar : 0 ≤ ∑ i : Fin m, p i * (R i - rBar) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    have hid : ∑ i : Fin m, p i * (R i - rBar) ^ 2 =
        (∑ i : Fin m, p i * (R i) ^ 2) - rBar ^ 2 := by
      have h1 : ∀ i, p i * (R i - rBar) ^ 2 = p i * (R i) ^ 2 - 2 * rBar * (p i * R i) + rBar ^ 2 * p i := by
        intro i; ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      change ∑ i : Fin m, p i * (R i) ^ 2 - 2 * rBar * rBar + rBar ^ 2 * (∑ i : Fin m, p i) = _
      rw [hp1]; ring
    linarith
  · intro m p D' A B hp hAB_disj hAB_un w β z e l hw0 hw1 hβ hz hβz he hl hA hB hmeanA hmeanB hcon
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    let h' : ℝ := (∑ i ∈ A, p i * D' i) / (1 - w)
    let k' : ℝ := (∑ i ∈ B, p i * D' i) / w
    have hh'_nn : 0 ≤ h' := div_nonneg hmeanA h1w.le
    have hk'_ge : e ≤ k' := (le_div_iff₀ hw0).mpr (by linarith)
    have hcon' : l ≤ 2 * ((1 - w) * β * h' + w * z * k') := by
      have hidA : (1 - w) * h' = ∑ i ∈ A, p i * D' i := mul_div_cancel₀ _ h1w.ne'
      have hidB : w * k' = ∑ i ∈ B, p i * D' i := mul_div_cancel₀ _ hw0.ne'
      have hid' : (1 - w) * β * h' + w * z * k' =
          β * ∑ i ∈ A, p i * D' i + z * ∑ i ∈ B, p i * D' i := by
        calc
          (1 - w) * β * h' + w * z * k'
              = β * ((1 - w) * h') + z * (w * k') := by ring
          _ = β * ∑ i ∈ A, p i * D' i + z * ∑ i ∈ B, p i * D' i := by rw [hidA, hidB]
      rw [hid']
      exact hcon
    have hkkt := (um3_three_regime_projection_and_kkt w β z e l hw0 hw1 hβ hz hβz he hl).2.1
    rcases hkkt with ⟨_, _, _, _, _, _, hprimal_opt, _⟩
    have hproj_le := hprimal_opt h' k' hh'_nn hk'_ge hcon'
    have hcs_group : ∀ (S : Finset (Fin m)) (s : ℝ), 0 < s → ∑ i ∈ S, p i = s →
        s * ((∑ i ∈ S, p i * D' i) / s) ^ 2 ≤ ∑ i ∈ S, p i * (D' i) ^ 2 := by
      intro S s hs_pos hS
      let m_s : ℝ := (∑ i ∈ S, p i * D' i) / s
      have hnn : 0 ≤ ∑ i ∈ S, p i * (D' i - m_s) ^ 2 :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      have hid : ∑ i ∈ S, p i * (D' i - m_s) ^ 2 =
          (∑ i ∈ S, p i * (D' i) ^ 2) - s * m_s ^ 2 := by
        have h1 : ∀ i, p i * (D' i - m_s) ^ 2 =
            p i * (D' i) ^ 2 - 2 * m_s * (p i * D' i) + m_s ^ 2 * p i := fun i => by ring
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hS]
        have hm_mul : ∑ i ∈ S, p i * D' i = s * m_s := (mul_div_cancel₀ _ hs_pos.ne').symm
        rw [hm_mul]; ring
      linarith
    have hA_cs := hcs_group A (1 - w) h1w hA
    have hB_cs := hcs_group B w hw0 hB
    have hsplit : ∑ i : Fin m, p i * (D' i) ^ 2 =
        (∑ i ∈ A, p i * (D' i) ^ 2) + (∑ i ∈ B, p i * (D' i) ^ 2) := by
      rw [← hAB_un]; exact Finset.sum_union hAB_disj
    linarith

/-- `UM3c`: Exact heterogeneous trace identity
`∑ t_a - n B - ∑ (t_a - B)^2 / (t_a + L) = (∑ t_a / (t_a + L) - D) (B + L)^2 / L`
for `B = D L / (n - D)`, together with the heterogeneous mean-energy upper bound
`t̄ - B ≤ (4 / n) ∑ (v_a - U) + (U - B)^2 / B` whenever `0 < t_a ≤ U`, `0 < B ≤ U`, `0 ≤ L`. -/
theorem um3c_heterogeneous_trace_identity_and_mean_bound {n : ℕ} (hn : 1 ≤ n)
    (D L U : ℝ) (hD0 : 0 < D) (hDn : D < (n : ℝ)) (hL : 0 < L)
    (t : Fin n → ℝ) (ht0 : ∀ a, 0 < t a) :
    let B : ℝ := D * L / ((n : ℝ) - D)
    let v : Fin n → ℝ := fun a => (U + t a) ^ 2 / (4 * t a)
    (∑ a : Fin n, t a - (n : ℝ) * B - ∑ a : Fin n, (t a - B) ^ 2 / (t a + L) =
      (∑ a : Fin n, t a / (t a + L) - D) * (B + L) ^ 2 / L) ∧
    (B ≤ U → (∀ a, t a ≤ U) → ∑ a : Fin n, t a / (t a + L) ≤ D →
      (∑ a : Fin n, t a) / (n : ℝ) - B ≤
        (4 / (n : ℝ)) * ∑ a : Fin n, (v a - U) + (U - B) ^ 2 / B) := by
  intro B v
  have hnD : 0 < (n : ℝ) - D := sub_pos.mpr hDn
  have hB_pos : 0 < B := div_pos (mul_pos hD0 hL) hnD
  have hBL_pos : 0 < B + L := by linarith
  have hnB_eq : (n : ℝ) * B / (B + L) = D := by
    dsimp [B]; field_simp [hnD.ne', hL.ne']; ring
  have h_id_item : ∀ a : Fin n,
      t a - B - (t a - B) ^ 2 / (t a + L) =
        (t a / (t a + L) - B / (B + L)) * (B + L) ^ 2 / L := by
    intro a
    have htaL : t a + L ≠ 0 := (add_pos (ht0 a) hL).ne'
    field_simp [htaL, hBL_pos.ne', hL.ne']; ring
  have h_id : ∑ a : Fin n, t a - (n : ℝ) * B - ∑ a : Fin n, (t a - B) ^ 2 / (t a + L) =
      (∑ a : Fin n, t a / (t a + L) - D) * (B + L) ^ 2 / L := by
    have h1 : ∑ a : Fin n, (t a - B - (t a - B) ^ 2 / (t a + L)) =
        ∑ a : Fin n, t a - (n : ℝ) * B - ∑ a : Fin n, (t a - B) ^ 2 / (t a + L) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← h1, Finset.sum_congr rfl (fun a _ => h_id_item a), ← Finset.sum_div, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h2 : (n : ℝ) * (B / (B + L)) = D := by
      rw [← mul_div_assoc]; exact hnB_eq
    rw [h2]
  refine ⟨h_id, ?_⟩
  intro hBU htU hres
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_nonpos : (∑ a : Fin n, t a / (t a + L) - D) * (B + L) ^ 2 / L ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hres) (sq_nonneg _)) hL.le
  have h_sum_le_corr : ∑ a : Fin n, t a - (n : ℝ) * B ≤ ∑ a : Fin n, (t a - B) ^ 2 / (t a + L) := by
    linarith [h_id, h_nonpos]
  have hpt : ∀ a : Fin n,
      (t a - B) ^ 2 / (t a + L) ≤ 4 * (v a - U) + (U - B) ^ 2 / B := by
    intro a
    have hta : 0 < t a := ht0 a
    have h1 : (t a - B) ^ 2 / (t a + L) ≤ (t a - B) ^ 2 / t a :=
      div_le_div_of_nonneg_left (sq_nonneg _) hta (by linarith)
    have h4v : 4 * (v a - U) = (t a - U) ^ 2 / t a := by
      dsimp [v]; field_simp [hta.ne']; ring
    have h2 : (t a - B) ^ 2 / t a ≤ (t a - U) ^ 2 / t a + (U - B) ^ 2 / B := by
      rw [← sub_nonneg]
      have hid : (t a - U) ^ 2 / t a + (U - B) ^ 2 / B - (t a - B) ^ 2 / t a =
          (U - B) * ((U - B) * t a - B * (2 * t a - (U + B))) / (B * t a) := by
        field_simp [hta.ne', hB_pos.ne']; ring
      rw [hid]
      have hnum : 0 ≤ (U - B) * ((U - B) * t a - B * (2 * t a - (U + B))) := by
        have hl0 : 0 ≤ B * (U + B) := mul_nonneg hB_pos.le (by linarith)
        have hlU : 0 ≤ (U - B) ^ 2 := sq_nonneg _
        have hcomb : (U - B) * t a - B * (2 * t a - (U + B)) =
            ((U - t a) * (B * (U + B)) + t a * (U - B) ^ 2) / U := by
          have hU_pos : 0 < U := lt_of_lt_of_le hB_pos hBU
          field_simp [hU_pos.ne']; ring
        rw [hcomb]
        have hU_pos : 0 < U := lt_of_lt_of_le hB_pos hBU
        exact mul_nonneg (sub_nonneg.mpr hBU)
          (div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr (htU a)) hl0)
            (mul_nonneg hta.le hlU)) hU_pos.le)
      exact div_nonneg hnum (mul_pos hB_pos hta).le
    linarith
  have hsum_pt : ∑ a : Fin n, (t a - B) ^ 2 / (t a + L) ≤
      4 * ∑ a : Fin n, (v a - U) + (n : ℝ) * ((U - B) ^ 2 / B) := by
    calc
      ∑ a : Fin n, (t a - B) ^ 2 / (t a + L)
          ≤ ∑ a : Fin n, (4 * (v a - U) + (U - B) ^ 2 / B) :=
            Finset.sum_le_sum (fun a _ => hpt a)
      _ = 4 * ∑ a : Fin n, (v a - U) + (n : ℝ) * ((U - B) ^ 2 / B) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hdiv := div_le_div_of_nonneg_right (le_trans h_sum_le_corr hsum_pt) hn_pos.le
  have hid_l : (∑ a : Fin n, t a - (n : ℝ) * B) / (n : ℝ) = (∑ a : Fin n, t a) / (n : ℝ) - B := by
    field_simp [hn_pos.ne']
  have hid_r : (4 * ∑ a : Fin n, (v a - U) + (n : ℝ) * ((U - B) ^ 2 / B)) / (n : ℝ) =
      (4 / (n : ℝ)) * ∑ a : Fin n, (v a - U) + (U - B) ^ 2 / B := by
    field_simp [hn_pos.ne']
  linarith

end MasterLawUM3

end UMT1.Ch12

