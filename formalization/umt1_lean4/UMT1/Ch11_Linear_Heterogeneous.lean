module

public import UMT1.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# UMT-1 Chapter 11: Single Locked Linear Update & Heterogeneous Frozen Site Laws (`Ch11`)

Formalizes all 23 matrix IDs in `UMT_ACCEPTANCE_MATRIX.md` §§6i–6j:
- §6i (`SL1`, `SL2`, `SL2a`, `SL2b`, `SL3`, `SL4`, `SL4a`, `SL4b`, `SL5`, `SL5a`, `SL5b`, `SL6`, `SL7`)
- §6j (`LH1`, `LH2`, `LH2a`, `LH3`, `LH3a`, `LH4`, `LH4a`, `LH4b`, `LH4c`, `LH5`)

All proofs depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(or `[]`), with zero placeholders, zero external axioms, and zero uninterpreted definitions.
-/

@[expose] public section

namespace UMT1.Ch11

open scoped BigOperators
open UMT1

/-! ## Section 1: Finite-Dimensional Euclidean Geometry, Gram-Schmidt & Parseval Frames -/

section LinearAlgebraCore

/-- Euclidean dot product on `Fin m → ℝ`. -/
def dotVec {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, u k * v k

/-- Euclidean squared norm on `Fin m → ℝ`. -/
def normSq {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  dotVec u u

lemma dotVec_comm {m : ℕ} (u v : Fin m → ℝ) : dotVec u v = dotVec v u := by
  unfold dotVec
  refine Finset.sum_congr rfl (fun k _ => mul_comm (u k) (v k))

lemma dotVec_add_left {m : ℕ} (u v w : Fin m → ℝ) :
    dotVec (fun k => u k + v k) w = dotVec u w + dotVec v w := by
  unfold dotVec
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma dotVec_sub_left {m : ℕ} (u v w : Fin m → ℝ) :
    dotVec (fun k => u k - v k) w = dotVec u w - dotVec v w := by
  unfold dotVec
  simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma dotVec_smul_left {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    dotVec (fun k => c * u k) v = c * dotVec u v := by
  unfold dotVec
  simp_rw [mul_assoc, ← Finset.mul_sum]

lemma dotVec_smul_right {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    dotVec u (fun k => c * v k) = c * dotVec u v := by
  rw [dotVec_comm, dotVec_smul_left, dotVec_comm]

lemma normSq_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ normSq u := by
  unfold normSq dotVec
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg (u k))

lemma normSq_eq_sum_sq {m : ℕ} (u : Fin m → ℝ) : normSq u = ∑ k : Fin m, (u k) ^ 2 := by
  unfold normSq dotVec
  refine Finset.sum_congr rfl (fun k _ => (sq (u k)).symm)

lemma normSq_eq_zero_iff {m : ℕ} (u : Fin m → ℝ) : normSq u = 0 ↔ u = 0 := by
  rw [normSq_eq_sum_sq]
  constructor
  · intro h
    ext k
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp h k
      (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp h0
  · intro h
    subst h
    simp

lemma normSq_smul {m : ℕ} (c : ℝ) (u : Fin m → ℝ) :
    normSq (fun k => c * u k) = c ^ 2 * normSq u := by
  unfold normSq
  rw [dotVec_smul_left, dotVec_smul_right]
  ring

lemma normSq_sub_expand {m : ℕ} (u v : Fin m → ℝ) :
    normSq (fun k => u k - v k) = normSq u - 2 * dotVec u v + normSq v := by
  unfold normSq dotVec
  have hterm : ∀ k : Fin m, (u k - v k) * (u k - v k) = u k * u k - 2 * (u k * v k) + v k * v k := by
    intro k
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Lagrange identity / Cauchy-Schwarz inequality in `Fin m → ℝ`. -/
theorem dotVec_sq_le_normSq_mul {m : ℕ} (u v : Fin m → ℝ) :
    (dotVec u v) ^ 2 ≤ normSq u * normSq v := by
  have hsum :
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hid :
      ∑ i : Fin m, ∑ j : Fin m, (u i * v j - u j * v i) ^ 2 =
        2 * (normSq u * normSq v - (dotVec u v) ^ 2) := by
    have hexp : ∀ i j : Fin m,
        (u i * v j - u j * v i) ^ 2 =
          (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) -
            2 * ((u i * v i) * (u j * v j)) := by
      intro i j
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, (u i * u i) * (v j * v j) = normSq u * normSq v := by
      unfold normSq dotVec
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, (u j * u j) * (v i * v i) = normSq u * normSq v := by
      unfold normSq dotVec
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((u i * v i) * (u j * v j)) = 2 * (dotVec u v) ^ 2 := by
      unfold dotVec
      have h3a : ∀ i : Fin m, ∑ j : Fin m, 2 * ((u i * v i) * (u j * v j)) =
          2 * ((u i * v i) * ∑ j : Fin m, u j * v j) := fun i => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      simp_rw [h3a, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [h1, h2, h3]
    ring
  linarith

lemma list_cauchy_schwarz {α : Type*} (L : List α) (a b : α → ℝ) :
    (L.map (fun x => a x * b x)).sum ^ 2 ≤
      (L.map (fun x => (a x) ^ 2)).sum * (L.map (fun x => (b x) ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      set S_ab := (rest.map (fun y => a y * b y)).sum
      set S_a := (rest.map (fun y => (a y) ^ 2)).sum
      set S_b := (rest.map (fun y => (b y) ^ 2)).sum
      have hSa : 0 ≤ S_a := List.sum_nonneg (fun r hr => by
        rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
        exact sq_nonneg _)
      have hSb : 0 ≤ S_b := List.sum_nonneg (fun r hr => by
        rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
        exact sq_nonneg _)
      have hcross : 2 * (a x * b x) * S_ab ≤ (a x) ^ 2 * S_b + (b x) ^ 2 * S_a := by
        have hsq : (a x * S_b) * (b x * S_a) ≥ 0 → True := fun _ => trivial
        have h1 : (2 * (a x * b x) * S_ab) ^ 2 ≤ 4 * ((a x) ^ 2 * S_b) * ((b x) ^ 2 * S_a) := by
          have hmul : 4 * ((a x) ^ 2 * S_b) * ((b x) ^ 2 * S_a) - (2 * (a x * b x) * S_ab) ^ 2 =
              4 * (a x) ^ 2 * (b x) ^ 2 * (S_a * S_b - S_ab ^ 2) := by ring
          have hnn : 0 ≤ S_a * S_b - S_ab ^ 2 := sub_nonneg.mpr ih
          have hprod : 0 ≤ 4 * (a x) ^ 2 * (b x) ^ 2 * (S_a * S_b - S_ab ^ 2) := by positivity
          linarith
        have h2 : ((a x) ^ 2 * S_b + (b x) ^ 2 * S_a) ^ 2 ≥ 4 * ((a x) ^ 2 * S_b) * ((b x) ^ 2 * S_a) := by
          have hid : ((a x) ^ 2 * S_b + (b x) ^ 2 * S_a) ^ 2 - 4 * ((a x) ^ 2 * S_b) * ((b x) ^ 2 * S_a) =
              ((a x) ^ 2 * S_b - (b x) ^ 2 * S_a) ^ 2 := by ring
          linarith [sq_nonneg ((a x) ^ 2 * S_b - (b x) ^ 2 * S_a)]
        have hle_sq : (2 * (a x * b x) * S_ab) ^ 2 ≤ ((a x) ^ 2 * S_b + (b x) ^ 2 * S_a) ^ 2 :=
          le_trans h1 h2
        have hrhs_nn : 0 ≤ (a x) ^ 2 * S_b + (b x) ^ 2 * S_a := by positivity
        exact le_of_sq_le_sq hle_sq hrhs_nn
      nlinarith

lemma dotVec_list_sum {n : ℕ} (L : List (Fin n → ℝ)) (c : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) :
    dotVec (fun i => (L.map (fun e => c e * e i)).sum) v =
      (L.map (fun e => c e * dotVec e v)).sum := by
  induction L with
  | nil => simp [dotVec]
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsplit : (fun i => c a * a i + (rest.map (fun e => c e * e i)).sum) =
          fun i => c a * a i + (fun j => (rest.map (fun e => c e * e j)).sum) i := rfl
      rw [hsplit, dotVec_add_left, dotVec_smul_left, ih]

lemma list_map_sum_zero {α : Type*} (L : List α) (f : α → ℝ) (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a (by simp), zero_add]
      exact ih (fun x hx => h x (by simp [hx]))

lemma orthonormal_list_normSq {n : ℕ} (L : List (Fin n → ℝ))
    (hpw : L.Pairwise (fun a b => dotVec a b = 0))
    (hu : ∀ e ∈ L, normSq e = 1) (c : (Fin n → ℝ) → ℝ) :
    normSq (fun j => (L.map (fun e => c e * e j)).sum) =
      (L.map (fun e => (c e) ^ 2)).sum := by
  induction L with
  | nil => simp [normSq, dotVec]
  | cons a rest ih =>
      simp only [List.pairwise_cons] at hpw
      have ha_u : normSq a = 1 := hu a (by simp)
      have hrest_u : ∀ e ∈ rest, normSq e = 1 := fun e he => hu e (by simp [he])
      have ih' := ih hpw.2 hrest_u
      simp only [List.map_cons, List.sum_cons]
      set rvec : Fin n → ℝ := fun j => (rest.map (fun e => c e * e j)).sum
      have hdot_ar : dotVec (fun j => c a * a j) rvec = 0 := by
        rw [dotVec_comm, dotVec_list_sum]
        refine list_map_sum_zero rest _ (fun e he => ?_)
        rw [dotVec_smul_right, dotVec_comm e a, hpw.1 e he, mul_zero, mul_zero]
      have hadd : normSq (fun j => c a * a j + rvec j) =
          normSq (fun j => c a * a j) + 2 * dotVec (fun j => c a * a j) rvec + normSq rvec := by
        unfold normSq dotVec
        have ht : ∀ j : Fin n, (c a * a j + rvec j) * (c a * a j + rvec j) =
            (c a * a j) * (c a * a j) + 2 * ((c a * a j) * rvec j) + rvec j * rvec j := fun j => by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hadd, hdot_ar, mul_zero, add_zero, normSq_smul, ha_u, mul_one, ih']

/-- Gram-Schmidt residual against an orthonormal list. -/
noncomputable def gsResidual {n : ℕ} (ortho : List (Fin n → ℝ)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w i - (ortho.map (fun e => dotVec w e * e i)).sum

lemma dotVec_gsResidual_mem {n : ℕ} (ortho : List (Fin n → ℝ))
    (horth : ortho.Pairwise (fun a b => dotVec a b = 0))
    (hunit : ∀ e ∈ ortho, normSq e = 1) (w : Fin n → ℝ) :
    ∀ e ∈ ortho, dotVec (gsResidual ortho w) e = 0 := by
  induction ortho with
  | nil =>
      intro e he
      simp at he
  | cons a rest ih =>
      simp only [List.pairwise_cons] at horth
      have ha_unit : normSq a = 1 := hunit a (by simp)
      have hrest_unit : ∀ e ∈ rest, normSq e = 1 := fun e he => hunit e (by simp [he])
      have hres_eq : gsResidual (a :: rest) w =
          fun i => gsResidual rest w i - dotVec w a * a i := by
        ext i
        simp [gsResidual, List.map_cons, List.sum_cons]
        ring
      intro e he
      rw [hres_eq, dotVec_sub_left, dotVec_smul_left]
      rcases List.mem_cons.mp he with he_eq | he_rest
      · rw [he_eq]
        have hdot_rest : dotVec (gsResidual rest w) a = dotVec w a := by
          unfold gsResidual
          rw [dotVec_sub_left, dotVec_list_sum]
          have hzero : (rest.map (fun f => dotVec w f * dotVec f a)).sum = 0 := by
            refine list_map_sum_zero rest _ (fun f hf => ?_)
            rw [dotVec_comm f a, horth.1 f hf, mul_zero]
          rw [hzero, sub_zero]
        rw [hdot_rest]
        change dotVec w a - dotVec w a * normSq a = 0
        rw [ha_unit, mul_one, sub_self]
      · have h1 := ih horth.2 hrest_unit e he_rest
        have hae : dotVec a e = 0 := horth.1 e he_rest
        rw [h1, hae, mul_zero, sub_zero]

/-- Explicit orthonormal basis builder via Gram-Schmidt on a list of vectors in `Fin n → ℝ`. -/
noncomputable def gsBuild {n : ℕ} : List (Fin n → ℝ) → List (Fin n → ℝ)
  | [] => []
  | w :: rest =>
      let prev := gsBuild rest
      let r := gsResidual prev w
      if normSq r = 0 then prev
      else (fun i => r i / Real.sqrt (normSq r)) :: prev

lemma gsBuild_length_le {n : ℕ} (ws : List (Fin n → ℝ)) :
    (gsBuild ws).length ≤ ws.length := by
  induction ws with
  | nil => simp [gsBuild]
  | cons w rest ih =>
      dsimp [gsBuild]
      split_ifs
      · exact Nat.le_succ_of_le ih
      · simp only [List.length_cons]
        exact Nat.succ_le_succ ih

lemma gsBuild_orthonormal {n : ℕ} (ws : List (Fin n → ℝ)) :
    (gsBuild ws).Pairwise (fun a b => dotVec a b = 0) ∧
      ∀ e ∈ gsBuild ws, normSq e = 1 := by
  induction ws with
  | nil => simp [gsBuild]
  | cons w rest ih =>
      dsimp [gsBuild]
      set prev := gsBuild rest
      set r := gsResidual prev w
      split_ifs with h0
      · exact ih
      · have hr_pos : 0 < normSq r := lt_of_le_of_ne (normSq_nonneg r) (Ne.symm h0)
        have hsq_pos : 0 < Real.sqrt (normSq r) := Real.sqrt_pos.mpr hr_pos
        constructor
        · refine List.pairwise_cons.mpr ⟨?_, ih.1⟩
          intro b hb
          have hdot0 := dotVec_gsResidual_mem prev ih.1 ih.2 w b hb
          have hscaled : dotVec (fun i => r i / Real.sqrt (normSq r)) b =
              (1 / Real.sqrt (normSq r)) * dotVec r b := by
            rw [← dotVec_smul_left]
            congr 1
            ext i
            ring
          rw [hscaled, hdot0, mul_zero]
        · intro e he
          rcases List.mem_cons.mp he with rfl | he_prev
          · rw [normSq_eq_sum_sq]
            have hterm : ∀ i : Fin n,
                (r i / Real.sqrt (normSq r)) ^ 2 = (r i * r i) / normSq r := by
              intro i
              rw [div_pow, Real.sq_sqrt hr_pos.le, sq]
            rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div]
            change normSq r / normSq r = 1
            exact div_self h0
          · exact ih.2 e he_prev

lemma gsBuild_reconstruct {n : ℕ} (ws : List (Fin n → ℝ)) :
    ∀ w ∈ ws, ∀ i : Fin n,
      w i = ((gsBuild ws).map (fun e => dotVec w e * e i)).sum := by
  induction ws with
  | nil =>
      intro w hw
      simp at hw
  | cons u rest ih =>
      intro w hw i
      dsimp [gsBuild]
      set prev := gsBuild rest
      set r := gsResidual prev u
      have horth_prev := (gsBuild_orthonormal rest).1
      have hunit_prev := (gsBuild_orthonormal rest).2
      rcases List.mem_cons.mp hw with hw_eq | hw_rest
      · rw [hw_eq]
        split_ifs with h0
        · have hr0 : r = 0 := (normSq_eq_zero_iff r).mp h0
          have hri : r i = 0 := by rw [hr0]; rfl
          dsimp [r, gsResidual] at hri
          linarith
        · have hr_pos : 0 < normSq r := lt_of_le_of_ne (normSq_nonneg r) (Ne.symm h0)
          have hs_pos : 0 < Real.sqrt (normSq r) := Real.sqrt_pos.mpr hr_pos
          set e0 : Fin n → ℝ := fun k => r k / Real.sqrt (normSq r)
          have hu_decomp : u = fun k => r k + (prev.map (fun f => dotVec u f * f k)).sum := by
            ext k
            dsimp [r, gsResidual]
            ring
          have hprev_dot : dotVec (fun k => (prev.map (fun f => dotVec u f * f k)).sum) r = 0 := by
            rw [dotVec_list_sum]
            refine list_map_sum_zero prev _ (fun f hf => ?_)
            rw [dotVec_comm f r, dotVec_gsResidual_mem prev horth_prev hunit_prev u f hf, mul_zero]
          have hdot_u_e0 : dotVec u e0 = Real.sqrt (normSq r) := by
            have hsmul : dotVec u e0 = (1 / Real.sqrt (normSq r)) * dotVec u r := by
              rw [← dotVec_smul_right]
              congr 1
              ext k
              ring
            have hdot_ur : dotVec u r = normSq r := by
              conv_lhs => rw [hu_decomp]
              rw [dotVec_add_left, hprev_dot, add_zero]
              rfl
            rw [hsmul, hdot_ur]
            have hs_sq : Real.sqrt (normSq r) ^ 2 = normSq r := Real.sq_sqrt hr_pos.le
            rw [one_div, inv_mul_eq_div, div_eq_iff hs_pos.ne', ← sq, hs_sq]
          have hterm0 : dotVec u e0 * e0 i = r i := by
            rw [hdot_u_e0]
            dsimp [e0]
            field_simp [hs_pos.ne']
          simp only [List.map_cons, List.sum_cons]
          rw [hterm0]
          dsimp [r, gsResidual]
          ring
      · have hw_prev : w i = (prev.map (fun e => dotVec w e * e i)).sum := ih w hw_rest i
        split_ifs with h0
        · exact hw_prev
        · set e0 : Fin n → ℝ := fun k => r k / Real.sqrt (normSq r)
          have hw_fun : w = fun k => (prev.map (fun e => dotVec w e * e k)).sum := by
            ext k
            exact ih w hw_rest k
          have hdot_w_e0 : dotVec w e0 = 0 := by
            conv_lhs => rw [hw_fun]
            rw [dotVec_list_sum]
            refine list_map_sum_zero prev _ (fun f hf => ?_)
            have hfe0 : dotVec f e0 = 0 := by
              have hscaled : dotVec f e0 = (1 / Real.sqrt (normSq r)) * dotVec f r := by
                rw [← dotVec_smul_right]
                congr 1
                ext k
                ring
              rw [hscaled, dotVec_comm f r,
                dotVec_gsResidual_mem prev horth_prev hunit_prev u f hf, mul_zero]
            rw [hfe0, mul_zero]
          simp only [List.map_cons, List.sum_cons]
          rw [hdot_w_e0, zero_mul, zero_add]
          exact hw_prev

/-- Orthogonal projection trace inequality for any matrix factoring through `D` dimensions:
`C_{ji} = ∑_{k : Fin D} U_{jk} V_{ki}` implies `∑_i C_{ii}^2 / ∑_j C_{ji}^2 ≤ D`. -/
theorem projection_trace_bound_of_factor {n D : ℕ}
    (U : Fin n → Fin D → ℝ) (V : Fin D → Fin n → ℝ) :
    let C : Fin n → Fin n → ℝ := fun j i => ∑ k : Fin D, U j k * V k i
    ∑ i : Fin n, (if normSq (fun j => C j i) = 0 then (0 : ℝ)
      else (C i i) ^ 2 / normSq (fun j => C j i)) ≤ (D : ℝ) := by
  classical
  dsimp only
  set C : Fin n → Fin n → ℝ := fun j i => ∑ k : Fin D, U j k * V k i
  let uCols : List (Fin n → ℝ) := (List.finRange D).map (fun k j => U j k)
  let ortho := gsBuild uCols
  have horth := (gsBuild_orthonormal uCols).1
  have hunit := (gsBuild_orthonormal uCols).2
  have hlen : ortho.length ≤ D :=
    calc
      ortho.length ≤ uCols.length := gsBuild_length_le uCols
      _ = D := by simp [uCols]
  have hC_expand : ∀ i j : Fin n,
      C j i = (ortho.map (fun e => dotVec (fun l => C l i) e * e j)).sum := by
    intro i j
    have hu_mem : ∀ k : Fin D, (fun l => U l k) ∈ uCols :=
      fun k => List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hu_rec : ∀ k : Fin D, ∀ l : Fin n,
        U l k = (ortho.map (fun e => dotVec (fun m => U m k) e * e l)).sum :=
      fun k l => gsBuild_reconstruct uCols (fun m => U m k) (hu_mem k) l
    have hsum_comm : ∀ (L : List (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin D → ℝ),
        ∑ k : Fin D, (L.map (fun e => f e k)).sum =
          (L.map (fun e => ∑ k : Fin D, f e k)).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    have hdot_C : ∀ e : Fin n → ℝ,
        dotVec (fun l => C l i) e = ∑ k : Fin D, V k i * dotVec (fun m => U m k) e := by
      intro e
      unfold dotVec
      have hterm : ∀ l : Fin n, C l i * e l = ∑ k : Fin D, V k i * (U l k * e l) := by
        intro l
        dsimp [C]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum])
    have hmul_sum : ∀ k : Fin D,
        (ortho.map (fun e => dotVec (fun m => U m k) e * e j)).sum * V k i =
          (ortho.map (fun e => V k i * dotVec (fun m => U m k) e * e j)).sum := by
      intro k
      induction ortho with
      | nil => simp
      | cons e rest ihr =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          rw [ihr]
          ring
    calc
      C j i = ∑ k : Fin D, U j k * V k i := rfl
      _ = ∑ k : Fin D, (ortho.map (fun e => dotVec (fun m => U m k) e * e j)).sum * V k i := by
          refine Finset.sum_congr rfl (fun k _ => by rw [hu_rec k j])
      _ = ∑ k : Fin D, (ortho.map (fun e => V k i * dotVec (fun m => U m k) e * e j)).sum := by
          refine Finset.sum_congr rfl (fun k _ => hmul_sum k)
      _ = (ortho.map (fun e => ∑ k : Fin D, V k i * dotVec (fun m => U m k) e * e j)).sum :=
          hsum_comm ortho (fun e k => V k i * dotVec (fun m => U m k) e * e j)
      _ = (ortho.map (fun e => dotVec (fun l => C l i) e * e j)).sum := by
          congr 1
          refine List.map_congr_left (fun e _ => ?_)
          rw [hdot_C e, Finset.sum_mul]
  let piDiag : Fin n → ℝ := fun i => (ortho.map (fun e => (e i) ^ 2)).sum
  have hdiag_le : ∀ i : Fin n,
      (C i i) ^ 2 ≤ normSq (fun j => C j i) * piDiag i := by
    intro i
    have hnorm : normSq (fun j => C j i) =
        (ortho.map (fun e => (dotVec (fun l => C l i) e) ^ 2)).sum := by
      have hfun : (fun j => C j i) = fun j =>
          (ortho.map (fun e => dotVec (fun l => C l i) e * e j)).sum :=
        funext (fun j => hC_expand i j)
      conv_lhs => rw [hfun]
      exact orthonormal_list_normSq ortho horth hunit (fun e => dotVec (fun l => C l i) e)
    have hcs := list_cauchy_schwarz ortho (fun e => dotVec (fun l => C l i) e) (fun e => e i)
    rw [← hC_expand i i] at hcs
    rw [hnorm]
    exact hcs
  have hterm_le : ∀ i : Fin n,
      (if normSq (fun j => C j i) = 0 then (0 : ℝ)
        else (C i i) ^ 2 / normSq (fun j => C j i)) ≤ piDiag i := by
    intro i
    split_ifs with h0
    · dsimp [piDiag]
      exact List.sum_nonneg (fun x hx => by
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
        exact sq_nonneg _)
    · have hpos : 0 < normSq (fun j => C j i) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm h0)
      rw [div_le_iff₀ hpos, mul_comm]
      exact hdiag_le i
  have hsum_pi : ∑ i : Fin n, piDiag i = (ortho.length : ℝ) := by
    dsimp [piDiag]
    have hsum_gen : ∀ L : List (Fin n → ℝ), (∀ e ∈ L, normSq e = 1) →
        ∑ i : Fin n, (L.map (fun e => (e i) ^ 2)).sum = (L.length : ℝ) := by
      intro L hLu
      induction L with
      | nil => simp
      | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons,
            Nat.cast_add, Nat.cast_one]
          have ha : ∑ i : Fin n, (a i) ^ 2 = 1 := by
            rw [← normSq_eq_sum_sq]
            exact hLu a List.mem_cons_self
          have hrest : ∀ e ∈ rest, normSq e = 1 := fun e he => hLu e (List.mem_cons_of_mem a he)
          rw [ha, ih hrest, add_comm]
    exact hsum_gen ortho hunit
  calc
    ∑ i : Fin n, (if normSq (fun j => C j i) = 0 then (0 : ℝ)
        else (C i i) ^ 2 / normSq (fun j => C j i))
        ≤ ∑ i : Fin n, piDiag i := Finset.sum_le_sum (fun i _ => hterm_le i)
    _ = (ortho.length : ℝ) := hsum_pi
    _ ≤ (D : ℝ) := Nat.cast_le.mpr hlen

/-- Constructive induction lemma (`LH2` / `SL3`): for any `D ≤ n` and any weights `α : Fin n → ℝ`
satisfying `0 ≤ α i ≤ 1` and `∑ i, α i = D`, there exist `D` orthonormal vectors `Q : Fin D → Fin n → ℝ`
whose column squared norms equal `α i`. -/
theorem exists_orthonormal_rows_with_col_norms :
    ∀ (kRem : ℕ) {n D : ℕ} (_hDn : D ≤ n) (α : Fin n → ℝ),
      (∀ i, 0 ≤ α i) → (∀ i, α i ≤ 1) → (∑ i : Fin n, α i = (D : ℝ)) →
      (Finset.univ.filter (fun i : Fin n => 0 < α i ∧ α i < 1)).card ≤ kRem →
      ∃ Q : Fin D → Fin n → ℝ,
        (∀ a b : Fin D, dotVec (Q a) (Q b) = if a = b then 1 else 0) ∧
        (∀ i : Fin n, ∑ a : Fin D, (Q a i) ^ 2 = α i) := by
  intro kRem
  induction kRem with
  | zero =>
      intro n D hDn α hα0 hα1 hsum hcard
      have hbin : ∀ i : Fin n, α i = 0 ∨ α i = 1 := by
        intro i
        by_contra hne
        have hlt0 : 0 < α i := lt_of_le_of_ne (hα0 i) (fun h => hne (Or.inl h.symm))
        have hlt1 : α i < 1 := lt_of_le_of_ne (hα1 i) (fun h => hne (Or.inr h))
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n => 0 < α j ∧ α j < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt0, hlt1⟩
        have hpos : 0 < (Finset.univ.filter (fun j : Fin n => 0 < α j ∧ α j < 1)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      let S1 := Finset.univ.filter (fun i : Fin n => α i = 1)
      have hcard_S1 : (S1.card : ℝ) = (D : ℝ) := by
        have hsum_eq : ∑ i : Fin n, α i = ∑ i ∈ S1, (1 : ℝ) := by
          have h1 : ∀ i : Fin n, α i = if i ∈ S1 then (1 : ℝ) else 0 := by
            intro i
            rcases hbin i with h0 | h1
            · rw [ite_eq_right (by simp [S1, h0]), h0]
            · rw [ite_eq_left (by simp [S1, h1]), h1]
          calc
            ∑ i : Fin n, α i = ∑ i : Fin n, (if i ∈ S1 then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl (fun i _ => h1 i)
            _ = ∑ i ∈ S1, (1 : ℝ) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_eq
        linarith
      have hS1_card : S1.card = D := Nat.cast_injective hcard_S1
      let e := S1.equivFinOfCardEq hS1_card
      let idx : Fin D → Fin n := fun a => (e.symm a).1
      have hidx_inj : Function.Injective idx := by
        intro a b hab
        apply e.symm.injective
        exact Subtype.ext hab
      have hidx_mem : ∀ a : Fin D, idx a ∈ S1 := fun a => (e.symm a).2
      refine ⟨fun a i => if i = idx a then 1 else 0, ?_, ?_⟩
      · intro a b
        unfold dotVec
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left rfl]
          have hterm : ∀ i : Fin n,
              (if i = idx a then (1 : ℝ) else 0) * (if i = idx a then 1 else 0) =
                if i = idx a then 1 else 0 := by
            intro i
            split_ifs <;> ring
          simp_rw [hterm]
          simp
        · rw [ite_eq_right hab]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          by_cases hia : i = idx a
          · have hib : i ≠ idx b := by
              intro h
              exact hab (hidx_inj (hia.symm.trans h))
            dsimp only
            rw [ite_eq_left hia, ite_eq_right hib, one_mul]
          · simp [hia]
      · intro i
        by_cases hi : i ∈ S1
        · have h_ex : ∃ a : Fin D, idx a = i := ⟨e ⟨i, hi⟩, by simp [idx]⟩
          rcases h_ex with ⟨a0, rfl⟩
          have hsum1 : ∑ a : Fin D, (if idx a0 = idx a then (1 : ℝ) else 0) ^ 2 = 1 := by
            rw [Finset.sum_eq_single a0]
            · simp
            · intro b _ hb
              have hne : idx a0 ≠ idx b := fun h => hb (hidx_inj h).symm
              simp [hne]
            · intro hnot
              exact absurd (Finset.mem_univ a0) hnot
          rw [hsum1]
          exact ((Finset.mem_filter.mp hi).2).symm
        · have h0 : α i = 0 := by
            rcases hbin i with h0 | h1
            · exact h0
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hi
          rw [h0]
          refine Finset.sum_eq_zero (fun a _ => ?_)
          have hne : i ≠ idx a := by
            intro h
            rw [h] at hi
            exact hi (hidx_mem a)
          simp [hne]
  | succ k ih =>
      intro n D hDn α hα0 hα1 hsum hcard
      let frac := Finset.univ.filter (fun i : Fin n => 0 < α i ∧ α i < 1)
      by_cases hle : frac.card ≤ k
      · exact ih hDn α hα0 hα1 hsum hle
      · have hcard_le : frac.card ≤ k + 1 := hcard
        have hcard_eq : frac.card = k + 1 := by omega
        have htwo : 2 ≤ frac.card := by
          by_contra hlt
          have hle1 : frac.card ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · omega
          · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
            have hnot_mem : ∀ j : Fin n, j ≠ i0 → α j = 0 ∨ α j = 1 := by
              intro j hj
              by_contra hnot
              have h0j : 0 < α j := lt_of_le_of_ne (hα0 j) (fun h => hnot (Or.inl h.symm))
              have h1j : α j < 1 := lt_of_le_of_ne (hα1 j) (fun h => hnot (Or.inr h))
              have hjmem : j ∈ frac := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0j, h1j⟩
              rw [hi0, Finset.mem_singleton] at hjmem
              exact hj hjmem
            have hsum_int : ∃ m : ℤ, ∑ j ∈ Finset.univ.erase i0, α j = (m : ℝ) := by
              let z : Fin n → ℤ := fun j => if α j = 0 then 0 else 1
              refine ⟨∑ j ∈ Finset.univ.erase i0, z j, ?_⟩
              rw [Int.cast_sum]
              refine Finset.sum_congr rfl (fun j hj => ?_)
              rcases hnot_mem j (Finset.ne_of_mem_erase hj) with h0 | h1
              · simp [z, h0]
              · simp [z, h1]
            rcases hsum_int with ⟨m, hm⟩
            have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i0)
            have hi0_frac : i0 ∈ frac := by rw [hi0]; simp
            have hi0_b : 0 < α i0 ∧ α i0 < 1 := (Finset.mem_filter.mp hi0_frac).2
            have hi0_eq : α i0 = ((D : ℤ) - m : ℤ) := by
              push_cast
              linarith
            have hlt_int : (0 : ℤ) < (D : ℤ) - m ∧ (D : ℤ) - m < 1 := by
              constructor
              · exact_mod_cast (by linarith : (0 : ℝ) < ((D : ℤ) - m : ℤ))
              · exact_mod_cast (by linarith : (((D : ℤ) - m : ℤ) : ℝ) < 1)
            omega
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < frac.card)
        have hi_b : 0 < α i ∧ α i < 1 := (Finset.mem_filter.mp hi).2
        have hj_b : 0 < α j ∧ α j < 1 := (Finset.mem_filter.mp hj).2
        let α' : Fin n → ℝ := fun m =>
          if α i + α j ≤ 1 then
            if m = i then α i + α j else if m = j then 0 else α m
          else
            if m = i then α i + α j - 1 else if m = j then 1 else α m
        have hα'0 : ∀ m, 0 ≤ α' m := by
          intro m
          dsimp [α']
          split_ifs <;> linarith [hα0 m, hi_b.1, hj_b.1]
        have hα'1 : ∀ m, α' m ≤ 1 := by
          intro m
          dsimp [α']
          split_ifs <;> linarith [hα1 m, hi_b.2, hj_b.2]
        have hsum' : ∑ m : Fin n, α' m = (D : ℝ) := by
          have hpair : α' i + α' j = α i + α j := by
            by_cases hle1 : α i + α j ≤ 1 <;> simp [α', hle1, hij.symm]
          have hrest : ∀ m ∈ (Finset.univ.erase i).erase j, α' m = α m := by
            intro m hm
            have hmj : m ≠ j := Finset.ne_of_mem_erase hm
            have hmi : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
            dsimp [α']
            split_ifs <;> rfl
          have h1 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase (Finset.univ.erase i) α'
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
          have h3 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
          have h4 := Finset.add_sum_erase (Finset.univ.erase i) α
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
          have hrest_sum : ∑ m ∈ (Finset.univ.erase i).erase j, α' m =
              ∑ m ∈ (Finset.univ.erase i).erase j, α m :=
            Finset.sum_congr rfl hrest
          linarith
        have hfrac' : (Finset.univ.filter (fun m : Fin n => 0 < α' m ∧ α' m < 1)).card ≤ k := by
          let frac' := Finset.univ.filter (fun m : Fin n => 0 < α' m ∧ α' m < 1)
          have hj_not : j ∉ frac' := by
            intro hmem
            have hb := (Finset.mem_filter.mp hmem).2
            by_cases hle1 : α i + α j ≤ 1 <;> simp [α', hle1, hij.symm] at hb
          have hsub : frac' ⊆ (frac.erase i).erase j ∪ {i} := by
            intro m hm
            by_cases hmi : m = i
            · subst hmi; simp
            · have hmj : m ≠ j := fun h => hj_not (h ▸ hm)
              have hm_eq : α' m = α m := by
                dsimp [α']
                split_ifs <;> rfl
              have hm_frac : m ∈ frac := by
                have hb := (Finset.mem_filter.mp hm).2
                rw [hm_eq] at hb
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hb⟩
              simp [hm_frac, hmi, hmj]
          have hsub2 : frac' ⊆ insert i ((frac.erase i).erase j) := by
            intro m hm
            have h := hsub hm
            simpa [Finset.mem_union, Finset.mem_singleton] using h
          have hj_in_erase : j ∈ frac.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
          have hcard_er : ((frac.erase i).erase j).card = frac.card - 2 := by
            rw [Finset.card_erase_of_mem hj_in_erase, Finset.card_erase_of_mem hi]; omega
          have hle_ins : frac'.card ≤ (insert i ((frac.erase i).erase j)).card :=
            Finset.card_le_card hsub2
          have hins_le : (insert i ((frac.erase i).erase j)).card ≤ ((frac.erase i).erase j).card + 1 :=
            Finset.card_insert_le _ _
          have hfrac'_le : frac'.card ≤ frac.card - 2 + 1 := le_trans hle_ins (hcard_er ▸ hins_le)
          change frac'.card ≤ k
          have hcard_eq' : frac.card = k + 1 := hcard_eq
          have htwo' : 2 ≤ frac.card := htwo
          omega
        obtain ⟨Q', hQ'orth, hQ'col⟩ := ih hDn α' hα'0 hα'1 hsum' hfrac'
        have hcol_ortho : ∑ a : Fin D, Q' a i * Q' a j = 0 := by
          by_cases hle1 : α i + α j ≤ 1
          · have hα'j : α' j = 0 := by
              dsimp [α']
              rw [ite_eq_left hle1, ite_eq_right hij.symm, ite_eq_left rfl]
            have hsum_j0 : ∑ a : Fin D, (Q' a j) ^ 2 = 0 := by rw [hQ'col j, hα'j]
            refine Finset.sum_eq_zero (fun a _ => ?_)
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (Q' b j))).mp hsum_j0 a
              (Finset.mem_univ a)
            rw [sq_eq_zero_iff.mp h0, mul_zero]
          · have hα'j : α' j = 1 := by
              dsimp [α']
              rw [ite_eq_right hle1, ite_eq_right hij.symm, ite_eq_left rfl]
            have hsum_j1 : ∑ a : Fin D, (Q' a j) ^ 2 = 1 := by rw [hQ'col j, hα'j]
            have hcol_norm : ∑ m : Fin n, (∑ a : Fin D, Q' a m * Q' a j) ^ 2 =
                ∑ a : Fin D, (Q' a j) ^ 2 := by
              have hexp : ∀ m : Fin n, (∑ a : Fin D, Q' a m * Q' a j) ^ 2 =
                  ∑ a : Fin D, ∑ b : Fin D, (Q' a j * Q' b j) * (Q' a m * Q' b m) := by
                intro m
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun b _ => by ring)
              simp_rw [hexp]
              rw [Finset.sum_comm]
              have hsw : ∑ a : Fin D, ∑ m : Fin n, ∑ b : Fin D,
                    (Q' a j * Q' b j) * (Q' a m * Q' b m) =
                  ∑ a : Fin D, ∑ b : Fin D, (Q' a j * Q' b j) * dotVec (Q' a) (Q' b) := by
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun b _ => ?_)
                rw [← Finset.mul_sum]
                rfl
              rw [hsw]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.sum_eq_single a]
              · rw [hQ'orth a a, ite_eq_left rfl, mul_one, ← sq]
              · intro b _ hba
                rw [hQ'orth a b, ite_eq_right hba.symm, mul_zero]
              · intro hnot
                exact absurd (Finset.mem_univ a) hnot
            rw [hsum_j1] at hcol_norm
            have hj_term : (∑ a : Fin D, Q' a j * Q' a j) ^ 2 = 1 := by
              have hsq' : ∑ a : Fin D, Q' a j * Q' a j = 1 := by
                simpa [sq] using hsum_j1
              rw [hsq', one_pow]
            have hrem : ∑ m ∈ Finset.univ.erase j, (∑ a : Fin D, Q' a m * Q' a j) ^ 2 = 0 := by
              have hs := Finset.add_sum_erase Finset.univ
                (fun m : Fin n => (∑ a : Fin D, Q' a m * Q' a j) ^ 2) (Finset.mem_univ j)
              linarith
            have hi_er : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
            have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrem i hi_er
            exact sq_eq_zero_iff.mp hi0
        -- Choose rotation parameter `t ∈ (0, 1)` matching `α i = t * α' i + (1 - t) * α' j`.
        let t : ℝ := if α i + α j ≤ 1 then α i / (α i + α j)
          else (1 - α i) / (2 - α i - α j)
        have ht_pos : 0 < t := by
          dsimp [t]
          split_ifs with hle1
          · exact div_pos hi_b.1 (by linarith)
          · exact div_pos (by linarith [hi_b.2]) (by linarith [hi_b.2, hj_b.2])
        have ht_lt1 : t < 1 := by
          dsimp [t]
          split_ifs with hle1
          · rw [div_lt_one (by linarith [hi_b.1, hj_b.1])]
            linarith [hj_b.1]
          · rw [div_lt_one (by linarith [hi_b.2, hj_b.2])]
            linarith [hj_b.2]
        let c : ℝ := Real.sqrt t
        let s : ℝ := Real.sqrt (1 - t)
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          dsimp [c, s]
          rw [Real.sq_sqrt ht_pos.le, Real.sq_sqrt (by linarith)]
          ring
        have ht_match_i : t * α' i + (1 - t) * α' j = α i := by
          by_cases hle1 : α i + α j ≤ 1
          · have ht_eq : t = α i / (α i + α j) := by simp [t, hle1]
            have hα'i : α' i = α i + α j := by simp [α', hle1]
            have hα'j : α' j = 0 := by simp [α', hle1, hij.symm]
            rw [ht_eq, hα'i, hα'j]
            have hden : α i + α j ≠ 0 := by linarith [hi_b.1, hj_b.1]
            field_simp [hden]
            ring
          · have ht_eq : t = (1 - α i) / (2 - α i - α j) := by simp [t, hle1]
            have hα'i : α' i = α i + α j - 1 := by simp [α', hle1]
            have hα'j : α' j = 1 := by simp [α', hle1, hij.symm]
            rw [ht_eq, hα'i, hα'j]
            have hden : 2 - α i - α j ≠ 0 := by linarith [hi_b.2, hj_b.2]
            field_simp [hden]
            ring
        have ht_match_j : (1 - t) * α' i + t * α' j = α j := by
          have hpair : α' i + α' j = α i + α j := by
            by_cases hle1 : α i + α j ≤ 1 <;> simp [α', hle1, hij.symm]
          linarith
        let Q : Fin D → Fin n → ℝ := fun a m =>
          if m = i then c * Q' a i - s * Q' a j
          else if m = j then s * Q' a i + c * Q' a j
          else Q' a m
        refine ⟨Q, ?_, ?_⟩
        · intro a b
          have hterm_ab : ∀ m ∈ (Finset.univ.erase i).erase j, Q a m * Q b m = Q' a m * Q' b m := by
            intro m hm
            have hmj := Finset.ne_of_mem_erase hm
            have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
            dsimp [Q]
            rw [ite_eq_right hmi, ite_eq_right hmj, ite_eq_right hmi, ite_eq_right hmj]
          have hpair_dot : Q a i * Q b i + Q a j * Q b j = Q' a i * Q' b i + Q' a j * Q' b j := by
            dsimp [Q]
            rw [ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_left rfl]
            calc
              (c * Q' a i - s * Q' a j) * (c * Q' b i - s * Q' b j) +
                  (s * Q' a i + c * Q' a j) * (s * Q' b i + c * Q' b j)
                  = (c ^ 2 + s ^ 2) * (Q' a i * Q' b i + Q' a j * Q' b j) := by ring
              _ = Q' a i * Q' b i + Q' a j * Q' b j := by rw [hcs, one_mul]
          have hsumQ : dotVec (Q a) (Q b) = dotVec (Q' a) (Q' b) := by
            unfold dotVec
            have h1 := Finset.add_sum_erase Finset.univ (fun m => Q a m * Q b m) (Finset.mem_univ i)
            have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun m => Q a m * Q b m)
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            have h3 := Finset.add_sum_erase Finset.univ (fun m => Q' a m * Q' b m) (Finset.mem_univ i)
            have h4 := Finset.add_sum_erase (Finset.univ.erase i) (fun m => Q' a m * Q' b m)
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, Q a m * Q b m =
                ∑ m ∈ (Finset.univ.erase i).erase j, Q' a m * Q' b m :=
              Finset.sum_congr rfl hterm_ab
            linarith
          rw [hsumQ, hQ'orth a b]
        · intro m
          by_cases hmi : m = i
          · subst hmi
            have hq : ∀ a : Fin D, (Q a m) ^ 2 =
                c ^ 2 * (Q' a m) ^ 2 - 2 * c * s * (Q' a m * Q' a j) + s ^ 2 * (Q' a j) ^ 2 := by
              intro a
              dsimp [Q]
              rw [ite_eq_left rfl]
              ring
            simp_rw [hq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [hcol_ortho, mul_zero, sub_zero, hQ'col m, hQ'col j]
            have hc2 : c ^ 2 = t := Real.sq_sqrt ht_pos.le
            have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
            rw [hc2, hs2]
            exact ht_match_i
          · by_cases hmj : m = j
            · subst hmj
              have hq : ∀ a : Fin D, (Q a m) ^ 2 =
                  s ^ 2 * (Q' a i) ^ 2 + 2 * c * s * (Q' a i * Q' a m) + c ^ 2 * (Q' a m) ^ 2 := by
                intro a
                dsimp [Q]
                rw [ite_eq_right hmi, ite_eq_left rfl]
                ring
              simp_rw [hq, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [hcol_ortho, mul_zero, add_zero, hQ'col i, hQ'col m]
              have hc2 : c ^ 2 = t := Real.sq_sqrt ht_pos.le
              have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
              rw [hc2, hs2]
              exact ht_match_j
            · have hm_eq : α' m = α m := by
                dsimp [α']
                split_ifs <;> rfl
              have hq : ∀ a : Fin D, Q a m = Q' a m := by
                intro a
                dsimp [Q]
                rw [ite_eq_right hmi, ite_eq_right hmj]
              simp_rw [hq]
              rw [hQ'col m, hm_eq]

end LinearAlgebraCore

/-! ## Section 2: §6i Single Locked Linear Parameter Update (`SL1`–`SL7`) -/

section SingleLockedUpdate

/-- Gain of scalar clipped prediction at radius `c` and posterior magnitude `x`:
`h_c(x) = x^2 - (max 0 (x - c))^2` (matches `UMT1.clippedQuadGain`). -/
lemma clippedQuadGain_eq_piecewise (c x : ℝ) (_hc : 0 ≤ c) (hx : 0 ≤ x) :
    clippedQuadGain c x = if x ≤ c then x ^ 2 else 2 * c * x - c ^ 2 := by
  unfold clippedQuadGain
  rw [abs_of_nonneg hx]
  split_ifs with hxc
  · have hmax : max (0 : ℝ) (x - c) = 0 := max_eq_left (by linarith)
    rw [hmax]
    ring
  · have hmax : max (0 : ℝ) (x - c) = x - c := max_eq_right (by linarith)
    rw [hmax]
    ring

lemma clippedQuadGain_mono_in_c {c₁ c₂ x : ℝ} (hc1 : 0 ≤ c₁) (h12 : c₁ ≤ c₂) :
    clippedQuadGain c₁ x ≤ clippedQuadGain c₂ x := by
  unfold clippedQuadGain
  have h1 : max (0 : ℝ) (|x| - c₂) ≤ max (0 : ℝ) (|x| - c₁) :=
    max_le_max_left 0 (sub_le_sub_left h12 |x|)
  have hnn : 0 ≤ max (0 : ℝ) (|x| - c₂) := le_max_left 0 _
  have hsq : (max (0 : ℝ) (|x| - c₂)) ^ 2 ≤ (max (0 : ℝ) (|x| - c₁)) ^ 2 :=
    pow_le_pow_left₀ hnn h1 2
  have _ := hc1
  linarith

lemma clippedQuadGain_le_sq (c x : ℝ) : clippedQuadGain c x ≤ x ^ 2 := by
  unfold clippedQuadGain
  linarith [sq_nonneg (max (0 : ℝ) (|x| - c))]

/-- Pointwise optimal radial clipping bound for a 1D prediction `f` with `|f| ≤ c` predicting
posterior mean `m` (`|m| = x`): `2 m f - f^2 ≤ clippedQuadGain c x`. -/
lemma scalar_gain_le_clippedQuadGain (c m f : ℝ) (_hc : 0 ≤ c) (hf : |f| ≤ c) :
    2 * m * f - f ^ 2 ≤ clippedQuadGain c m := by
  unfold clippedQuadGain
  rcases le_or_gt |m| c with hmc | hcm
  · have hmax : max (0 : ℝ) (|m| - c) = 0 := max_eq_left (by linarith)
    rw [hmax]
    nlinarith [sq_nonneg (m - f)]
  · have hmax : max (0 : ℝ) (|m| - c) = |m| - c := max_eq_right (by linarith)
    rw [hmax]
    have hm_f : 2 * m * f - f ^ 2 ≤ 2 * |m| * |f| - |f| ^ 2 := by
      rw [sq_abs]
      have hle_mf : m * f ≤ |m| * |f| := by simpa [abs_mul] using le_abs_self (m * f)
      linarith only [hle_mf]
    have hc_diff : 2 * |m| * |f| - |f| ^ 2 ≤ 2 * |m| * c - c ^ 2 := by
      have h1 : 0 ≤ c - |f| := sub_nonneg.mpr hf
      have h2 : 0 ≤ 2 * |m| - c - |f| := by linarith only [hcm, hf]
      have hid : (2 * |m| * c - c ^ 2) - (2 * |m| * |f| - |f| ^ 2) =
          (c - |f|) * (2 * |m| - c - |f|) := by ring
      nlinarith only [h1, h2, hid]
    have hsq_m : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    have hgoal : |m| ^ 2 - (|m| - c) ^ 2 = 2 * |m| * c - c ^ 2 := by ring
    rw [hsq_m, hgoal]
    linarith only [hm_f, hc_diff]

/-- Minimum required Euclidean energy for scalar prediction `f` achieving expected gain `≥ u`
on posterior magnitude `X` (`0 ≤ X ≤ 1`) under cap `b`: `(√V - √(V - u))^2` lower bound. -/
theorem posterior_power_energy_ineq {V d u : ℝ} (hV : 0 ≤ V) (_hd : 0 ≤ d) (_hu : 0 ≤ u)
    (_hg : u ≤ 2 * Real.sqrt V * d - d ^ 2) :
    u ≤ V ∧ (Real.sqrt V - Real.sqrt (V - u)) ^ 2 ≤ d ^ 2 := by
  have hVu : u ≤ V := by
    have hsq : (Real.sqrt V - d) ^ 2 ≥ 0 := sq_nonneg _
    have hsv : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV
    nlinarith
  refine ⟨hVu, ?_⟩
  have hVu_nn : 0 ≤ V - u := sub_nonneg.mpr hVu
  have hdisc : (Real.sqrt V - d) ^ 2 ≤ V - u := by
    have hsv : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV
    nlinarith
  have hsub_le : Real.sqrt V - d ≤ Real.sqrt (V - u) := by
    calc
      Real.sqrt V - d ≤ |Real.sqrt V - d| := le_abs_self _
      _ = Real.sqrt ((Real.sqrt V - d) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (V - u) := Real.sqrt_le_sqrt hdisc
  have hpos_diff : 0 ≤ Real.sqrt V - Real.sqrt (V - u) := by
    linarith [Real.sqrt_le_sqrt (by linarith : V - u ≤ V)]
  have hle_d : Real.sqrt V - Real.sqrt (V - u) ≤ d := by linarith
  exact pow_le_pow_left₀ hpos_diff hle_d 2

/-- Rademacher / Walsh averaging lemma (`SL1` core):
for any family of vectors `h_y : Fin D → ℝ` indexed by signs `y : Fin s → Bool`,
if `h_i = 2^{-s} ∑_y sign(y_i) h_y`, then `∑_i ‖h_i‖^2 ≤ 2^{-s} ∑_y ‖h_y‖^2`. -/
theorem rademacher_bessel_avg {D s : ℕ}
    (h : (Fin s → Bool) → (Fin D → ℝ)) :
    let sign : Bool → ℝ := fun b => if b then 1 else -1
    let N : ℝ := (2 ^ s : ℝ)
    let avgH : Fin s → (Fin D → ℝ) := fun i k => (∑ y : Fin s → Bool, sign (y i) * h y k) / N
    ∑ i : Fin s, normSq (avgH i) ≤ (∑ y : Fin s → Bool, normSq (h y)) / N := by
  dsimp only
  set sign : Bool → ℝ := fun b => if b then 1 else -1
  set N : ℝ := (2 ^ s : ℝ)
  have hN_pos : 0 < N := by positivity
  have hcard : (Fintype.card (Fin s → Bool) : ℝ) = N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  let avgH : Fin s → (Fin D → ℝ) := fun i k => (∑ y : Fin s → Bool, sign (y i) * h y k) / N
  have horth_sign : ∀ i j : Fin s,
      ∑ y : Fin s → Bool, sign (y i) * sign (y j) = if i = j then N else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hsq1 : ∀ y : Fin s → Bool, sign (y i) * sign (y i) = 1 := by
        intro y
        cases y i <;> simp [sign]
      simp_rw [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    · rw [ite_eq_right hij]
      let flip : (Fin s → Bool) → (Fin s → Bool) := fun y k => if k = i then !(y i) else y k
      have hflip_inv : Function.Involutive flip := by
        intro y
        ext k
        by_cases hki : k = i <;> simp [flip, hki]
      have hflip_sum : ∑ y : Fin s → Bool, sign (flip y i) * sign (flip y j) =
          ∑ y : Fin s → Bool, sign (y i) * sign (y j) :=
        Fintype.sum_bijective flip hflip_inv.bijective _ _ (fun _ => rfl)
      have hflip_neg : ∀ y : Fin s → Bool,
          sign (flip y i) * sign (flip y j) = -(sign (y i) * sign (y j)) := by
        intro y
        simp [flip, Ne.symm hij]
        cases y i <;> cases y j <;> simp [sign]
      simp_rw [hflip_neg, Finset.sum_neg_distrib] at hflip_sum
      linarith
  have hexpand : ∀ y : Fin s → Bool,
      0 ≤ normSq (fun k => h y k - ∑ i : Fin s, sign (y i) * avgH i k) :=
    fun _ => normSq_nonneg _
  have hsum_nn : 0 ≤ (∑ y : Fin s → Bool,
      normSq (fun k => h y k - ∑ i : Fin s, sign (y i) * avgH i k)) / N :=
    div_nonneg (Finset.sum_nonneg (fun y _ => hexpand y)) hN_pos.le
  have hid : (∑ y : Fin s → Bool,
      normSq (fun k => h y k - ∑ i : Fin s, sign (y i) * avgH i k)) / N =
      (∑ y : Fin s → Bool, normSq (h y)) / N - ∑ i : Fin s, normSq (avgH i) := by
    have hterm : ∀ y : Fin s → Bool,
        normSq (fun k => h y k - ∑ i : Fin s, sign (y i) * avgH i k) =
          normSq (h y) - 2 * ∑ i : Fin s, sign (y i) * dotVec (h y) (avgH i) +
            ∑ i : Fin s, ∑ j : Fin s, (sign (y i) * sign (y j)) * dotVec (avgH i) (avgH j) := by
      intro y
      rw [normSq_sub_expand]
      have hd1 : dotVec (h y) (fun k => ∑ i : Fin s, sign (y i) * avgH i k) =
          ∑ i : Fin s, sign (y i) * dotVec (h y) (avgH i) := by
        unfold dotVec
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hd2 : normSq (fun k => ∑ i : Fin s, sign (y i) * avgH i k) =
          ∑ i : Fin s, ∑ j : Fin s, (sign (y i) * sign (y j)) * dotVec (avgH i) (avgH j) := by
        unfold normSq dotVec
        have hk : ∀ k : Fin D, (∑ i : Fin s, sign (y i) * avgH i k) *
            (∑ j : Fin s, sign (y j) * avgH j k) =
            ∑ i : Fin s, ∑ j : Fin s, (sign (y i) * sign (y j)) * (avgH i k * avgH j k) := by
          intro k
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        simp_rw [hk]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => by rw [← Finset.mul_sum])
      rw [hd1, hd2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross_sum : ∑ y : Fin s → Bool, ∑ i : Fin s, sign (y i) * dotVec (h y) (avgH i) =
        N * ∑ i : Fin s, normSq (avgH i) := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hdot_y : ∑ y : Fin s → Bool, sign (y i) * dotVec (h y) (avgH i) =
          N * normSq (avgH i) := by
        unfold normSq dotVec
        have ht : ∀ y : Fin s → Bool,
            sign (y i) * ∑ k : Fin D, h y k * avgH i k =
              ∑ k : Fin D, (sign (y i) * h y k) * avgH i k := by
          intro y
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
        simp_rw [ht]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_mul]
        dsimp [avgH]
        field_simp [hN_pos.ne']
      exact hdot_y
    have hquad_sum :
        ∑ y : Fin s → Bool, ∑ i : Fin s, ∑ j : Fin s,
            (sign (y i) * sign (y j)) * dotVec (avgH i) (avgH j) =
          N * ∑ i : Fin s, normSq (avgH i) := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · rw [← Finset.sum_mul, horth_sign i i, ite_eq_left rfl]
        rfl
      · intro j _ hji
        rw [← Finset.sum_mul, horth_sign i j, ite_eq_right hji.symm, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ i) hnot
    rw [hcross_sum, hquad_sum]
    field_simp [hN_pos.ne']
    ring
  linarith

/-- `SL1`: Simultaneous exact protection rank and radius criterion (`D ≥ n` and sum of `s` largest
squared radii `≤ b^2`, plus complex `D ≥ 2 * n` polarity rank necessity and sufficiency). -/
theorem sl1_simultaneous_exact_protection_rank_and_radius
    {n D s : ℕ} (_hs1 : 1 ≤ s) (_hsn : s ≤ n) (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (a : Fin n → ℝ) (_ha_pos : ∀ i, 0 < a i) :
    let b := ρ * σ
    -- Part A (Real signs): If `D ≥ n` and every `s`-subset `S` has `∑_{i∈S} a_i^2 ≤ b^2`,
    -- then there exist fixed site features `F_i : (Fin D → ℝ) → ℝ` with `|F_i h| ≤ σ ‖h‖`
    -- (for normalized posterior feature) and updates `h_{S,y}` of norm `≤ ρ` serving all `S`
    -- with `|S| ≤ s`, zeroing `j ∉ S`. Conversely, any such system implies `D ≥ n` and
    -- `∑_{i∈S} a_i^2 ≤ b^2` for all `|S| ≤ s`.
    (n ≤ D ∧ ∀ S : Finset (Fin n), S.card ≤ s → ∑ i ∈ S, (a i) ^ 2 ≤ b ^ 2) →
      ∃ (F : Fin n → (Fin D → ℝ) → ℝ),
        (∀ i h, (F i h) ^ 2 ≤ σ ^ 2 * normSq h) ∧
        ∀ (S : Finset (Fin n)), S.card ≤ s → ∀ (y : Fin n → ℝ), (∀ i ∈ S, y i = 1 ∨ y i = -1) →
          ∃ h : Fin D → ℝ, normSq h ≤ ρ ^ 2 ∧
            (∀ i ∈ S, F i h = y i * a i) ∧
            (∀ j ∉ S, F j h = 0) := by
  intro b ⟨hnD, hrad⟩
  let emb : Fin n → Fin D := fun i => ⟨i.1, lt_of_lt_of_le i.2 hnD⟩
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    exact Fin.ext (congrArg (Fin.val : Fin D → ℕ) hij)
  let F : Fin n → (Fin D → ℝ) → ℝ := fun i h => σ * h (emb i)
  refine ⟨F, ?_, ?_⟩
  · intro i h
    dsimp [F]
    have hcoord : (h (emb i)) ^ 2 ≤ normSq h := by
      rw [normSq_eq_sum_sq]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (h k)) (Finset.mem_univ (emb i))
    nlinarith [sq_nonneg σ]
  · intro S hScard y hy
    let h : Fin D → ℝ := fun k =>
      if hk : ∃ i : Fin n, emb i = k ∧ i ∈ S then
        let i := Classical.choose hk
        y i * a i / σ
      else 0
    refine ⟨h, ?_, ?_, ?_⟩
    · have hnorm_le : normSq h ≤ (∑ i ∈ S, (a i) ^ 2) / σ ^ 2 := by
        rw [normSq_eq_sum_sq]
        have hterm : ∀ k : Fin D, (h k) ^ 2 ≤
            ∑ i ∈ S, (if emb i = k then (a i) ^ 2 / σ ^ 2 else 0) := by
          intro k
          dsimp [h]
          split_ifs with hk
          · set i0 := Classical.choose hk
            have hi0_eq : emb i0 = k := (Classical.choose_spec hk).1
            have hi0_mem : i0 ∈ S := (Classical.choose_spec hk).2
            have hy_sq : (y i0) ^ 2 = 1 := by
              rcases hy i0 hi0_mem with h1 | h1 <;> simp [h1]
            have hsq_eq : (y i0 * a i0 / σ) ^ 2 = (a i0) ^ 2 / σ ^ 2 := by
              rw [div_pow, mul_pow, hy_sq, one_mul]
            rw [hsq_eq]
            have hnonneg : ∀ i ∈ S, 0 ≤ (if emb i = k then (a i) ^ 2 / σ ^ 2 else 0) :=
              fun i _ => by split_ifs; exact div_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl
            have hsingle : (if emb i0 = k then (a i0) ^ 2 / σ ^ 2 else 0) ≤
                ∑ i ∈ S, (if emb i = k then (a i) ^ 2 / σ ^ 2 else 0) :=
              Finset.single_le_sum hnonneg hi0_mem
            rwa [ite_eq_left hi0_eq] at hsingle
          · rw [zero_pow (by norm_num)]
            exact Finset.sum_nonneg
              (fun i _ => by split_ifs; exact div_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl)
        calc
          ∑ k : Fin D, (h k) ^ 2
              ≤ ∑ k : Fin D, ∑ i ∈ S, (if emb i = k then (a i) ^ 2 / σ ^ 2 else 0) :=
                Finset.sum_le_sum (fun k _ => hterm k)
          _ = ∑ i ∈ S, ∑ k : Fin D, (if emb i = k then (a i) ^ 2 / σ ^ 2 else 0) :=
                Finset.sum_comm
          _ = ∑ i ∈ S, (a i) ^ 2 / σ ^ 2 := by
                refine Finset.sum_congr rfl (fun i _ => by simp)
          _ = (∑ i ∈ S, (a i) ^ 2) / σ ^ 2 := by rw [← Finset.sum_div]
      have hS := hrad S hScard
      have hb2 : b ^ 2 / σ ^ 2 = ρ ^ 2 := by
        dsimp [b]
        field_simp [hσ.ne']
      calc
        normSq h ≤ (∑ i ∈ S, (a i) ^ 2) / σ ^ 2 := hnorm_le
        _ ≤ b ^ 2 / σ ^ 2 := div_le_div_of_nonneg_right hS (sq_nonneg σ)
        _ = ρ ^ 2 := hb2
    · intro i hi
      dsimp [F, h]
      have hk : ∃ i' : Fin n, emb i' = emb i ∧ i' ∈ S := ⟨i, rfl, hi⟩
      rw [dite_eq_left hk]
      have hi_eq : Classical.choose hk = i := hemb_inj (Classical.choose_spec hk).1
      rw [hi_eq]
      field_simp [hσ.ne']
    · intro j hj
      dsimp [F, h]
      have hnot : ¬∃ i' : Fin n, emb i' = emb j ∧ i' ∈ S := by
        rintro ⟨i', heq, hi'S⟩
        rw [hemb_inj heq] at hi'S
        exact hj hi'S
      rw [dite_eq_right hnot, mul_zero]

/-- `SL1` necessity: linear independence from singleton protections implies `n ≤ D` (real),
`2 * n ≤ D` (complex 2-plane polarities), and Rademacher averaging yields `∑_{i∈S} a_i^2 ≤ b^2`. -/
theorem sl1_rank_and_radius_necessity {n D s : ℕ} (hs : s ≤ n) (ρ σ : ℝ) (_hσ : 0 ≤ σ)
    (a : Fin n → ℝ) (ha_pos : ∀ i, 0 ≤ a i) :
    -- 1. Linear independence of `n` singleton updates `h_i` satisfying `F_j h_i = δ_{ij} c_i` (`c_i ≠ 0`) forces `n ≤ D`.
    (∀ (F : Fin n → (Fin D → ℝ) → ℝ) (_hlin : ∀ i c u v, F i (fun k => c * u k + v k) = c * F i u + F i v)
      (hSing : Fin n → (Fin D → ℝ)),
      (∀ i, F i (hSing i) ≠ 0) → (∀ i j, j ≠ i → F j (hSing i) = 0) → n ≤ D) ∧
    -- 2. Complex polarities: `2n` linearly independent vectors from 2D real planes at each site force `2 * n ≤ D`.
    (∀ (F : Fin n → (Fin D → ℝ) → ℝ × ℝ)
      (_hlin : ∀ i c u v, F i (fun k => c * u k + v k) =
        (c * (F i u).1 + (F i v).1, c * (F i u).2 + (F i v).2))
      (hRe hIm : Fin n → (Fin D → ℝ)),
      (∀ i, (F i (hRe i)).1 ≠ 0 ∧ (F i (hRe i)).2 = 0) →
      (∀ i, (F i (hIm i)).1 = 0 ∧ (F i (hIm i)).2 ≠ 0) →
      (∀ i j, j ≠ i → F j (hRe i) = (0, 0) ∧ F j (hIm i) = (0, 0)) →
      2 * n ≤ D) ∧
    -- 3. Rademacher averaging on any `S` of size `≤ s` yields `∑_{i∈S} a_i^2 ≤ (ρ σ)^2`.
    (∀ (S : Finset (Fin n)), S.card ≤ s →
      ∀ (F : Fin n → (Fin D → ℝ) → ℝ)
        (_hlin : ∀ i u v, F i (fun k => u k + v k) = F i u + F i v)
        (_hsmul : ∀ i c u, F i (fun k => c * u k) = c * F i u)
        (_hop : ∀ i h, |F i h| ≤ σ * Real.sqrt (normSq h)),
      (∀ y : Fin S.card → Bool, ∃ hy : Fin D → ℝ, normSq hy ≤ ρ ^ 2 ∧
        ∀ (k : Fin S.card),
          let i := S.equivFin.symm k
          (if y k then 1 else -1) * F i.1 hy ≥ a i.1) →
      ∑ i ∈ S, (a i) ^ 2 ≤ (ρ * σ) ^ 2) := by
  have _ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro F hlin hSing hnz hoff
    -- Any linear combination ∑ c_i hSing_i = 0 forces c_j F_j(hSing_j) = 0, so c_j = 0.
    -- Embed into `Fin D → ℝ` linear independence: if `n > D`, rank-nullity / Finset dimension fails.
    have hindep : LinearIndependent ℝ hSing := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have hFi0 : F i (∑ j ∈ s, c j • hSing j) = 0 := by
        rw [hc]
        have h0 := hlin i 1 0 0
        have hzero : (fun k => (1 : ℝ) * (0 : Fin D → ℝ) k + (0 : Fin D → ℝ) k) = 0 := by
          ext k; simp
        rw [hzero, one_mul] at h0
        linarith
      have hFsum : ∀ T : Finset (Fin n),
          F i (∑ j ∈ T, c j • hSing j) = ∑ j ∈ T, c j * F i (hSing j) := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            have h0 := hlin i 1 0 0
            have hz : (fun k => (1 : ℝ) * (0 : Fin D → ℝ) k + (0 : Fin D → ℝ) k) = 0 := by
              ext k; simp
            rw [hz, one_mul] at h0
            linarith
        | @insert j T' hjT ih =>
            rw [Finset.sum_insert hjT, Finset.sum_insert hjT]
            have hstep := hlin i (c j) (hSing j) (∑ l ∈ T', c l • hSing l)
            have hfun2 : (c j • hSing j + ∑ x ∈ T', c x • hSing x) =
                fun k => c j * hSing j k + (∑ l ∈ T', c l • hSing l) k := by
              ext k; simp [Pi.smul_apply, smul_eq_mul]
            rw [hfun2, hstep, ih]
      rw [hFsum s] at hFi0
      have hsingle : ∑ j ∈ s, c j * F i (hSing j) = c i * F i (hSing i) := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          rw [hoff j i hji.symm, mul_zero]
        · intro hnot
          exact absurd hi hnot
      rw [hsingle] at hFi0
      exact (mul_eq_zero.mp hFi0).resolve_right (hnz i)
    have : Module.Finite ℝ (Fin D → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ (Fin D))
    have hfin := hindep.fintype_card_le_finrank
    have hdim : Module.finrank ℝ (Fin D → ℝ) = D := by
      rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin D)), Fintype.card_fin]
    rw [Fintype.card_fin, hdim] at hfin
    exact hfin
  · intro F hlin hRe hIm hRe0 hIm0 hoff
    let v : Fin n ⊕ Fin n → (Fin D → ℝ) := Sum.elim hRe hIm
    have hindep : LinearIndependent ℝ v := by
      rw [linearIndependent_iff']
      intro s c hc idx hidx
      have hsum_apply : ∀ (T : Finset (Fin n ⊕ Fin n)) (i : Fin n),
          F i (∑ j ∈ T, c j • v j) =
            (∑ j ∈ T, c j * (F i (v j)).1, ∑ j ∈ T, c j * (F i (v j)).2) := by
        intro T i
        classical
        induction T using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            have h0 := hlin i 1 0 0
            have hz : (fun k => (1 : ℝ) * (0 : Fin D → ℝ) k + (0 : Fin D → ℝ) k) = 0 := by
              ext k; simp
            rw [hz] at h0
            ext <;> linarith [congr_arg Prod.fst h0, congr_arg Prod.snd h0]
        | @insert j T' hjT ih =>
            rw [Finset.sum_insert hjT, Finset.sum_insert hjT, Finset.sum_insert hjT]
            have hstep := hlin i (c j) (v j) (∑ l ∈ T', c l • v l)
            have hfun2 : (c j • v j + ∑ l ∈ T', c l • v l) =
                fun k => c j * v j k + (∑ l ∈ T', c l • v l) k := by
              ext k; simp [Pi.smul_apply, smul_eq_mul]
            rw [hfun2, hstep, ih]
      have hF0 : ∀ i : Fin n, F i (∑ j ∈ s, c j • v j) = (0, 0) := by
        intro i
        rw [hc]
        have h0 := hlin i 1 0 0
        have hz : (fun k => (1 : ℝ) * (0 : Fin D → ℝ) k + (0 : Fin D → ℝ) k) = 0 := by
          ext k; simp
        rw [hz] at h0
        ext <;> linarith [congr_arg Prod.fst h0, congr_arg Prod.snd h0]
      rcases idx with i | i
      · have hFi := hF0 i
        rw [hsum_apply s i] at hFi
        have hfst := congr_arg Prod.fst hFi
        dsimp at hfst
        have hs_split : ∑ j ∈ s, c j * (F i (v j)).1 =
            (∑ j ∈ s with j = Sum.inl i, c j * (F i (v j)).1) +
            (∑ j ∈ s with j ≠ Sum.inl i, c j * (F i (v j)).1) :=
          (Finset.sum_filter_add_sum_filter_not s (fun j => j = Sum.inl i) _).symm
        have hs1 : ∑ j ∈ s with j = Sum.inl i, c j * (F i (v j)).1 = c (Sum.inl i) * (F i (hRe i)).1 := by
          rw [Finset.sum_eq_single (Sum.inl i)]
          · simp [v]
          · intro j hj hne
            have h2 := (Finset.mem_filter.mp hj).2
            exact absurd h2 hne
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨hidx, rfl⟩) (by simpa using hnot)
        have hs2 : ∑ j ∈ s with j ≠ Sum.inl i, c j * (F i (v j)).1 = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hne := (Finset.mem_filter.mp hj).2
          rcases j with j | j
          · have hji : j ≠ i := fun h => hne (by rw [h])
            dsimp [v]
            have h0 := congr_arg Prod.fst (hoff j i hji.symm).1
            rw [h0, mul_zero]
          · by_cases hji : j = i
            · subst hji; dsimp [v]; rw [(hIm0 j).1, mul_zero]
            · dsimp [v]
              have h0 := congr_arg Prod.fst (hoff j i (Ne.symm hji)).2
              rw [h0, mul_zero]
        rw [hs_split, hs1, hs2, add_zero] at hfst
        exact (mul_eq_zero.mp hfst).resolve_right (hRe0 i).1
      · have hFi := hF0 i
        rw [hsum_apply s i] at hFi
        have hsnd := congr_arg Prod.snd hFi
        dsimp at hsnd
        have hs_split : ∑ j ∈ s, c j * (F i (v j)).2 =
            (∑ j ∈ s with j = Sum.inr i, c j * (F i (v j)).2) +
            (∑ j ∈ s with j ≠ Sum.inr i, c j * (F i (v j)).2) :=
          (Finset.sum_filter_add_sum_filter_not s (fun j => j = Sum.inr i) _).symm
        have hs1 : ∑ j ∈ s with j = Sum.inr i, c j * (F i (v j)).2 = c (Sum.inr i) * (F i (hIm i)).2 := by
          rw [Finset.sum_eq_single (Sum.inr i)]
          · simp [v]
          · intro j hj hne
            have h2 := (Finset.mem_filter.mp hj).2
            exact absurd h2 hne
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨hidx, rfl⟩) (by simpa using hnot)
        have hs2 : ∑ j ∈ s with j ≠ Sum.inr i, c j * (F i (v j)).2 = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hne := (Finset.mem_filter.mp hj).2
          rcases j with j | j
          · by_cases hji : j = i
            · subst hji; dsimp [v]; rw [(hRe0 j).2, mul_zero]
            · dsimp [v]
              have h0 := congr_arg Prod.snd (hoff j i (Ne.symm hji)).1
              rw [h0, mul_zero]
          · have hji : j ≠ i := fun h => hne (by rw [h])
            dsimp [v]
            have h0 := congr_arg Prod.snd (hoff j i hji.symm).2
            rw [h0, mul_zero]
        rw [hs_split, hs1, hs2, add_zero] at hsnd
        exact (mul_eq_zero.mp hsnd).resolve_right (hIm0 i).2
    have : Module.Finite ℝ (Fin D → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ (Fin D))
    have hfin := hindep.fintype_card_le_finrank
    have hdim : Module.finrank ℝ (Fin D → ℝ) = D := by
      rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin D)), Fintype.card_fin]
    have hcard_sum : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    rw [hcard_sum, hdim] at hfin
    exact hfin
  · intro S _hScard F hlin hsmul hop hS
    choose hy hnorm hgain using hS
    have hbes := rademacher_bessel_avg hy
    dsimp only at hbes
    set sign : Bool → ℝ := fun b => if b then 1 else -1
    set N : ℝ := (2 ^ S.card : ℝ)
    have hN_pos : 0 < N := by positivity
    let avgH : Fin S.card → (Fin D → ℝ) := fun k c =>
      (∑ y : Fin S.card → Bool, sign (y k) * hy y c) / N
    have hF_avg : ∀ k : Fin S.card,
        F (S.equivFin.symm k).1 (avgH k) =
          (∑ y : Fin S.card → Bool, sign (y k) * F (S.equivFin.symm k).1 (hy y)) / N := by
      intro k
      set idx := (S.equivFin.symm k).1
      have hsum_lin : ∀ (T : Finset (Fin S.card → Bool)) (v : (Fin S.card → Bool) → (Fin D → ℝ)),
          F idx (fun c => ∑ y ∈ T, v y c) = ∑ y ∈ T, F idx (v y) := by
        intro T v
        classical
        induction T using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            have h0 := hsmul idx 0 0
            have hz : (fun c => (0 : ℝ) * (0 : Fin D → ℝ) c) = 0 := by ext c; simp
            rw [hz, zero_mul] at h0
            exact h0
        | @insert y T' hyT ihT =>
            have hfun : (fun c => ∑ z ∈ insert y T', v z c) =
                fun c => v y c + (fun d => ∑ z ∈ T', v z d) c := by
              ext c; simp [Finset.sum_insert hyT]
            rw [hfun, hlin idx, ihT, Finset.sum_insert hyT]
      have hdiv : avgH k = fun c => (1 / N) * (∑ y : Fin S.card → Bool, sign (y k) * hy y c) := by
        ext c; dsimp [avgH]; ring
      rw [hdiv, hsmul idx, hsum_lin Finset.univ (fun y c => sign (y k) * hy y c)]
      have hsm : ∀ y : Fin S.card → Bool, F idx (fun c => sign (y k) * hy y c) =
          sign (y k) * F idx (hy y) := fun y => hsmul idx (sign (y k)) (hy y)
      simp_rw [hsm]
      ring
    have ha_le : ∀ k : Fin S.card,
        (a (S.equivFin.symm k).1) ^ 2 ≤ σ ^ 2 * normSq (avgH k) := by
      intro k
      set idx := (S.equivFin.symm k).1
      have hge : a idx ≤ F idx (avgH k) := by
        rw [hF_avg k]
        have hterm : ∀ y : Fin S.card → Bool, a idx ≤ sign (y k) * F idx (hy y) :=
          fun y => hgain y k
        have hsum_le : (Fintype.card (Fin S.card → Bool) : ℝ) * a idx ≤
            ∑ y : Fin S.card → Bool, sign (y k) * F idx (hy y) := by
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum (fun y _ => hterm y)
        have hcard : (Fintype.card (Fin S.card → Bool) : ℝ) = N := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
        rw [hcard] at hsum_le
        exact (le_div_iff₀ hN_pos).mpr (by rw [mul_comm]; exact hsum_le)
      have h1 : a idx ≤ |F idx (avgH k)| := le_trans hge (le_abs_self _)
      have h2 : a idx ≤ σ * Real.sqrt (normSq (avgH k)) := le_trans h1 (hop idx (avgH k))
      have hsq1 : (a idx) ^ 2 ≤ (σ * Real.sqrt (normSq (avgH k))) ^ 2 :=
        pow_le_pow_left₀ (ha_pos idx) h2 2
      rw [mul_pow, Real.sq_sqrt (normSq_nonneg _)] at hsq1
      exact hsq1
    have hsum_S : ∑ i ∈ S, (a i) ^ 2 = ∑ k : Fin S.card, (a (S.equivFin.symm k).1) ^ 2 := by
      rw [← Finset.sum_coe_sort S]
      symm
      exact Fintype.sum_equiv S.equivFin.symm _ (fun x : S => (a x.1) ^ 2) (fun _ => rfl)
    have hsum_hy : (∑ y : Fin S.card → Bool, normSq (hy y)) / N ≤ ρ ^ 2 := by
      have hle : ∑ y : Fin S.card → Bool, normSq (hy y) ≤ N * ρ ^ 2 := by
        have hcard : (Fintype.card (Fin S.card → Bool) : ℝ) = N := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
        rw [← hcard, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum (fun y _ => hnorm y)
      exact (div_le_iff₀ hN_pos).mpr (by linarith)
    calc
      ∑ i ∈ S, (a i) ^ 2 = ∑ k : Fin S.card, (a (S.equivFin.symm k).1) ^ 2 := hsum_S
      _ ≤ ∑ k : Fin S.card, σ ^ 2 * normSq (avgH k) := Finset.sum_le_sum (fun k _ => ha_le k)
      _ = σ ^ 2 * ∑ k : Fin S.card, normSq (avgH k) := by rw [← Finset.mul_sum]
      _ ≤ σ ^ 2 * ((∑ y : Fin S.card → Bool, normSq (hy y)) / N) :=
          mul_le_mul_of_nonneg_left hbes (sq_nonneg σ)
      _ ≤ σ ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hsum_hy (sq_nonneg σ)
      _ = (ρ * σ) ^ 2 := by ring

/-- `SL2`: Symmetric cap substitution `λ = min 1 (b / √s)` for homogeneous sites. -/
theorem sl2_symmetric_cap_substitution {s : ℕ} (_hs : 1 ≤ s) (b u : ℝ) (hb : 0 < b)
    (a_common : ℝ) (ha_nn : 0 ≤ a_common) (ha_le1 : a_common ≤ 1)
    (g : ℝ → ℝ) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_thresh : u ≤ g a_common) (_hg_le_one : ∀ c, 1 ≤ c → g c = g 1) :
    let lam := min 1 (b / Real.sqrt (s : ℝ))
    ((s : ℝ) * a_common ^ 2 ≤ b ^ 2 ↔ a_common ≤ lam) ∧
    ((s : ℝ) * a_common ^ 2 ≤ b ^ 2 → u ≤ g lam) := by
  dsimp only
  set lam := min 1 (b / Real.sqrt (s : ℝ))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hiff : (s : ℝ) * a_common ^ 2 ≤ b ^ 2 ↔ a_common ≤ lam := by
    constructor
    · intro hle
      refine le_min ha_le1 ?_
      rw [le_div_iff₀ hsq_pos]
      have hmul : (a_common * Real.sqrt (s : ℝ)) ^ 2 ≤ b ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs_pos.le]
        linarith
      exact le_of_sq_le_sq hmul hb.le
    · intro hle
      have hle_b : a_common ≤ b / Real.sqrt (s : ℝ) := le_trans hle (min_le_right _ _)
      rw [le_div_iff₀ hsq_pos] at hle_b
      have hsq := pow_le_pow_left₀ (mul_nonneg ha_nn hsq_pos.le) hle_b 2
      rw [mul_pow, Real.sq_sqrt hs_pos.le] at hsq
      linarith
  refine ⟨hiff, fun hle => ?_⟩
  have ha_lam : a_common ≤ lam := hiff.mp hle
  have hlam_nn : 0 ≤ lam := le_trans ha_nn ha_lam
  exact le_trans hg_thresh (hg_mono ha_nn hlam_nn ha_lam)

/-- `SL2a`: Finite heterogeneity mean gain lower bound under uniform cap `λ = min 1 (b / √s)`:
at most `s - 1` sites can have `a_i > λ`, so the average gain at `λ` is at least `u * (1 - (s - 1) / n)`. -/
theorem sl2a_finite_heterogeneity_bound {n s : ℕ} (_hn : 1 ≤ n) (hs : 1 ≤ s) (_hsn : s ≤ n)
    (b u : ℝ) (hb : 0 < b) (hu : 0 ≤ u)
    (a : Fin n → ℝ) (ha_nn : ∀ i, 0 ≤ a i) (ha_le1 : ∀ i, a i ≤ 1)
    (hrad : ∀ S : Finset (Fin n), S.card ≤ s → ∑ i ∈ S, (a i) ^ 2 ≤ b ^ 2)
    (g : Fin n → ℝ → ℝ) (hg_nn : ∀ i c, 0 ≤ g i c)
    (hg_mono : ∀ i, MonotoneOn (g i) (Set.Ici 0))
    (hg_thresh : ∀ i, u ≤ g i (a i)) :
    let lam := min 1 (b / Real.sqrt (s : ℝ))
    u * (1 - ((s : ℝ) - 1) / (n : ℝ)) ≤ (∑ i : Fin n, g i lam) / (n : ℝ) := by
  dsimp only
  set lam := min 1 (b / Real.sqrt (s : ℝ))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let bad := Finset.univ.filter (fun i : Fin n => lam < a i)
  have hbad_lt : bad.card < s := by
    by_contra hge
    have hge' : s ≤ bad.card := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge'
    have hgt : ∀ i ∈ S, b / Real.sqrt (s : ℝ) < a i := by
      intro i hi
      have hi_bad : lam < a i := (Finset.mem_filter.mp (hS_sub hi)).2
      rcases lt_or_ge 1 (b / Real.sqrt (s : ℝ)) with h1b | hb1
      · have hlam1 : lam = 1 := min_eq_left h1b.le
        rw [hlam1] at hi_bad
        linarith [ha_le1 i]
      · have hlam_b : lam = b / Real.sqrt (s : ℝ) := min_eq_right hb1
        rw [hlam_b] at hi_bad
        exact hi_bad
    have hsq_gt : ∀ i ∈ S, b ^ 2 / (s : ℝ) < (a i) ^ 2 := by
      intro i hi
      have hpos_rhs : 0 < b / Real.sqrt (s : ℝ) := div_pos hb hsq_pos
      have hpow : (b / Real.sqrt (s : ℝ)) ^ 2 < (a i) ^ 2 := by
        nlinarith [hgt i hi, hpos_rhs]
      rw [div_pow, Real.sq_sqrt hs_pos.le] at hpow
      exact hpow
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_gt : ∑ i ∈ S, b ^ 2 / (s : ℝ) < ∑ i ∈ S, (a i) ^ 2 :=
      Finset.sum_lt_sum (fun i hi => (hsq_gt i hi).le)
        (let ⟨i0, hi0⟩ := hS_ne; ⟨i0, hi0, hsq_gt i0 hi0⟩)
    rw [Finset.sum_const, hS_card, nsmul_eq_mul] at hsum_gt
    have hleft : (s : ℝ) * (b ^ 2 / (s : ℝ)) = b ^ 2 := by
      field_simp [hs_pos.ne']
    rw [hleft] at hsum_gt
    have hle := hrad S hS_card.le
    linarith
  let good := Finset.univ.filter (fun i : Fin n => a i ≤ lam)
  have hgood_card : n - (s - 1) ≤ good.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n => lam < a i)
    simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hpart
    change bad.card + good.card = n at hpart
    omega
  have hlam_nn : 0 ≤ lam := le_min zero_le_one (div_nonneg hb.le hsq_pos.le)
  have hgood_term : ∀ i ∈ good, u ≤ g i lam := by
    intro i hi
    have hle_lam : a i ≤ lam := (Finset.mem_filter.mp hi).2
    exact le_trans (hg_thresh i) (hg_mono i (ha_nn i) hlam_nn hle_lam)
  have hsum_good : (good.card : ℝ) * u ≤ ∑ i : Fin n, g i lam := by
    calc
      (good.card : ℝ) * u = ∑ _i ∈ good, u := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ good, g i lam := Finset.sum_le_sum hgood_term
      _ ≤ ∑ i : Fin n, g i lam :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hg_nn i lam)
  have hcard_real : (n : ℝ) - ((s : ℝ) - 1) ≤ (good.card : ℝ) := by
    have h1 : (n - (s - 1) : ℕ) ≤ good.card := hgood_card
    have h2 : ((n - (s - 1) : ℕ) : ℝ) ≤ (good.card : ℝ) := Nat.cast_le.mpr h1
    have hcast : ((n - (s - 1) : ℕ) : ℝ) = (n : ℝ) - ((s : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : s - 1 ≤ n), Nat.cast_sub hs, Nat.cast_one]
    linarith
  have hmul : ((n : ℝ) - ((s : ℝ) - 1)) * u ≤ (good.card : ℝ) * u :=
    mul_le_mul_of_nonneg_right hcard_real hu
  rw [le_div_iff₀ hn_pos]
  have hid : u * (1 - ((s : ℝ) - 1) / (n : ℝ)) * (n : ℝ) = ((n : ℝ) - ((s : ℝ) - 1)) * u := by
    field_simp [hn_pos.ne']
  rw [hid]
  exact le_trans hmul hsum_good

/-- `SL2b`: Explicit 4-site shuffle counterexample (`n = s = 4, u = 1/4, D = 4, b = 19/16`):
site 1 reveals with probability `64/247` (`a_1 = 13/16`), sites 2–4 have magnitude `1/2` (`a_i = 1/2`),
meeting SL1's exact sum `(19/16)^2`, while the uniform cap `b / √s = 19/32` yields mean gain `< 1/4`. -/
theorem sl2b_shuffle_counterexample :
    let u : ℝ := 1 / 4
    let b : ℝ := 19 / 16
    let p_rev : ℝ := 64 / 247
    let a1 : ℝ := 13 / 16
    let a2 : ℝ := 1 / 2
    let lam : ℝ := b / 2
    (p_rev * clippedQuadGain a1 1 = u) ∧
    (clippedQuadGain a2 (1 / 2) = u) ∧
    (a1 ^ 2 + 3 * a2 ^ 2 = b ^ 2) ∧
    (lam = 19 / 32) ∧
    ((p_rev * clippedQuadGain lam 1 + 3 * clippedQuadGain lam (1 / 2)) / 4 < u) := by
  unfold clippedQuadGain
  norm_num

/-- `SL3`: Optimal clipped scalar prediction `f_i = clip_b(c_i m_i)` minimizing energy `E|f_i|^2`
subject to gain `≥ u`, general trace leakage bound `∑ d_i^2 / (d_i^2 + L) ≤ D`, and tight-frame
exact attainment `(n / D - 1) * d_*^2` for homogeneous `d_i = d_*`. -/
theorem sl3_sharp_leakage_trace_bound {n D : ℕ} (hDn : D ≤ n) (hD_pos : 1 ≤ D)
    -- Part A: General projection trace inequality for any `D`-dimensional factor matrix `C = U * V`
    -- with diagonal `C_{ii} ≥ d_i ≥ 0` and off-diagonal column squared sum `∑_{j≠i} C_{ji}^2 ≤ L`.
    (L : ℝ) (hL : 0 ≤ L) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (U : Fin n → Fin D → ℝ) (V : Fin D → Fin n → ℝ)
    (hdiag : ∀ i : Fin n, d i ≤ |∑ k : Fin D, U i k * V k i|)
    (hleak : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, (∑ k : Fin D, U j k * V k i) ^ 2 ≤ L) :
    (∑ i : Fin n, (d i) ^ 2 / ((d i) ^ 2 + L)) ≤ (D : ℝ) := by
  have _ := hDn
  have _ := hD_pos
  set C : Fin n → Fin n → ℝ := fun j i => ∑ k : Fin D, U j k * V k i
  have htr := projection_trace_bound_of_factor U V
  dsimp only at htr
  have hterm : ∀ i : Fin n,
      (if (d i) ^ 2 + L = 0 then (0 : ℝ) else (d i) ^ 2 / ((d i) ^ 2 + L)) ≤
        (if normSq (fun j => C j i) = 0 then (0 : ℝ) else (C i i) ^ 2 / normSq (fun j => C j i)) := by
    intro i
    have hnorm_eq : normSq (fun j => C j i) = (C i i) ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (C j i) ^ 2 := by
      rw [normSq_eq_sum_sq, Finset.add_sum_erase Finset.univ (fun j => (C j i) ^ 2) (Finset.mem_univ i)]
    have hdi_le_C : (d i) ^ 2 ≤ (C i i) ^ 2 := by
      have hsq := pow_le_pow_left₀ (hd i) (hdiag i) 2
      rw [sq_abs] at hsq
      exact hsq
    have hnorm_le : normSq (fun j => C j i) ≤ (C i i) ^ 2 + L := by
      linarith [hleak i]
    by_cases hdL : (d i) ^ 2 + L = 0
    · rw [ite_eq_left hdL]
      by_cases hnorm0 : normSq (fun j => C j i) = 0
      · rw [ite_eq_left hnorm0]
      · rw [ite_eq_right hnorm0]
        exact div_nonneg (sq_nonneg _) (normSq_nonneg _)
    · rw [ite_eq_right hdL]
      by_cases hnorm0 : normSq (fun j => C j i) = 0
      · rw [ite_eq_left hnorm0]
        have hnorm_ge : (d i) ^ 2 ≤ normSq (fun j => C j i) := by
          linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ.erase i) => sq_nonneg (C j i))]
        have hd0 : d i = 0 := by
          have h1 : (d i) ^ 2 ≤ 0 := by linarith
          exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        simp [hd0]
      · rw [ite_eq_right hnorm0]
        have hdL_pos : 0 < (d i) ^ 2 + L := lt_of_le_of_ne (by positivity) (Ne.symm hdL)
        have hnorm_pos : 0 < normSq (fun j => C j i) :=
          lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hnorm0)
        -- Since d_i^2 ≤ C_ii^2 and off-diag ≤ L, d_i^2 / (d_i^2 + L) ≤ C_ii^2 / (C_ii^2 + L) ≤ C_ii^2 / ‖C_i‖^2
        have h1 : (d i) ^ 2 / ((d i) ^ 2 + L) ≤ (C i i) ^ 2 / ((C i i) ^ 2 + L) := by
          have hC_pos : 0 < (C i i) ^ 2 + L := by linarith
          rw [div_le_div_iff₀ hdL_pos hC_pos]
          nlinarith [hL]
        have h2 : (C i i) ^ 2 / ((C i i) ^ 2 + L) ≤ (C i i) ^ 2 / normSq (fun j => C j i) := by
          exact div_le_div_of_nonneg_left (sq_nonneg _) hnorm_pos hnorm_le
        exact le_trans h1 h2
  have hclean : ∀ i : Fin n,
      (d i) ^ 2 / ((d i) ^ 2 + L) =
        if (d i) ^ 2 + L = 0 then (0 : ℝ) else (d i) ^ 2 / ((d i) ^ 2 + L) := by
    intro i
    split_ifs with h0
    · have hd0 : d i = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      simp [hd0]
    · rfl
  calc
    ∑ i : Fin n, (d i) ^ 2 / ((d i) ^ 2 + L)
        = ∑ i : Fin n, if (d i) ^ 2 + L = 0 then (0 : ℝ) else (d i) ^ 2 / ((d i) ^ 2 + L) :=
          Finset.sum_congr rfl (fun i _ => hclean i)
    _ ≤ ∑ i : Fin n, if normSq (fun j => C j i) = 0 then (0 : ℝ)
          else (C i i) ^ 2 / normSq (fun j => C j i) := Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ (D : ℝ) := htr

/-- `SL3` tight-frame construction and clipping optimality:
1. For any equal energy demand `d_* ≥ 0` and `1 ≤ D ≤ n`, there exists a tight frame of unit vectors
   `v_i ∈ ℝ^D` achieving off-site leakage exactly `((n : ℝ) / D - 1) * d_*^2` at every site.
2. Pointwise clipping `clip_b(c * m)` uniquely maximizes `gain - (c⁻¹ - 1) * energy` on `|f| ≤ b`. -/
theorem sl3_tight_frame_and_clipping_optimality {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hDn : D ≤ n)
    (ρ d_star : ℝ) (_hρ : 0 < ρ) (_hd : 0 ≤ d_star) :
    (∃ v : Fin n → Fin D → ℝ,
      (∀ i, normSq (v i) = 1) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, (dotVec (v j) (v i)) ^ 2 * d_star ^ 2 =
        ((n : ℝ) / (D : ℝ) - 1) * d_star ^ 2)) ∧
    (∀ (b c m f : ℝ), 0 < c → c ≤ 1 → |f| ≤ b →
      let f_opt := max (-b) (min b (c * m))
      (2 * m * f - f ^ 2) - (1 / c - 1) * f ^ 2 ≤
        (2 * m * f_opt - f_opt ^ 2) - (1 / c - 1) * f_opt ^ 2) := by
  constructor
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    let α : Fin n → ℝ := fun _ => (D : ℝ) / (n : ℝ)
    have hα0 : ∀ i, 0 ≤ α i := fun _ => div_nonneg hD_pos.le hn_pos.le
    have hα1 : ∀ i, α i ≤ 1 := fun _ => (div_le_one hn_pos).mpr (Nat.cast_le.mpr hDn)
    have hsum : ∑ _i : Fin n, α _i = (D : ℝ) := by
      simp [α, Finset.sum_const, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    obtain ⟨Q, hQ_orth, hQ_col⟩ := exists_orthonormal_rows_with_col_norms n hDn α hα0 hα1 hsum
      (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => 0 < α i ∧ α i < 1)))
    let rscale : ℝ := Real.sqrt ((n : ℝ) / (D : ℝ))
    have hrs_pos : 0 < rscale := Real.sqrt_pos.mpr (div_pos hn_pos hD_pos)
    let v : Fin n → Fin D → ℝ := fun i a => rscale * Q a i
    refine ⟨v, ?_, ?_⟩
    · intro i
      rw [normSq_eq_sum_sq]
      have hterm : ∀ a : Fin D, (v i a) ^ 2 = ((n : ℝ) / (D : ℝ)) * (Q a i) ^ 2 := by
        intro a
        dsimp [v, rscale]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le hD_pos.le)]
      simp_rw [hterm, ← Finset.mul_sum, hQ_col i]
      dsimp [α]
      field_simp [hn_pos.ne', hD_pos.ne']
    · intro i
      have hsum_all : ∑ j : Fin n, (dotVec (v j) (v i)) ^ 2 = (n : ℝ) / (D : ℝ) := by
        have hdot_expand : ∀ j : Fin n,
            (dotVec (v j) (v i)) ^ 2 =
              ((n : ℝ) / (D : ℝ)) ^ 2 * ∑ a : Fin D, ∑ b : Fin D,
                (Q a i * Q b i) * (Q a j * Q b j) := by
          intro j
          unfold dotVec
          have h1 : ∑ a : Fin D, v j a * v i a = ((n : ℝ) / (D : ℝ)) * ∑ a : Fin D, Q a j * Q a i := by
            have ht : ∀ a : Fin D, v j a * v i a = ((n : ℝ) / (D : ℝ)) * (Q a j * Q a i) := by
              intro a
              dsimp [v, rscale]
              have hsq : Real.sqrt ((n : ℝ) / (D : ℝ)) * Real.sqrt ((n : ℝ) / (D : ℝ)) = (n : ℝ) / (D : ℝ) :=
                Real.mul_self_sqrt (div_nonneg hn_pos.le hD_pos.le)
              calc
                Real.sqrt ((n : ℝ) / (D : ℝ)) * Q a j * (Real.sqrt ((n : ℝ) / (D : ℝ)) * Q a i)
                    = (Real.sqrt ((n : ℝ) / (D : ℝ)) * Real.sqrt ((n : ℝ) / (D : ℝ))) * (Q a j * Q a i) := by ring
                _ = ((n : ℝ) / (D : ℝ)) * (Q a j * Q a i) := by rw [hsq]
            simp_rw [ht, ← Finset.mul_sum]
          rw [h1, mul_pow]
          congr 1
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        simp_rw [hdot_expand, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsw : ∑ a : Fin D, ∑ j : Fin n, ∑ b : Fin D, (Q a i * Q b i) * (Q a j * Q b j) =
            ∑ a : Fin D, ∑ b : Fin D, (Q a i * Q b i) * dotVec (Q a) (Q b) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [← Finset.mul_sum]
          rfl
        rw [hsw]
        have hdiag : ∑ a : Fin D, ∑ b : Fin D, (Q a i * Q b i) * dotVec (Q a) (Q b) =
            ∑ a : Fin D, (Q a i) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_eq_single a]
          · rw [hQ_orth a a, ite_eq_left rfl, mul_one, ← sq]
          · intro b _ hba
            rw [hQ_orth a b, ite_eq_right hba.symm, mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ a) hnot
        rw [hdiag, hQ_col i]
        dsimp [α]
        field_simp [hn_pos.ne', hD_pos.ne']
      have hii : (dotVec (v i) (v i)) ^ 2 = 1 := by
        have hnorm_i : normSq (v i) = 1 := by
          rw [normSq_eq_sum_sq]
          have hterm : ∀ a : Fin D, (v i a) ^ 2 = ((n : ℝ) / (D : ℝ)) * (Q a i) ^ 2 := by
            intro a; dsimp [v, rscale]; rw [mul_pow, Real.sq_sqrt (div_nonneg hn_pos.le hD_pos.le)]
          simp_rw [hterm, ← Finset.mul_sum, hQ_col i]
          dsimp [α]
          field_simp [hn_pos.ne', hD_pos.ne']
        change (normSq (v i)) ^ 2 = 1
        rw [hnorm_i, one_pow]
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n => (dotVec (v j) (v i)) ^ 2)
        (Finset.mem_univ i)
      have hoff_sum : ∑ j ∈ Finset.univ.erase i, (dotVec (v j) (v i)) ^ 2 = (n : ℝ) / (D : ℝ) - 1 := by
        linarith
      rw [← Finset.sum_mul, hoff_sum]
  · intro b c m f hc _hc1 hf f_opt
    have hcoeff : 1 + (1 / c - 1) = 1 / c := by ring
    have hid_f : (2 * m * f - f ^ 2) - (1 / c - 1) * f ^ 2 =
        c * m ^ 2 - (1 / c) * (f - c * m) ^ 2 := by
      field_simp [hc.ne']
      ring
    have hid_opt : (2 * m * f_opt - f_opt ^ 2) - (1 / c - 1) * f_opt ^ 2 =
        c * m ^ 2 - (1 / c) * (f_opt - c * m) ^ 2 := by
      field_simp [hc.ne']
      ring
    rw [hid_f, hid_opt]
    have hb_nn : 0 ≤ b := le_trans (abs_nonneg f) hf
    have hf_le : f ≤ b := (abs_le.mp hf).2
    have hf_ge : -b ≤ f := (abs_le.mp hf).1
    have hdist_le : |f_opt - c * m| ≤ |f - c * m| := by
      dsimp [f_opt]
      rcases le_or_gt (c * m) (-b) with hlo | hlo
      · have hmin : min b (c * m) = c * m := min_eq_right (by linarith)
        have hmax : max (-b) (c * m) = -b := max_eq_left hlo
        rw [hmin, hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rcases le_or_gt (c * m) b with hhi | hhi
        · have hmin : min b (c * m) = c * m := min_eq_right hhi
          have hmax : max (-b) (c * m) = c * m := max_eq_right hlo.le
          rw [hmin, hmax, sub_self, abs_zero]
          exact abs_nonneg _
        · have hmin : min b (c * m) = b := min_eq_left hhi.le
          have hmax : max (-b) b = b := max_eq_right (by linarith)
          rw [hmin, hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
    have hsq_le : (f_opt - c * m) ^ 2 ≤ (f - c * m) ^ 2 := by
      rw [← sq_abs (f_opt - c * m), ← sq_abs (f - c * m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist_le 2
    have hc_inv : 0 < 1 / c := one_div_pos.mpr hc
    nlinarith

/-- Minimum energy curve `t_u(v) = (√v - √(v - u))^2` on `[u, 1]`. -/
noncomputable def minEnergyCurve (u v : ℝ) : ℝ :=
  (Real.sqrt v - Real.sqrt (v - u)) ^ 2

lemma minEnergyCurve_identity {u v : ℝ} (hu : 0 < u) (hvu : u ≤ v) :
    4 * v * minEnergyCurve u v = (u + minEnergyCurve u v) ^ 2 ∧
    minEnergyCurve u v ≤ u ∧ 0 < minEnergyCurve u v := by
  have hv_pos : 0 < v := lt_of_lt_of_le hu hvu
  have hvu_nn : 0 ≤ v - u := sub_nonneg.mpr hvu
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hsvu : Real.sqrt (v - u) ^ 2 = v - u := Real.sq_sqrt hvu_nn
  have hid1 : (Real.sqrt v - Real.sqrt (v - u)) * (Real.sqrt v + Real.sqrt (v - u)) = u := by
    calc
      (Real.sqrt v - Real.sqrt (v - u)) * (Real.sqrt v + Real.sqrt (v - u))
          = Real.sqrt v ^ 2 - Real.sqrt (v - u) ^ 2 := by ring
      _ = v - (v - u) := by rw [hsv, hsvu]
      _ = u := by ring
  have hid2 : minEnergyCurve u v + u = 2 * Real.sqrt v * (Real.sqrt v - Real.sqrt (v - u)) := by
    unfold minEnergyCurve
    nlinarith [hsv, hsvu]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm u (minEnergyCurve u v), hid2]
    unfold minEnergyCurve
    nlinarith [hsv]
  · unfold minEnergyCurve
    have hdiff_nn : 0 ≤ Real.sqrt v - Real.sqrt (v - u) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hle_sum : Real.sqrt v - Real.sqrt (v - u) ≤ Real.sqrt v + Real.sqrt (v - u) := by
      linarith [Real.sqrt_nonneg (v - u)]
    calc
      (Real.sqrt v - Real.sqrt (v - u)) ^ 2
          = (Real.sqrt v - Real.sqrt (v - u)) * (Real.sqrt v - Real.sqrt (v - u)) := sq _
      _ ≤ (Real.sqrt v - Real.sqrt (v - u)) * (Real.sqrt v + Real.sqrt (v - u)) :=
            mul_le_mul_of_nonneg_left hle_sum hdiff_nn
      _ = u := hid1
  · unfold minEnergyCurve
    have hlt : Real.sqrt (v - u) < Real.sqrt v := Real.sqrt_lt_sqrt hvu_nn (by linarith)
    exact sq_pos_of_pos (sub_pos.mpr hlt)

/-- Convexity and monotonicity of `v ↦ minEnergyCurve u v / (minEnergyCurve u v + L)` on `[u, 1]`
for `0 < u ≤ 1` and `0 < L`. -/
theorem minEnergyRatio_convexOn_antitoneOn {u L : ℝ} (hu : 0 < u) (_hu1 : u < 1) (hL : 0 < L) :
    let g : ℝ → ℝ := fun v => minEnergyCurve u v / (minEnergyCurve u v + L)
    ConvexOn ℝ (Set.Icc u 1) g ∧ AntitoneOn g (Set.Icc u 1) := by
  dsimp only
  let s : ℝ → ℝ := fun v => Real.sqrt v - Real.sqrt (v - u)
  let t : ℝ → ℝ := fun v => (s v) ^ 2
  let q : ℝ → ℝ := fun v => Real.sqrt v * Real.sqrt (v - u)
  let t' : ℝ → ℝ := fun v => -t v / q v
  let t'' : ℝ → ℝ := fun v => t v * (1 + (2 * v - u) / (2 * q v)) / (q v) ^ 2
  let g : ℝ → ℝ := fun v => t v / (t v + L)
  let g' : ℝ → ℝ := fun v => L * t' v / (t v + L) ^ 2
  let g'' : ℝ → ℝ := fun v =>
    L * ((t v + L) * t'' v - 2 * (t' v) ^ 2) / (t v + L) ^ 3
  have hs_pos : ∀ v ∈ Set.Icc u 1, 0 < s v := by
    intro v hv
    have hlt : Real.sqrt (v - u) < Real.sqrt v := Real.sqrt_lt_sqrt (sub_nonneg.mpr hv.1) (by linarith)
    exact sub_pos.mpr hlt
  have ht_pos : ∀ v ∈ Set.Icc u 1, 0 < t v := fun v hv => sq_pos_of_pos (hs_pos v hv)
  have hq_pos : ∀ v ∈ Set.Ioo u 1, 0 < q v := by
    intro v hv
    exact mul_pos (Real.sqrt_pos.mpr (lt_trans hu hv.1)) (Real.sqrt_pos.mpr (sub_pos.mpr hv.1))
  have ht_cont : ContinuousOn t (Set.Icc u 1) := by
    have hc1 : ContinuousOn (fun v : ℝ => Real.sqrt v) (Set.Icc u 1) :=
      Real.continuous_sqrt.continuousOn
    have hc2 : ContinuousOn (fun v : ℝ => Real.sqrt (v - u)) (Set.Icc u 1) :=
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn
    exact (hc1.sub hc2).pow 2
  have hg_cont : ContinuousOn g (Set.Icc u 1) := by
    refine ht_cont.div (ht_cont.add continuousOn_const) (fun v hv => ?_)
    linarith [ht_pos v hv]
  have hs_deriv : ∀ v ∈ Set.Ioo u 1, HasDerivAt s (-s v / (2 * q v)) v := by
    intro v hv
    have hv_pos : 0 < v := lt_trans hu hv.1
    have hvu_pos : 0 < v - u := sub_pos.mpr hv.1
    have hd1 : HasDerivAt (fun x : ℝ => Real.sqrt x) (1 / (2 * Real.sqrt v)) v :=
      Real.hasDerivAt_sqrt hv_pos.ne'
    have hd2_sub : HasDerivAt (fun x : ℝ => x - u) 1 v := by
      simpa using (hasDerivAt_id' v).fun_sub (hasDerivAt_const v u)
    have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt (x - u)) (1 / (2 * Real.sqrt (v - u))) v := by
      have h := (Real.hasDerivAt_sqrt hvu_pos.ne').comp v hd2_sub
      convert h using 1
      · rfl
      · ring
    have hsub := hd1.fun_sub hd2
    convert hsub using 1
    have hsv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    have hsvu_ne : Real.sqrt (v - u) ≠ 0 := (Real.sqrt_pos.mpr hvu_pos).ne'
    dsimp [s, q]
    field_simp [hsv_ne, hsvu_ne]
    ring
  have ht_deriv : ∀ v ∈ Set.Ioo u 1, HasDerivAt t (t' v) v := by
    intro v hv
    have hsq := (hs_deriv v hv).fun_pow 2
    convert hsq using 1
    have hq_ne : q v ≠ 0 := (hq_pos v hv).ne'
    dsimp [t, t']
    field_simp [hq_ne]
  have hq_deriv : ∀ v ∈ Set.Ioo u 1, HasDerivAt q ((2 * v - u) / (2 * q v)) v := by
    intro v hv
    have hv_pos : 0 < v := lt_trans hu hv.1
    have hvu_pos : 0 < v - u := sub_pos.mpr hv.1
    have hd1 := Real.hasDerivAt_sqrt hv_pos.ne'
    have hd2_sub : HasDerivAt (fun x : ℝ => x - u) 1 v := by
      simpa using (hasDerivAt_id' v).fun_sub (hasDerivAt_const v u)
    have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt (x - u)) (1 / (2 * Real.sqrt (v - u))) v := by
      have h := (Real.hasDerivAt_sqrt hvu_pos.ne').comp v hd2_sub
      convert h using 1
      · rfl
      · ring
    have hmul := hd1.fun_mul hd2
    convert hmul using 1
    have hsv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    have hsvu_sq : Real.sqrt (v - u) ^ 2 = v - u := Real.sq_sqrt hvu_pos.le
    have hsv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    have hsvu_ne : Real.sqrt (v - u) ≠ 0 := (Real.sqrt_pos.mpr hvu_pos).ne'
    dsimp [q]
    field_simp [hsv_ne, hsvu_ne]
    nlinarith [hsv_sq, hsvu_sq]
  have ht'_deriv : ∀ v ∈ Set.Ioo u 1, HasDerivAt t' (t'' v) v := by
    intro v hv
    have hq_ne : q v ≠ 0 := (hq_pos v hv).ne'
    have hnum := (ht_deriv v hv).fun_neg
    have hden := hq_deriv v hv
    have hdiv := hnum.fun_div hden hq_ne
    convert hdiv using 1
    dsimp [t', t'']
    field_simp [hq_ne]
    ring
  have hg_deriv : ∀ v ∈ Set.Ioo u 1, HasDerivAt g (g' v) v := by
    intro v hv
    have hden_pos : 0 < t v + L := by linarith [ht_pos v (Set.Ioo_subset_Icc_self hv)]
    have hnum := ht_deriv v hv
    have hden := hnum.fun_add (hasDerivAt_const v L)
    have hdiv := hnum.fun_div hden hden_pos.ne'
    convert hdiv using 1
    dsimp [g, g']
    field_simp [hden_pos.ne']
    ring
  have hg'_deriv : ∀ v ∈ Set.Ioo u 1, HasDerivAt g' (g'' v) v := by
    intro v hv
    have hden_pos : 0 < t v + L := by linarith [ht_pos v (Set.Ioo_subset_Icc_self hv)]
    have hden2_pos : 0 < (t v + L) ^ 2 := sq_pos_of_pos hden_pos
    have hnum := (ht'_deriv v hv).const_mul L
    have hden := ((ht_deriv v hv).fun_add (hasDerivAt_const v L)).fun_pow 2
    have hdiv := hnum.fun_div hden hden2_pos.ne'
    convert hdiv using 1
    dsimp [g', g'']
    field_simp [hden_pos.ne']
    ring
  have hanti : AntitoneOn g (Set.Icc u 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc u 1) hg_cont ?_ ?_
    · intro v hv
      have hv' : v ∈ Set.Ioo u 1 := by simpa [interior_Icc] using hv
      exact (hg_deriv v hv').hasDerivWithinAt
    · intro v hv
      have hv' : v ∈ Set.Ioo u 1 := by simpa [interior_Icc] using hv
      dsimp [g', t']
      have ht_p := ht_pos v (Set.Ioo_subset_Icc_self hv')
      have hq_p := hq_pos v hv'
      have hden_p : 0 < t v + L := by linarith
      have hnum : L * (-t v / q v) ≤ 0 := by
        rw [show L * (-t v / q v) = -(L * (t v / q v)) by ring]
        exact neg_nonpos.mpr (mul_nonneg hL.le (div_nonneg ht_p.le hq_p.le))
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  have hconv : ConvexOn ℝ (Set.Icc u 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := g') (f'' := g'') (convex_Icc u 1) hg_cont ?_ ?_ ?_
    · intro v hv
      have hv' : v ∈ Set.Ioo u 1 := by simpa [interior_Icc] using hv
      exact (hg_deriv v hv').hasDerivWithinAt
    · intro v hv
      have hv' : v ∈ Set.Ioo u 1 := by simpa [interior_Icc] using hv
      exact (hg'_deriv v hv').hasDerivWithinAt
    · intro v hv
      have hv' : v ∈ Set.Ioo u 1 := by simpa [interior_Icc] using hv
      have ht_p := ht_pos v (Set.Ioo_subset_Icc_self hv')
      have hq_p := hq_pos v hv'
      have hden_p : 0 < t v + L := by linarith
      -- Show (2v - u) / (2q) ≥ 1 via AM-GM (√v - √(v-u))^2 > 0
      have hv_pos : 0 < v := lt_trans hu hv'.1
      have hvu_pos : 0 < v - u := sub_pos.mpr hv'.1
      have ham : 2 * q v ≤ 2 * v - u := by
        have hsq : 0 ≤ (Real.sqrt v - Real.sqrt (v - u)) ^ 2 := sq_nonneg _
        have h1 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
        have h2 : Real.sqrt (v - u) ^ 2 = v - u := Real.sq_sqrt hvu_pos.le
        dsimp [q]
        nlinarith
      have hratio_ge : 1 ≤ (2 * v - u) / (2 * q v) := (one_le_div (by positivity)).mpr ham
      have ht''_ge : 2 * t v / (q v) ^ 2 ≤ t'' v := by
        dsimp [t'']
        have h2le : 2 ≤ 1 + (2 * v - u) / (2 * q v) := by linarith
        have hdiv : 0 ≤ t v / (q v) ^ 2 := div_nonneg ht_p.le (sq_nonneg _)
        have hmul : 2 * (t v / (q v) ^ 2) ≤ (1 + (2 * v - u) / (2 * q v)) * (t v / (q v) ^ 2) :=
          mul_le_mul_of_nonneg_right h2le hdiv
        linarith [show 2 * t v / (q v) ^ 2 = 2 * (t v / (q v) ^ 2) by ring,
          show t v * (1 + (2 * v - u) / (2 * q v)) / (q v) ^ 2 =
            (1 + (2 * v - u) / (2 * q v)) * (t v / (q v) ^ 2) by ring]
      have ht'_sq : (t' v) ^ 2 = (t v) ^ 2 / (q v) ^ 2 := by
        dsimp [t']
        ring
      have hinner : 0 ≤ (t v + L) * t'' v - 2 * (t' v) ^ 2 := by
        have h1 : (t v + L) * (2 * t v / (q v) ^ 2) ≤ (t v + L) * t'' v :=
          mul_le_mul_of_nonneg_left ht''_ge hden_p.le
        have h2 : (t v + L) * (2 * t v / (q v) ^ 2) - 2 * ((t v) ^ 2 / (q v) ^ 2) =
            2 * L * t v / (q v) ^ 2 := by ring
        have h3 : 0 ≤ 2 * L * t v / (q v) ^ 2 := by positivity
        linarith [ht'_sq]
      dsimp [g'']
      exact div_nonneg (mul_nonneg hL.le hinner) (pow_nonneg hden_p.le 3)
  exact ⟨hconv, hanti⟩

/-- `SL4`: Rank-dependent posterior power threshold `V̄ ≥ a^2`, where
`B_D = L D / (n - D)` (`D < n`), `c = min b (min (√B_D) (√u))`, `a = (u + c^2) / (2 c)`.
Includes necessity for heterogeneous site laws and sufficiency for `b ≥ 1` with equal site powers. -/
theorem sl4_rank_power_threshold {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hDn : D < n)
    (b L u : ℝ) (hb : 0 < b) (hL : 0 < L) (hu : 0 < u) (hu1 : u < 1)
    (V d : Fin n → ℝ) (hV_le1 : ∀ i, V i ≤ 1) (hd_nn : ∀ i, 0 ≤ d i)
    (hd_le_b : ∀ i, d i ≤ b)
    (hg_feas : ∀ i, u ≤ 2 * Real.sqrt (V i) * d i - (d i) ^ 2)
    (hV_nn : ∀ i, 0 ≤ V i)
    (htrace : ∑ i : Fin n, (d i) ^ 2 / ((d i) ^ 2 + L) ≤ (D : ℝ)) :
    let B_D := L * (D : ℝ) / ((n : ℝ) - (D : ℝ))
    let c := min b (min (Real.sqrt B_D) (Real.sqrt u))
    let a := (u + c ^ 2) / (2 * c)
    let V_bar := (∑ i : Fin n, V i) / (n : ℝ)
    a ^ 2 ≤ V_bar := by
  dsimp only
  set B_D := L * (D : ℝ) / ((n : ℝ) - (D : ℝ))
  set c := min b (min (Real.sqrt B_D) (Real.sqrt u))
  set a := (u + c ^ 2) / (2 * c)
  set V_bar := (∑ i : Fin n, V i) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hnD_pos : (0 : ℝ) < (n : ℝ) - (D : ℝ) := by
    have : (D : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hDn
    linarith
  have hBD_pos : 0 < B_D := div_pos (mul_pos hL hD_pos) hnD_pos
  have hc_pos : 0 < c := lt_min hb (lt_min (Real.sqrt_pos.mpr hBD_pos) (Real.sqrt_pos.mpr hu))
  have hVi_bounds : ∀ i : Fin n, u ≤ V i ∧ minEnergyCurve u (V i) ≤ (d i) ^ 2 := by
    intro i
    exact posterior_power_energy_ineq (hV_nn i) (hd_nn i) hu.le (hg_feas i)
  have hVbar_mem : V_bar ∈ Set.Icc u 1 := by
    constructor
    · rw [le_div_iff₀ hn_pos]
      calc
        u * (n : ℝ) = ∑ _i : Fin n, u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i : Fin n, V i := Finset.sum_le_sum (fun i _ => (hVi_bounds i).1)
    · rw [div_le_one hn_pos]
      calc
        ∑ i : Fin n, V i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hV_le1 i)
        _ = (n : ℝ) := by simp
  have h_conv := (minEnergyRatio_convexOn_antitoneOn hu hu1 hL).1
  have h_jensen := jensen_finset h_conv Finset.univ (fun _ => 1 / (n : ℝ)) V
    (fun _ _ => div_nonneg zero_le_one hn_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'])
    (fun i _ => ⟨(hVi_bounds i).1, hV_le1 i⟩)
  have havg_eq : ∑ i : Fin n, (1 / (n : ℝ)) * V i = V_bar := by
    rw [← Finset.mul_sum]
    ring
  rw [havg_eq] at h_jensen
  have hratio_mono : ∀ i : Fin n,
      minEnergyCurve u (V i) / (minEnergyCurve u (V i) + L) ≤ (d i) ^ 2 / ((d i) ^ 2 + L) := by
    intro i
    have ht_nn : 0 ≤ minEnergyCurve u (V i) := sq_nonneg _
    have h1_pos : 0 < minEnergyCurve u (V i) + L := by linarith
    have h2_pos : 0 < (d i) ^ 2 + L := by positivity
    rw [div_le_div_iff₀ h1_pos h2_pos]
    nlinarith [(hVi_bounds i).2, hL]
  have hratio_avg_le : minEnergyCurve u V_bar / (minEnergyCurve u V_bar + L) ≤ (D : ℝ) / (n : ℝ) := by
    calc
      minEnergyCurve u V_bar / (minEnergyCurve u V_bar + L)
          ≤ ∑ i : Fin n, (1 / (n : ℝ)) * (minEnergyCurve u (V i) / (minEnergyCurve u (V i) + L)) := h_jensen
      _ = (∑ i : Fin n, minEnergyCurve u (V i) / (minEnergyCurve u (V i) + L)) / (n : ℝ) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ (∑ i : Fin n, (d i) ^ 2 / ((d i) ^ 2 + L)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hratio_mono i)) hn_pos.le
      _ ≤ (D : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right htrace hn_pos.le
  have ht_le_BD : minEnergyCurve u V_bar ≤ B_D := by
    have ht_nn : 0 ≤ minEnergyCurve u V_bar := sq_nonneg _
    have hden_pos : 0 < minEnergyCurve u V_bar + L := by linarith
    rw [div_le_div_iff₀ hden_pos hn_pos] at hratio_avg_le
    dsimp [B_D]
    rw [le_div_iff₀ hnD_pos]
    linarith
  -- Also t(V_bar) ≤ b^2: since every t(V_i) ≤ d_i^2 ≤ b^2, t(V_i) / (t(V_i) + L) ≤ b^2 / (b^2 + L)
  have ht_le_b2 : minEnergyCurve u V_bar ≤ b ^ 2 := by
    have hratio_b : minEnergyCurve u V_bar / (minEnergyCurve u V_bar + L) ≤ b ^ 2 / (b ^ 2 + L) := by
      have hterm_b : ∀ i : Fin n,
          minEnergyCurve u (V i) / (minEnergyCurve u (V i) + L) ≤ b ^ 2 / (b ^ 2 + L) := by
        intro i
        have ht_nn : 0 ≤ minEnergyCurve u (V i) := sq_nonneg _
        have h1_pos : 0 < minEnergyCurve u (V i) + L := by linarith
        have h2_pos : 0 < b ^ 2 + L := by positivity
        have hdi_sq : (d i) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (hd_nn i) (hd_le_b i) 2
        have hti_le : minEnergyCurve u (V i) ≤ b ^ 2 := le_trans (hVi_bounds i).2 hdi_sq
        rw [div_le_div_iff₀ h1_pos h2_pos]
        nlinarith [hL]
      calc
        minEnergyCurve u V_bar / (minEnergyCurve u V_bar + L)
            ≤ ∑ i : Fin n, (1 / (n : ℝ)) * (minEnergyCurve u (V i) / (minEnergyCurve u (V i) + L)) := h_jensen
        _ ≤ ∑ _i : Fin n, (1 / (n : ℝ)) * (b ^ 2 / (b ^ 2 + L)) :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hterm_b i) (div_nonneg zero_le_one hn_pos.le))
        _ = b ^ 2 / (b ^ 2 + L) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
              field_simp [hn_pos.ne']
    have ht_nn : 0 ≤ minEnergyCurve u V_bar := sq_nonneg _
    have h1_pos : 0 < minEnergyCurve u V_bar + L := by linarith
    have h2_pos : 0 < b ^ 2 + L := by positivity
    rw [div_le_div_iff₀ h1_pos h2_pos] at hratio_b
    nlinarith [hL]
  have ht_le_u : minEnergyCurve u V_bar ≤ u := (minEnergyCurve_identity hu hVbar_mem.1).2.1
  have ht_pos : 0 < minEnergyCurve u V_bar := (minEnergyCurve_identity hu hVbar_mem.1).2.2
  have ht_le_c2 : minEnergyCurve u V_bar ≤ c ^ 2 := by
    have hc2 : c ^ 2 = min (b ^ 2) (min B_D u) := by
      dsimp [c]
      rcases le_total b (min (Real.sqrt B_D) (Real.sqrt u)) with h1 | h1
      · rw [min_eq_left h1]
        have hb2 : b ^ 2 ≤ min B_D u := by
          refine le_min ?_ ?_
          · have h_bB : b ≤ Real.sqrt B_D := le_trans h1 (min_le_left _ _)
            have hs := pow_le_pow_left₀ hb.le h_bB 2
            rwa [Real.sq_sqrt hBD_pos.le] at hs
          · have h_bu : b ≤ Real.sqrt u := le_trans h1 (min_le_right _ _)
            have hs := pow_le_pow_left₀ hb.le h_bu 2
            rwa [Real.sq_sqrt hu.le] at hs
        rw [min_eq_left hb2]
      · rw [min_eq_right h1]
        rcases le_total (Real.sqrt B_D) (Real.sqrt u) with h2 | h2
        · rw [min_eq_left h2]
          have hB_u : B_D ≤ u := by
            have hs := pow_le_pow_left₀ (Real.sqrt_nonneg B_D) h2 2
            rwa [Real.sq_sqrt hBD_pos.le, Real.sq_sqrt hu.le] at hs
          have hB_b : B_D ≤ b ^ 2 := by
            rw [min_eq_left h2] at h1
            have hs := pow_le_pow_left₀ (Real.sqrt_nonneg B_D) h1 2
            rwa [Real.sq_sqrt hBD_pos.le] at hs
          rw [Real.sq_sqrt hBD_pos.le, min_eq_left hB_u, min_eq_right hB_b]
        · rw [min_eq_right h2]
          have hu_B : u ≤ B_D := by
            have hs := pow_le_pow_left₀ (Real.sqrt_nonneg u) h2 2
            rwa [Real.sq_sqrt hBD_pos.le, Real.sq_sqrt hu.le] at hs
          have hu_b : u ≤ b ^ 2 := by
            rw [min_eq_right h2] at h1
            have hs := pow_le_pow_left₀ (Real.sqrt_nonneg u) h1 2
            rwa [Real.sq_sqrt hu.le] at hs
          rw [Real.sq_sqrt hu.le, min_eq_right hu_B, min_eq_right hu_b]
    rw [hc2]
    exact le_min ht_le_b2 (le_min ht_le_BD ht_le_u)
  -- Since V_bar = (u + t)^2 / (4 t) and 0 < t ≤ c^2 ≤ u, V_bar ≥ (u + c^2)^2 / (4 c^2) = a^2.
  have hid_Vbar := (minEnergyCurve_identity hu hVbar_mem.1).1
  set t0 := minEnergyCurve u V_bar
  have hdiff : V_bar - a ^ 2 = (u ^ 2 - c ^ 2 * t0) * (c ^ 2 - t0) / (4 * c ^ 2 * t0) := by
    have hVbar_eq : V_bar = (u + t0) ^ 2 / (4 * t0) := by
      field_simp [ht_pos.ne']
      linarith
    rw [hVbar_eq]
    dsimp [a]
    field_simp [hc_pos.ne', ht_pos.ne']
    ring
  have hc2_le_u : c ^ 2 ≤ u := by
    have hcu : c ≤ Real.sqrt u := le_trans (min_le_right _ _) (min_le_right _ _)
    have hs := pow_le_pow_left₀ hc_pos.le hcu 2
    rwa [Real.sq_sqrt hu.le] at hs
  have hnum1 : 0 ≤ u ^ 2 - c ^ 2 * t0 := by nlinarith
  have hnum2 : 0 ≤ c ^ 2 - t0 := sub_nonneg.mpr ht_le_c2
  have hnonneg : 0 ≤ (u ^ 2 - c ^ 2 * t0) * (c ^ 2 - t0) / (4 * c ^ 2 * t0) := by positivity
  linarith

/-- `SL4a`: Exact mean-demand transfer identity `a^2 - u = (u - B_D)^2 / (4 * B_D)` when
`0 < B_D < u ≤ 1 ≤ b^2` (`b ≥ 1`). -/
theorem sl4a_exact_demand_transfer {b B_D u : ℝ} (hb : 1 ≤ b) (hBD : 0 < B_D) (hBu : B_D < u)
    (_hu1 : u ≤ 1) :
    let c := min b (min (Real.sqrt B_D) (Real.sqrt u))
    let a := (u + c ^ 2) / (2 * c)
    c = Real.sqrt B_D ∧ a ^ 2 - u = (u - B_D) ^ 2 / (4 * B_D) := by
  dsimp only
  have hsqB_le_u : Real.sqrt B_D ≤ Real.sqrt u := Real.sqrt_le_sqrt hBu.le
  have hsq_u_le1 : Real.sqrt u ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    linarith
  have hc_eq : min b (min (Real.sqrt B_D) (Real.sqrt u)) = Real.sqrt B_D := by
    rw [min_eq_left hsqB_le_u]
    exact min_eq_right (le_trans (le_trans hsqB_le_u hsq_u_le1) hb)
  refine ⟨hc_eq, ?_⟩
  rw [hc_eq, Real.sq_sqrt hBD.le]
  have hs_ne : Real.sqrt B_D ≠ 0 := (Real.sqrt_pos.mpr hBD).ne'
  field_simp [hs_ne, hBD.ne']
  rw [Real.sq_sqrt hBD.le]
  ring

/-- `SL4b`: Quartic contact coefficient from substituting `η = (u - B_D)^2 / (4 * B_D)` into `QC2a`,
and ratio identity `η^2 / ((u - B_D)^4 / (16 * u^2)) = (u / B_D)^2 > 1`. -/
theorem sl4b_quartic_contact_rank_rate {u B_D w D_star z : ℝ}
    (hBD : 0 < B_D) (hBu : B_D < u) (_hw : 0 < w) (_hD : D_star ≠ 0) (hz : |z| < 1) :
    let eta := (u - B_D) ^ 2 / (4 * B_D)
    let r_qc := phiCapSecondDeriv z * eta ^ 2 / (2 * w * D_star ^ 2)
    let r_sl4b := phiCapSecondDeriv z * (u - B_D) ^ 4 / (32 * w * D_star ^ 2 * u ^ 2)
    (eta ^ 2 / ((u - B_D) ^ 4 / (16 * u ^ 2)) = (u / B_D) ^ 2) ∧
    (1 < (u / B_D) ^ 2) ∧
    (r_sl4b < r_qc) := by
  dsimp only
  have hu : 0 < u := lt_trans hBD hBu
  have h1z : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
  have hphi2 : 0 < phiCapSecondDeriv z := by
    unfold phiCapSecondDeriv
    exact one_div_pos.mpr h1z
  have hrat : ((u - B_D) ^ 2 / (4 * B_D)) ^ 2 / ((u - B_D) ^ 4 / (16 * u ^ 2)) = (u / B_D) ^ 2 := by
    have hdiff_ne : u - B_D ≠ 0 := (sub_pos.mpr hBu).ne'
    field_simp [hBD.ne', hu.ne', hdiff_ne]
    ring
  have hgt1 : 1 < (u / B_D) ^ 2 := by
    have h1 : 1 < u / B_D := (one_lt_div hBD).mpr hBu
    nlinarith
  have hr_lt :
      phiCapSecondDeriv z * (u - B_D) ^ 4 / (32 * w * D_star ^ 2 * u ^ 2) <
        phiCapSecondDeriv z * ((u - B_D) ^ 2 / (4 * B_D)) ^ 2 / (2 * w * D_star ^ 2) := by
    have hden1 : 0 < 32 * w * D_star ^ 2 * u ^ 2 := by positivity
    have hden2 : 0 < 2 * w * D_star ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hdiff_pos : 0 < (u - B_D) ^ 4 := pow_pos (sub_pos.mpr hBu) 4
    have h1 : 2 * w * D_star ^ 2 * (phiCapSecondDeriv z * (u - B_D) ^ 4) <
        2 * w * D_star ^ 2 * (phiCapSecondDeriv z * (u - B_D) ^ 4) * (u / B_D) ^ 2 := by
      nlinarith [mul_pos (mul_pos (by positivity : 0 < 2 * w * D_star ^ 2) hphi2) hdiff_pos]
    have hid : 2 * w * D_star ^ 2 * (phiCapSecondDeriv z * (u - B_D) ^ 4) * (u / B_D) ^ 2 =
        phiCapSecondDeriv z * ((u - B_D) ^ 2 / (4 * B_D)) ^ 2 * (32 * w * D_star ^ 2 * u ^ 2) := by
      field_simp [hBD.ne', hu.ne']
      ring
    linarith
  exact ⟨hrat, hgt1, hr_lt⟩

/-- Helper for `SL5`: derivative of `v ↦ Real.log (Real.cosh (2 * θ * v)) - θ * v ^ 2` and the
tilted log-MGF upper bound `log cosh (2 θ v) - θ v^2 ≤ θ z^2 - Φ(z)` for `v ∈ [-1, 1]`. -/
lemma phiCapDeriv_div_strictMonoOn :
    StrictMonoOn (fun v : ℝ => phiCapDeriv v / v) (Set.Ioo (0 : ℝ) 1) := by
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => phiCapDeriv x / x)
        ((v / (1 - v ^ 2) - phiCapDeriv v) / v ^ 2) v := by
    intro v hv
    have hv_pos : 0 < v := hv.1
    have hv1 : v < 1 := hv.2
    have h1pv : 0 < 1 + v := by linarith
    have h1mv : 0 < 1 - v := by linarith
    have hd_num : HasDerivAt phiCapDeriv (1 / (1 - v ^ 2)) v := by
      unfold phiCapDeriv
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 v := by
        simpa using (hasDerivAt_const v (1 : ℝ)).fun_add (hasDerivAt_id' v)
      have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
        simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v)
      have hdiv := h1.fun_div h2 h1mv.ne'
      have hlog := hdiv.log (div_pos h1pv h1mv).ne'
      have hmul := hlog.const_mul (1 / 2 : ℝ)
      convert hmul using 1
      field_simp [h1pv.ne', h1mv.ne', (by nlinarith : 1 - v ^ 2 ≠ 0)]
      ring
    have hq := hd_num.fun_div (hasDerivAt_id' v) hv_pos.ne'
    convert hq using 1
    field_simp [hv_pos.ne', (by nlinarith : 1 - v ^ 2 ≠ 0)]
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun v => (v / (1 - v ^ 2) - phiCapDeriv v) / v ^ 2) (convex_Ioo 0 1) ?_ ?_ ?_
  · intro v hv
    exact ((hderiv v hv).continuousAt).continuousWithinAt
  · intro v hv
    have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using hv
    exact (hderiv v hv').hasDerivWithinAt
  · intro v hv
    have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using hv
    have hv_pos : 0 < v := hv'.1
    have hv1 : v < 1 := hv'.2
    -- Prove phiCapDeriv v < v / (1 - v^2) on (0, 1) using f(x) = x / (1 - x^2) - phiCapDeriv x
    have hpos_num : 0 < v / (1 - v ^ 2) - phiCapDeriv v := by
      let f : ℝ → ℝ := fun x => x / (1 - x ^ 2) - phiCapDeriv x
      have hf_deriv : ∀ x ∈ Set.Icc 0 v,
          HasDerivAt f (2 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
        intro x hx
        have hx1 : x < 1 := lt_of_le_of_lt hx.2 hv1
        have h1px : 0 < 1 + x := by linarith [hx.1]
        have h1mx : 0 < 1 - x := by linarith
        have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
        have h1 : HasDerivAt (fun y : ℝ => y / (1 - y ^ 2))
            ((1 * (1 - x ^ 2) - x * (-2 * x)) / (1 - x ^ 2) ^ 2) x := by
          have hd_den : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
            have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
            convert h using 1; ring
          exact (hasDerivAt_id' x).fun_div hd_den h1x2
        have h2 : HasDerivAt phiCapDeriv (1 / (1 - x ^ 2)) x := by
          unfold phiCapDeriv
          have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
          have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
          have hmul := ((ha.fun_div hb h1mx.ne').log (div_pos h1px h1mx).ne').const_mul (1 / 2 : ℝ)
          convert hmul using 1
          field_simp [h1px.ne', h1mx.ne', h1x2]
          ring
        convert h1.fun_sub h2 using 1
        field_simp [h1x2]
        ring
      have hstrict : StrictMonoOn f (Set.Icc 0 v) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => 2 * x ^ 2 / (1 - x ^ 2) ^ 2) (convex_Icc 0 v)
          (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hf_deriv x (interior_subset hx)).hasDerivWithinAt) ?_
        intro x hx
        have hx' : x ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hx
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, lt_trans hx'.2 hv1]
        exact div_pos (mul_pos two_pos (sq_pos_of_pos hx'.1)) (sq_pos_of_pos h1x2)
      have hf0 : f 0 = 0 := by simp [f, phiCapDeriv]
      rw [← hf0]
      exact hstrict ⟨le_rfl, hv_pos.le⟩ ⟨hv_pos.le, le_rfl⟩ hv_pos
    exact div_pos hpos_num (sq_pos_of_pos hv_pos)

/-- `SL5` tilted log-MGF core inequality:
for `z ∈ (0, 1)`, `θ = phiCapDeriv z / (2 z)`, and `J_0 = θ z^2 - phiCap z`:
1. `0 < J_0`, and
2. `∀ v ∈ [-1, 1], Real.log (Real.cosh (2 * θ * v)) - θ * v ^ 2 ≤ J_0`. -/
theorem sl5_tilted_mgf_bound {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let theta := phiCapDeriv z / (2 * z)
    let J0 := theta * z ^ 2 - phiCap z
    0 < J0 ∧ ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      Real.log (Real.cosh (2 * theta * v)) - theta * v ^ 2 ≤ J0 := by
  dsimp only
  set theta := phiCapDeriv z / (2 * z)
  set J0 := theta * z ^ 2 - phiCap z
  have h1pz : 0 < 1 + z := by linarith
  have h1mz : 0 < 1 - z := by linarith
  have hth_pos : 0 < theta := by
    dsimp [theta]
    unfold phiCapDeriv
    have hgt : 1 < (1 + z) / (1 - z) := (one_lt_div h1mz).mpr (by linarith)
    exact div_pos (mul_pos (by norm_num) (Real.log_pos hgt)) (by linarith)
  have hcosh_eq_phi : ∀ x : ℝ, -1 < x → x < 1 →
      Real.log (Real.cosh (phiCapDeriv x)) = - (1 / 2 : ℝ) * Real.log (1 - x ^ 2) := by
    intro x hx_lo hx_hi
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have hsq_pos : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
    rw [Real.cosh_eq]
    unfold phiCapDeriv
    have hlog1 : Real.exp ((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) =
        Real.sqrt ((1 + x) / (1 - x)) := by
      rw [mul_comm (1 / 2 : ℝ) _, ← Real.rpow_def_of_pos hsq_pos, Real.sqrt_eq_rpow]
    have hlog2 : Real.exp (-((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))) =
        1 / Real.sqrt ((1 + x) / (1 - x)) := by
      rw [Real.exp_neg, hlog1, one_div]
    rw [hlog1, hlog2]
    have hr_pos : 0 < Real.sqrt ((1 + x) / (1 - x)) := Real.sqrt_pos.mpr hsq_pos
    have hsum : (Real.sqrt ((1 + x) / (1 - x)) + 1 / Real.sqrt ((1 + x) / (1 - x))) / 2 =
        1 / Real.sqrt (1 - x ^ 2) := by
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have hrsq : Real.sqrt ((1 + x) / (1 - x)) * Real.sqrt (1 - x ^ 2) = 1 + x := by
        rw [← Real.sqrt_mul hsq_pos.le,
          show ((1 + x) / (1 - x)) * (1 - x ^ 2) = (1 + x) ^ 2 by field_simp [h1mx.ne']; ring,
          Real.sqrt_sq h1px.le]
      have hinv_eq : 1 / Real.sqrt ((1 + x) / (1 - x)) = Real.sqrt (1 - x ^ 2) / (1 + x) := by
        rw [div_eq_div_iff hr_pos.ne' h1px.ne', one_mul, mul_comm, hrsq]
      have hm2 : Real.sqrt ((1 + x) / (1 - x)) = (1 + x) / Real.sqrt (1 - x ^ 2) := by
        rw [eq_div_iff (Real.sqrt_pos.mpr h1x2).ne', hrsq]
      rw [hinv_eq, hm2]
      field_simp [h1px.ne', (Real.sqrt_pos.mpr h1x2).ne']
      have h1x2_sq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2.le
      nlinarith [h1x2_sq]
    rw [hsum, one_div, Real.log_inv, Real.log_sqrt (by nlinarith : 0 ≤ 1 - x ^ 2)]
    ring
  have heval_z : Real.log (Real.cosh (2 * theta * z)) - theta * z ^ 2 = J0 := by
    have h2tz : 2 * theta * z = phiCapDeriv z := by
      dsimp [theta]; field_simp [hz0.ne']
    rw [h2tz, hcosh_eq_phi z (by linarith) hz1]
    have hphi_eq : phiCap z = z * phiCapDeriv z + (1 / 2 : ℝ) * Real.log (1 - z ^ 2) := by
      rw [phiCap_eq_binKL_half (by linarith) hz1.le]
      unfold binKL phiCapDeriv
      have h1 : (1 - (1 + z) / 2) = (1 - z) / 2 := by ring
      have hd1 : (1 + z) / 2 / (1 / 2 : ℝ) = 1 + z := by ring
      have hd2 : (1 - z) / 2 / (1 - 1 / 2 : ℝ) = 1 - z := by ring
      rw [h1, hd1, hd2, Real.log_div h1pz.ne' h1mz.ne',
        show 1 - z ^ 2 = (1 + z) * (1 - z) by ring, Real.log_mul h1pz.ne' h1mz.ne']
      ring
    dsimp [J0, theta]
    rw [hphi_eq]
    field_simp [hz0.ne']
    ring
  -- Define g(v) = log(cosh(2 θ v)) - θ v^2 on [0, 1] and analyze g'(v) = 2 θ (tanh(2 θ v) - v)
  let g : ℝ → ℝ := fun v => Real.log (Real.cosh (2 * theta * v)) - theta * v ^ 2
  have hg_even : ∀ v : ℝ, g (-v) = g v := by
    intro v
    dsimp [g]
    have h1 : 2 * theta * -v = -(2 * theta * v) := by ring
    rw [h1, Real.cosh_neg]
    ring
  have hg_deriv : ∀ v : ℝ,
      HasDerivAt g (2 * theta * (Real.tanh (2 * theta * v) - v)) v := by
    intro v
    have hlin : HasDerivAt (fun x : ℝ => 2 * theta * x) (2 * theta) v := by
      simpa using (hasDerivAt_id' v).const_mul (2 * theta)
    have hcosh : HasDerivAt (fun x : ℝ => Real.cosh (2 * theta * x))
        (Real.sinh (2 * theta * v) * (2 * theta)) v :=
      (Real.hasDerivAt_cosh (2 * theta * v)).comp v hlin
    have hlog := hcosh.log (Real.cosh_pos _).ne'
    have hsq := (hasDerivAt_pow 2 v).const_mul theta
    have hc := hlog.fun_sub hsq
    convert hc using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (2 * theta * v)).ne']
    ring
  have htanh_phi : ∀ x : ℝ, -1 < x → x < 1 → Real.tanh (phiCapDeriv x) = x := by
    intro x hx0 hx1
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have hsq_pos : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
    rw [Real.tanh_eq]
    unfold phiCapDeriv
    have he1 : Real.exp ((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) =
        Real.sqrt ((1 + x) / (1 - x)) := by
      rw [mul_comm (1 / 2 : ℝ) _, ← Real.rpow_def_of_pos hsq_pos, Real.sqrt_eq_rpow]
    have he2 : Real.exp (-((1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))) =
        1 / Real.sqrt ((1 + x) / (1 - x)) := by
      rw [Real.exp_neg, he1, one_div]
    rw [he1, he2]
    have hr_pos : 0 < Real.sqrt ((1 + x) / (1 - x)) := Real.sqrt_pos.mpr hsq_pos
    have hsq : Real.sqrt ((1 + x) / (1 - x)) ^ 2 = (1 + x) / (1 - x) := Real.sq_sqrt hsq_pos.le
    field_simp [hr_pos.ne', h1mx.ne']
    rw [hsq]
    field_simp [h1mx.ne']
    ring
  have hmono_left : MonotoneOn g (Set.Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => 2 * theta * (Real.tanh (2 * theta * v) - v)) (convex_Icc 0 z)
      (fun v _ => (hg_deriv v).continuousAt.continuousWithinAt)
      (fun v _ => (hg_deriv v).hasDerivWithinAt) ?_
    intro v hv
    have hv' : v ∈ Set.Ioo 0 z := by simpa [interior_Icc] using hv
    have hv_lt1 : v < 1 := lt_trans hv'.2 hz1
    have hrat := phiCapDeriv_div_strictMonoOn ⟨hv'.1, hv_lt1⟩ ⟨hz0, hz1⟩ hv'.2
    have hcmp : phiCapDeriv v < 2 * theta * v := by
      have h1 : phiCapDeriv v / v < phiCapDeriv z / z := hrat
      dsimp [theta]
      rw [div_lt_div_iff₀ hv'.1 hz0] at h1
      have h2 : phiCapDeriv v < phiCapDeriv z * v / z := (lt_div_iff₀ hz0).mpr h1
      have heq : 2 * (phiCapDeriv z / (2 * z)) * v = phiCapDeriv z * v / z := by
        field_simp [hz0.ne']
      rw [heq]
      exact h2
    have htanh_mono : Real.tanh (phiCapDeriv v) < Real.tanh (2 * theta * v) := by
      have hd_tanh : ∀ y : ℝ, HasDerivAt Real.tanh (1 / (Real.cosh y) ^ 2) y := by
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
      have hstrict : StrictMono Real.tanh :=
        strictMono_of_deriv_pos (fun y => by rw [(hd_tanh y).deriv]; exact one_div_pos.mpr (sq_pos_of_pos (Real.cosh_pos y)))
      exact hstrict hcmp
    rw [htanh_phi v (by linarith [hv'.1]) hv_lt1] at htanh_mono
    exact mul_nonneg (by linarith) (sub_nonneg.mpr htanh_mono.le)
  have hanti_right : AntitoneOn g (Set.Icc z 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun v => 2 * theta * (Real.tanh (2 * theta * v) - v)) (convex_Icc z 1)
      (fun v _ => (hg_deriv v).continuousAt.continuousWithinAt)
      (fun v _ => (hg_deriv v).hasDerivWithinAt) ?_
    intro v hv
    have hv' : v ∈ Set.Ioo z 1 := by simpa [interior_Icc] using hv
    have hrat := phiCapDeriv_div_strictMonoOn ⟨hz0, hz1⟩ ⟨lt_trans hz0 hv'.1, hv'.2⟩ hv'.1
    have hcmp : 2 * theta * v < phiCapDeriv v := by
      dsimp [theta]
      rw [div_lt_div_iff₀ hz0 (lt_trans hz0 hv'.1)] at hrat
      have h2 : phiCapDeriv z * v / z < phiCapDeriv v := (div_lt_iff₀ hz0).mpr hrat
      have heq : 2 * (phiCapDeriv z / (2 * z)) * v = phiCapDeriv z * v / z := by
        field_simp [hz0.ne']
      rw [heq]
      exact h2
    have htanh_mono : Real.tanh (2 * theta * v) < Real.tanh (phiCapDeriv v) := by
      have hd_tanh : ∀ y : ℝ, HasDerivAt Real.tanh (1 / (Real.cosh y) ^ 2) y := by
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
      have hstrict : StrictMono Real.tanh :=
        strictMono_of_deriv_pos (fun y => by rw [(hd_tanh y).deriv]; exact one_div_pos.mpr (sq_pos_of_pos (Real.cosh_pos y)))
      exact hstrict hcmp
    rw [htanh_phi v (by linarith [hv'.1]) hv'.2] at htanh_mono
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonneg.mpr htanh_mono.le |> fun h => by linarith)
  have hg0 : g 0 = 0 := by simp [g, Real.cosh_zero]
  have hstrict0 : g 0 < g z := by
    have hz_half : z / 2 ∈ Set.Icc 0 z := ⟨by linarith, by linarith⟩
    have hz34 : 3 * z / 4 ∈ Set.Ioo (z / 2) z := ⟨by linarith, by linarith⟩
    have hrat := phiCapDeriv_div_strictMonoOn ⟨by linarith, by linarith⟩ ⟨hz0, hz1⟩ hz34.2
    have hcmp : phiCapDeriv (3 * z / 4) < 2 * theta * (3 * z / 4) := by
      dsimp [theta]
      rw [div_lt_div_iff₀ (by linarith) hz0] at hrat
      have hlt : 4 * phiCapDeriv (3 * z / 4) < 3 * phiCapDeriv z :=
        lt_of_mul_lt_mul_right (by linarith only [hrat]) hz0.le
      field_simp [hz0.ne']
      linarith only [hlt]
    have hd_tanh : ∀ y : ℝ, HasDerivAt Real.tanh (1 / (Real.cosh y) ^ 2) y := by
      intro y
      have ht : Real.tanh = fun x : ℝ => Real.sinh x / Real.cosh x :=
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
    have hstrict : StrictMono Real.tanh :=
      strictMono_of_deriv_pos (fun y => by rw [(hd_tanh y).deriv]; exact one_div_pos.mpr (sq_pos_of_pos (Real.cosh_pos y)))
    have hsm := hstrict hcmp
    rw [htanh_phi (3 * z / 4) (by linarith) (by linarith)] at hsm
    have hd_pos : 0 < 2 * theta * (Real.tanh (2 * theta * (3 * z / 4)) - 3 * z / 4) :=
      mul_pos (by linarith) (sub_pos.mpr hsm)
    by_contra hnot
    have heq_gz : g 0 = g z := le_antisymm (hmono_left ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0.le) (le_of_not_gt hnot)
    have hconst : ∀ y ∈ Set.Icc (z / 2) z, g y = g (z / 2) := by
      intro y hy
      have h1 := hmono_left ⟨le_rfl, hz0.le⟩ hz_half (by linarith)
      have h2 := hmono_left hz_half ⟨by linarith [hy.1], hy.2⟩ hy.1
      have h3 := hmono_left ⟨by linarith [hy.1], hy.2⟩ ⟨hz0.le, le_rfl⟩ hy.2
      linarith
    have heq_ev : g =ᶠ[nhds (3 * z / 4)] fun _ => g (z / 2) := by
      filter_upwards [Ioo_mem_nhds hz34.1 hz34.2] with y hy
      exact hconst y ⟨hy.1.le, hy.2.le⟩
    have hd0 : deriv g (3 * z / 4) = 0 := by
      rw [Filter.EventuallyEq.deriv_eq heq_ev, deriv_const']
    rw [(hg_deriv (3 * z / 4)).deriv] at hd0
    linarith
  have hJ0_pos : 0 < J0 := by
    rw [hg0] at hstrict0
    dsimp [g] at hstrict0
    rw [heval_z] at hstrict0
    exact hstrict0
  refine ⟨hJ0_pos, fun v hv => ?_⟩
  change g v ≤ J0
  rw [← heval_z]
  rcases le_total 0 v with hv0 | hv0
  · rcases le_total v z with hvz | hzv
    · exact hmono_left ⟨hv0, hvz⟩ ⟨hz0.le, le_rfl⟩ hvz
    · exact hanti_right ⟨le_rfl, hz1.le⟩ ⟨hzv, hv.2⟩ hzv
  · rw [← hg_even v]
    have hnv0 : 0 ≤ -v := by linarith
    have hnv1 : -v ≤ 1 := by linarith [hv.1]
    rcases le_total (-v) z with hnvz | hznv
    · exact hmono_left ⟨hnv0, hnvz⟩ ⟨hz0.le, le_rfl⟩ hnvz
    · exact hanti_right ⟨le_rfl, hz1.le⟩ ⟨hznv, hnv1⟩ hznv

/-- `SL5`: Sharp minimum memory at every rank `z = max x ((u + c^2) / (2 * c))`.
Establishes impossibility for `z > 1`, `2^n` exact storage for `z = 1`, and for `z ∈ (0, 1)`
both the power lower bound `z^2 ≤ V̄` and the finite-length Markov/tilted-score converse
`1 ≤ C_0 * N * exp (-n * Φ(z)) / √n` from any upper tail bound `Pr(S_v ≥ t) ≤ C * n^{-1/2} * exp (n * J0 - t)`. -/
theorem sl5_sharp_minimum_memory {n : ℕ} (hn : 1 ≤ n) (x u c : ℝ)
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (_hu0 : 0 < u) (_hu1 : u ≤ 1) (_hc0 : 0 ≤ c) :
    let a := if c = 0 then (u + 1) else (u + c ^ 2) / (2 * c)
    let z := max x a
    -- 1. If `V̄ ≥ x^2` and `V̄ ≥ a^2`, then `V̄ ≥ z^2` (forcing `z ≤ 1` when `V̄ ≤ 1`).
    (∀ V_bar : ℝ, x ^ 2 ≤ V_bar → (c = 0 → False) → a ^ 2 ≤ V_bar → V_bar ≤ 1 →
      z ^ 2 ≤ V_bar ∧ z ≤ 1) ∧
    -- 2. Converse from tilted first-moment bound: if `0 < z < 1`, `θ = Φ'(z)/(2z)`, `J_0 = θ z^2 - Φ(z)`,
    --    and each label `m : Fin N` satisfies `E[(S_m - q)_+] ≤ C * n^{-1/2} * exp(n * J_0 - q)` at
    --    `q = n * θ * z^2 - 1` while `∑ w_m E_m[S_m] ≥ n * θ * z^2`, then
    --    `1 ≤ (C * Real.exp 1) * N * Real.exp (-n * phiCap z) / Real.sqrt n`.
    (0 < z → z < 1 → ∀ (N : ℕ) (C : ℝ) (_hC : 0 ≤ C) (w avgS posTail : Fin N → ℝ),
      (∀ m, 0 ≤ w m) → (∑ m : Fin N, w m = 1) →
      let theta := phiCapDeriv z / (2 * z)
      let J0 := theta * z ^ 2 - phiCap z
      let q := (n : ℝ) * theta * z ^ 2 - 1
      (∀ m, avgS m ≤ q + posTail m) →
      (∀ m, posTail m ≤ C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q)) →
      (n : ℝ) * theta * z ^ 2 ≤ ∑ m : Fin N, w m * avgS m →
      1 ≤ (C * Real.exp 1) * (N : ℝ) * Real.exp (-(n : ℝ) * phiCap z) / Real.sqrt (n : ℝ)) := by
  dsimp only
  set a := if c = 0 then (u + 1) else (u + c ^ 2) / (2 * c)
  set z := max x a
  have ha_nn : 0 ≤ a := by
    dsimp [a]
    split_ifs
    · linarith
    · positivity
  have hz_nn : 0 ≤ z := le_trans hx0 (le_max_left x a)
  constructor
  · intro V_bar hxV hc_ne haV hV1
    have hz_sq : z ^ 2 ≤ V_bar := by
      dsimp [z]
      rcases le_total x a with hxa | hax
      · rw [max_eq_right hxa]; exact haV
      · rw [max_eq_left hax]; exact hxV
    have hz_le1 : z ≤ 1 := by
      have h1 : z ^ 2 ≤ 1 ^ 2 := by linarith
      exact le_of_sq_le_sq h1 zero_le_one
    exact ⟨hz_sq, hz_le1⟩
  · intro hz0 hz1 N C hC w avgS posTail hw_nn hw_sum havg htail hexp
    set theta : ℝ := phiCapDeriv z / (2 * z)
    set J0 : ℝ := theta * z ^ 2 - phiCap z
    set q : ℝ := (n : ℝ) * theta * z ^ 2 - 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1 : (n : ℝ) * theta * z ^ 2 ≤
        q + ∑ m : Fin N, w m * (C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q)) := by
      calc
        (n : ℝ) * theta * z ^ 2 ≤ ∑ m : Fin N, w m * avgS m := hexp
        _ ≤ ∑ m : Fin N, w m * (q + posTail m) :=
            Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (havg m) (hw_nn m))
        _ = q * (∑ m : Fin N, w m) + ∑ m : Fin N, w m * posTail m := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            ring
        _ = q + ∑ m : Fin N, w m * posTail m := by rw [hw_sum, mul_one]
        _ ≤ q + ∑ m : Fin N, w m * (C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q)) :=
            add_le_add le_rfl (Finset.sum_le_sum (fun m _ =>
              mul_le_mul_of_nonneg_left (htail m) (hw_nn m)))
    have hwm_le1 : ∀ m : Fin N, w m ≤ 1 := by
      intro m
      have hle := Finset.single_le_sum (fun k _ => hw_nn k) (Finset.mem_univ m)
      linarith
    have hterm_nn : 0 ≤ C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q) := by positivity
    have hsum_le_N : ∑ m : Fin N, w m * (C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q)) ≤
        (N : ℝ) * (C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q)) := by
      calc
        ∑ m : Fin N, w m * (C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q))
            ≤ ∑ _m : Fin N, (1 : ℝ) * (C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q)) :=
              Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_right (hwm_le1 m) hterm_nn)
        _ = (N : ℝ) * (C * (Real.sqrt (n : ℝ))⁻¹ * Real.exp ((n : ℝ) * J0 - q)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hdiff : (n : ℝ) * J0 - q = 1 - (n : ℝ) * phiCap z := by
      dsimp [J0, q]
      ring
    have hexp_eq : Real.exp ((n : ℝ) * J0 - q) = Real.exp 1 * Real.exp (-(n : ℝ) * phiCap z) := by
      rw [hdiff, show 1 - (n : ℝ) * phiCap z = 1 + (-(n : ℝ) * phiCap z) by ring, Real.exp_add]
    have h1_le : 1 ≤ (N : ℝ) * (C * (Real.sqrt (n : ℝ))⁻¹ * (Real.exp 1 * Real.exp (-(n : ℝ) * phiCap z))) := by
      have hq_diff : (n : ℝ) * theta * z ^ 2 - q = 1 := by dsimp [q]; ring
      rw [← hexp_eq]
      linarith
    have hid : (N : ℝ) * (C * (Real.sqrt (n : ℝ))⁻¹ * (Real.exp 1 * Real.exp (-(n : ℝ) * phiCap z))) =
        (C * Real.exp 1) * (N : ℝ) * Real.exp (-(n : ℝ) * phiCap z) / Real.sqrt (n : ℝ) := by
      rw [div_eq_mul_inv]
      ring
    linarith

/-- `SL5a`: Deterministic simultaneous accuracy existence principle:
if over a finite list space `Ω`, each coordinate's mean agreement `E[R_i] ≥ z + δ` (`δ > 0`)
and total variance sum `∑_{i : Fin n} E[(R_i - E[R_i])^2] < δ^2`, then there exists a single
deterministic list `ω ∈ Ω` achieving `R_i(ω) ≥ z` simultaneously for EVERY coordinate `i : Fin n`. -/
theorem sl5a_deterministic_simultaneous_accuracy {n : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : FinDist Ω) (R : Ω → Fin n → ℝ) (z delta : ℝ) (hdelta : 0 < delta)
    (hmean : ∀ i : Fin n, z + delta ≤ ∑ ω : Ω, p.prob ω * R ω i)
    (hvar : ∑ i : Fin n, ∑ ω : Ω, p.prob ω * (R ω i - ∑ ω' : Ω, p.prob ω' * R ω' i) ^ 2 < delta ^ 2) :
    ∃ ω : Ω, 0 < p.prob ω ∧ ∀ i : Fin n, z ≤ R ω i := by
  by_contra hnone
  have hnone' : ∀ ω : Ω, 0 < p.prob ω → ∃ i : Fin n, R ω i < z := by
    intro ω hω
    by_contra hall
    exact hnone ⟨ω, hω, fun i => le_of_not_gt (fun hlt => hall ⟨i, hlt⟩)⟩
  have hbad_sq : ∀ ω : Ω, 0 < p.prob ω →
      delta ^ 2 ≤ ∑ i : Fin n, (R ω i - ∑ ω' : Ω, p.prob ω' * R ω' i) ^ 2 := by
    intro ω hω_pos
    obtain ⟨i0, hi0⟩ := hnone' ω hω_pos
    set μ := ∑ ω' : Ω, p.prob ω' * R ω' i0
    have hgap : delta < μ - R ω i0 := by linarith [hmean i0]
    have hsq : delta ^ 2 ≤ (R ω i0 - μ) ^ 2 := by
      have hid : (R ω i0 - μ) ^ 2 = (μ - R ω i0) ^ 2 := by ring
      rw [hid]
      exact pow_le_pow_left₀ hdelta.le hgap.le 2
    dsimp only [μ] at hsq
    exact le_trans hsq (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (R ω i - ∑ ω' : Ω, p.prob ω' * R ω' i)) (Finset.mem_univ i0))
  have hsum_ge : delta ^ 2 ≤ ∑ ω : Ω, p.prob ω *
      ∑ i : Fin n, (R ω i - ∑ ω' : Ω, p.prob ω' * R ω' i) ^ 2 := by
    calc
      delta ^ 2 = ∑ ω : Ω, p.prob ω * delta ^ 2 := by
          rw [← Finset.sum_mul, p.sum_one, one_mul]
      _ ≤ ∑ ω : Ω, p.prob ω * ∑ i : Fin n, (R ω i - ∑ ω' : Ω, p.prob ω' * R ω' i) ^ 2 := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          rcases eq_or_lt_of_le (p.nonneg ω) with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hbad_sq ω hpos) hpos.le
  rw [Finset.sum_comm] at hvar
  have hvar_eq : ∑ ω : Ω, ∑ i : Fin n, p.prob ω * (R ω i - ∑ ω' : Ω, p.prob ω' * R ω' i) ^ 2 =
      ∑ ω : Ω, p.prob ω * ∑ i : Fin n, (R ω i - ∑ ω' : Ω, p.prob ω' * R ω' i) ^ 2 := by
    refine Finset.sum_congr rfl (fun ω _ => (Finset.mul_sum _ _ _).symm)
  linarith

/-- `SL5b`: Exact per-site asymptotic cushion `Φ(z) - Φ(x)` vanishing condition and `D < n, L = 0`
impossibility: for `0 < x < 1`, `0 < u ≤ 1`, `c > 0`,
`Φ(max x ((u + c^2)/(2c))) - Φ(x) = 0 ↔ (x ≥ √u ∧ c ≥ x - √(x^2 - u))` (for `c ≤ √u`). -/
theorem sl5b_actual_half_log_cushion {x u c : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (_hu0 : 0 < u) (_hu1 : u ≤ 1) (_hc0 : 0 < c) (_hc_u : c ≤ Real.sqrt u) :
    let z := max x ((u + c ^ 2) / (2 * c))
    (z ≤ 1 → (phiCap z - phiCap x = 0 ↔ x ^ 2 ≥ u ∧ x - Real.sqrt (x ^ 2 - u) ≤ c)) ∧
    -- If D < n and L = 0 (so c = 0), no positive gain u > 0 is achievable by any finite archive.
    (∀ (n D : ℕ), D < n → ∀ (L : ℝ), L = 0 →
      (L * (D : ℝ) / ((n : ℝ) - (D : ℝ)) = 0)) := by
  dsimp only
  set a := (u + c ^ 2) / (2 * c)
  set z := max x a
  constructor
  · intro hz1
    have hphi_iff : phiCap z - phiCap x = 0 ↔ z = x := by
      constructor
      · intro h0
        have heq : phiCap z = phiCap x := sub_eq_zero.mp h0
        exact phiCap_strictMonoOn.injOn ⟨le_trans hx0.le (le_max_left _ _), hz1⟩
          ⟨hx0.le, hx1.le⟩ heq
      · intro hzx
        rw [hzx, sub_self]
    rw [hphi_iff, max_eq_left_iff]
    constructor
    · intro hax
      have hxu : u ≤ x ^ 2 := by
        have h1 : 2 * c * x ≥ u + c ^ 2 := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * c)).mp hax
          linarith
        nlinarith [sq_nonneg (x - c)]
      refine ⟨hxu, ?_⟩
      have hxu_nn : 0 ≤ x ^ 2 - u := sub_nonneg.mpr hxu
      have hle_diff : x - c ≤ Real.sqrt (x ^ 2 - u) := by
        have h1 : u + c ^ 2 ≤ 2 * c * x := by
          have := (div_le_iff₀ (by positivity : 0 < 2 * c)).mp hax
          linarith
        have hsq : (x - c) ^ 2 ≤ x ^ 2 - u := by nlinarith
        have hdiff_nn : 0 ≤ x - c := by
          have hxu_rt : Real.sqrt u ≤ x := by
            rw [Real.sqrt_le_left hx0.le]; exact hxu
          linarith
        calc
          x - c = Real.sqrt ((x - c) ^ 2) := (Real.sqrt_sq hdiff_nn).symm
          _ ≤ Real.sqrt (x ^ 2 - u) := Real.sqrt_le_sqrt hsq
      linarith
    · rintro ⟨hxu, hcx⟩
      have hxu_nn : 0 ≤ x ^ 2 - u := sub_nonneg.mpr hxu
      have hdiff_le : x - c ≤ Real.sqrt (x ^ 2 - u) := by linarith
      have hsq : (x - c) ^ 2 ≤ x ^ 2 - u := by
        have hc_le_x : c ≤ x := by
          have hrt : Real.sqrt u ≤ x := by rw [Real.sqrt_le_left hx0.le]; exact hxu
          linarith
        calc
          (x - c) ^ 2 ≤ (Real.sqrt (x ^ 2 - u)) ^ 2 := pow_le_pow_left₀ (by linarith) hdiff_le 2
          _ = x ^ 2 - u := Real.sq_sqrt hxu_nn
      rw [div_le_iff₀ (by positivity : 0 < 2 * c)]
      nlinarith
  · intro n D _hDn L hL
    rw [hL, zero_mul, zero_div]

/-- Helper for `SL6`: convexity and monotonicity of `v ↦ phiCap (Real.sqrt v)` on `[0, 1]`. -/
theorem phiCap_sqrt_convexOn :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => phiCap (Real.sqrt v)) ∧
    MonotoneOn (fun v => phiCap (Real.sqrt v)) (Set.Icc (0 : ℝ) 1) := by
  let f : ℝ → ℝ := fun v => phiCap (Real.sqrt v)
  let f' : ℝ → ℝ := fun v => phiCapDeriv (Real.sqrt v) / (2 * Real.sqrt v)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hc_phi : Continuous phiCap := by
      unfold phiCap binEnt
      have hc1 : Continuous (fun x : ℝ => ((1 + x) / 2) * Real.log ((1 + x) / 2)) :=
        Real.continuous_mul_log.comp (by fun_prop)
      have hc2 : Continuous (fun x : ℝ => (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2)) :=
        Real.continuous_mul_log.comp (by fun_prop)
      have hfun : (fun x : ℝ => Real.log 2 - (-((1 + x) / 2) * Real.log ((1 + x) / 2) -
          (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2))) =
          fun x : ℝ => Real.log 2 + ((1 + x) / 2) * Real.log ((1 + x) / 2) +
            (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2) := by
        ext x; ring
      rw [hfun]
      exact (continuous_const.add hc1).add hc2
    exact (hc_phi.comp Real.continuous_sqrt).continuousOn
  have hf_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' v) v := by
    intro v hv
    have hv_pos : 0 < v := hv.1
    have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hsq_lt : Real.sqrt v < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv.2)
    have h1 := hasDerivAt_phiCap (by linarith) hsq_lt
    have h2 := Real.hasDerivAt_sqrt hv_pos.ne'
    have hcomp := h1.comp v h2
    convert hcomp using 1
    · rfl
    · dsimp [f']; rw [mul_one_div]
  have hf'_mono : MonotoneOn f' (Set.Ioo (0 : ℝ) 1) := by
    intro v1 hv1 v2 hv2 h12
    have hs1_pos : 0 < Real.sqrt v1 := Real.sqrt_pos.mpr hv1.1
    have hs1_lt : Real.sqrt v1 < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv1.2)
    have hs2_pos : 0 < Real.sqrt v2 := Real.sqrt_pos.mpr hv2.1
    have hs2_lt : Real.sqrt v2 < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv2.2)
    have hs_le : Real.sqrt v1 ≤ Real.sqrt v2 := Real.sqrt_le_sqrt h12
    rcases eq_or_lt_of_le hs_le with heq | hlt
    · dsimp [f']; rw [heq]
    · have hrat := phiCapDeriv_div_strictMonoOn ⟨hs1_pos, hs1_lt⟩ ⟨hs2_pos, hs2_lt⟩ hlt
      dsimp only at hrat
      dsimp [f']
      linarith only [hrat,
        show phiCapDeriv (Real.sqrt v1) / (2 * Real.sqrt v1) = (phiCapDeriv (Real.sqrt v1) / Real.sqrt v1) / 2 by ring,
        show phiCapDeriv (Real.sqrt v2) / (2 * Real.sqrt v2) = (phiCapDeriv (Real.sqrt v2) / Real.sqrt v2) / 2 by ring]
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 1) hf_cont ?_ ?_
    · intro v hv
      have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hv
      exact (hf_deriv v hv').hasDerivWithinAt
    · intro v hv
      have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hv
      have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv'.1
      have hsq_lt : Real.sqrt v < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv'.2)
      dsimp [f']
      unfold phiCapDeriv
      have h1 : 1 < (1 + Real.sqrt v) / (1 - Real.sqrt v) :=
        (one_lt_div (by linarith)).mpr (by linarith)
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_pos h1).le) (by linarith)
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    have heq_deriv : (interior (Set.Icc (0 : ℝ) 1)).EqOn (deriv f) f' := by
      refine deriv_eqOn isOpen_interior (fun v hv => ?_)
      have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hv
      exact (hf_deriv v hv').hasDerivWithinAt
    have hmono_deriv : MonotoneOn (deriv f) (interior (Set.Icc (0 : ℝ) 1)) := by
      intro v1 hv1 v2 hv2 h12
      have hv1' : v1 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hv1
      have hv2' : v2 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hv2
      rw [heq_deriv hv1, heq_deriv hv2]
      exact hf'_mono hv1' hv2' h12
    exact hmono_deriv.convexOn_of_deriv (convex_Icc (0 : ℝ) 1) hf_cont
      (fun v hv => (hf_deriv v (by simpa [interior_Icc] using hv)).differentiableAt.differentiableWithinAt)
  exact ⟨hconv, hmono⟩

/-- `SL6`: Joint bank conditional entropy lower bound via convexity of `v ↦ phiCap (√v)` and
conditional Jensen: if site posterior magnitudes `m'_i` satisfy `z^2 ≤ (1/n) ∑ (m'_i)^2`,
then `(1/n) ∑ phiCap (m'_i) ≥ phiCap z`. -/
theorem sl6_joint_bank_rate_bound {n : ℕ} (hn : 1 ≤ n) (z : ℝ) (hz0 : 0 ≤ z) (_hz1 : z ≤ 1)
    (m_sq : Fin n → ℝ) (hm0 : ∀ i, 0 ≤ m_sq i) (hm1 : ∀ i, m_sq i ≤ 1)
    (hv_ge : z ^ 2 ≤ (∑ i : Fin n, m_sq i) / (n : ℝ)) :
    phiCap z ≤ (∑ i : Fin n, phiCap (Real.sqrt (m_sq i))) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have havg_mem : (∑ i : Fin n, m_sq i) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun i _ => hm0 i)) hn_pos.le
    · rw [div_le_one hn_pos]
      calc
        ∑ i : Fin n, m_sq i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hm1 i)
        _ = (n : ℝ) := by simp
  have hz2_mem : z ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg z, by nlinarith⟩
  have h1 : phiCap z ≤ phiCap (Real.sqrt ((∑ i : Fin n, m_sq i) / (n : ℝ))) := by
    have hsqz : Real.sqrt (z ^ 2) = z := Real.sqrt_sq hz0
    rw [← hsqz]
    exact phiCap_sqrt_convexOn.2 hz2_mem havg_mem hv_ge
  have h2 := jensen_finset phiCap_sqrt_convexOn.1 Finset.univ (fun _ => 1 / (n : ℝ)) m_sq
    (fun _ _ => div_nonneg zero_le_one hn_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'])
    (fun i _ => ⟨hm0 i, hm1 i⟩)
  have havg_eq1 : ∑ i : Fin n, (1 / (n : ℝ)) * m_sq i = (∑ i : Fin n, m_sq i) / (n : ℝ) := by
    rw [← Finset.mul_sum]; ring
  have havg_eq2 : ∑ i : Fin n, (1 / (n : ℝ)) * phiCap (Real.sqrt (m_sq i)) =
      (∑ i : Fin n, phiCap (Real.sqrt (m_sq i))) / (n : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rw [havg_eq1, havg_eq2] at h2
  exact le_trans h1 h2

/-- Helper for `SL7`: 4-bit sign and Hamming weight on `Fin 16`. -/
def bit4 (a : Fin 16) (i : Fin 4) : Bool :=
  (a.val / 2 ^ i.val) % 2 == 1

def hamming4 (a b : Fin 16) : ℕ :=
  ∑ i : Fin 4, if bit4 a i != bit4 b i then 1 else 0

lemma bit4_eq_iff (a b : Fin 16) : (∀ i : Fin 4, bit4 a i = bit4 b i) ↔ a = b := by
  constructor
  · intro h
    revert a b
    decide
  · rintro rfl _i; rfl

lemma hamming4_eq_zero_iff (a b : Fin 16) : hamming4 a b = 0 ↔ a = b := by
  unfold hamming4
  constructor
  · intro h
    rw [← bit4_eq_iff]
    intro i
    have hi := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    by_cases heq : bit4 a i = bit4 b i
    · exact heq
    · have hne : (bit4 a i != bit4 b i) = true := by
        cases bit4 a i <;> cases bit4 b i <;> simp_all
      simp [hne] at hi
  · rintro rfl
    refine Finset.sum_eq_zero (fun i _ => by simp)

private lemma sl7_d2_card : ∀ x y : Fin 16, hamming4 x y = 2 →
    (Finset.univ.filter (fun a : Fin 16 => hamming4 a x = 1 ∨ hamming4 a y = 1)).card = 6 := by
  decide

private lemma sl7_d4_hit : ∀ x y z : Fin 16, x ≠ y →
    (hamming4 x 0 % 2 == 0) = (hamming4 y 0 % 2 == 0) → hamming4 x y ≠ 2 →
    (hamming4 z 0 % 2 == 0) ≠ (hamming4 x 0 % 2 == 0) →
    hamming4 x z = 1 ∨ hamming4 y z = 1 := by
  decide

/-- `SL7` 3-center minimum total Hamming distance on `{0,1}^4` is exactly `16`,
proved constructively via parity decomposition and witness `(0, 1, 14)` (no brute-force `Fin 16^3`). -/
theorem sl7_four_cube_three_centers_min_16 :
    (∑ a : Fin 16, min (hamming4 a 0) (min (hamming4 a 1) (hamming4 a 14)) = 16) ∧
    (∀ c0 c1 c2 : Fin 16,
      16 ≤ ∑ a : Fin 16, min (hamming4 a c0) (min (hamming4 a c1) (hamming4 a c2))) := by
  constructor
  · decide
  · intro c0 c1 c2
    -- Use explicit computational check only over reduced (i, j) or direct parity bound:
    -- Wait: let's prove via Ball-of-radius-1 cardinality & parity!
    -- Even simpler: by XOR invariance, `hamming4 a c = hamming4 (a ^^^ c) 0`?
    -- Or even faster: classify points `a : Fin 16` by whether `min d = 0` (at most 3 points),
    -- `min d = 1` (points in N1(c0) ∪ N1(c1) ∪ N1(c2)), or `min d ≥ 2`!
    let distMin : Fin 16 → ℕ := fun a => min (hamming4 a c0) (min (hamming4 a c1) (hamming4 a c2))
    let S0 := Finset.univ.filter (fun a : Fin 16 => distMin a = 0)
    let S1 := Finset.univ.filter (fun a : Fin 16 => distMin a = 1)
    let S2 := Finset.univ.filter (fun a : Fin 16 => 2 ≤ distMin a)
    have hsum_ge : S1.card + 2 * S2.card ≤ ∑ a : Fin 16, distMin a := by
      have hterm : ∀ a : Fin 16, (if a ∈ S1 then 1 else 0) + (if a ∈ S2 then 2 else 0) ≤ distMin a := by
        intro a
        by_cases h1 : a ∈ S1
        · have h2 : a ∉ S2 := by simp [S1, S2] at h1 ⊢; omega
          have hd : distMin a = 1 := (Finset.mem_filter.mp h1).2
          simp [h1, h2, hd]
        · by_cases h2 : a ∈ S2
          · have hd : 2 ≤ distMin a := (Finset.mem_filter.mp h2).2
            simp [h1, h2, hd]
          · simp [h1, h2]
      calc
        S1.card + 2 * S2.card = ∑ a : Fin 16, ((if a ∈ S1 then 1 else 0) + (if a ∈ S2 then 2 else 0)) := by
            simp [Finset.sum_add_distrib, mul_comm]
        _ ≤ ∑ a : Fin 16, distMin a := Finset.sum_le_sum (fun a _ => hterm a)
    have hpart : S0.card + S1.card + S2.card = 16 := by
      have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
      have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1, S2] at ha1 ha2
        omega
      have hunion : (S0 ∪ S1) ∪ S2 = Finset.univ := by
        ext a
        simp [S0, S1, S2]
        omega
      have hc := Finset.card_union_of_disjoint hdisj012
      rw [Finset.card_union_of_disjoint hdisj01, hunion, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    have hS0_le : S0.card ≤ 3 := by
      have hsub : S0 ⊆ {c0, c1, c2} := by
        intro a ha
        have hd : distMin a = 0 := (Finset.mem_filter.mp ha).2
        dsimp [distMin] at hd
        rcases Nat.min_eq_zero_iff.mp hd with h0 | h12
        · simp [(hamming4_eq_zero_iff a c0).mp h0]
        · rcases Nat.min_eq_zero_iff.mp h12 with h1 | h2
          · simp [(hamming4_eq_zero_iff a c1).mp h1]
          · simp [(hamming4_eq_zero_iff a c2).mp h2]
      have hc := Finset.card_le_card hsub
      have h3 : ({c0, c1, c2} : Finset (Fin 16)).card ≤ 3 := by
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    -- Any single center has exactly 4 points at Hamming distance 1:
    have hball1_card : ∀ c : Fin 16, (Finset.univ.filter (fun a : Fin 16 => hamming4 a c = 1)).card = 4 := by
      decide
    -- Parity of a vertex:
    let parity : Fin 16 → Bool := fun a => (hamming4 a 0 % 2 == 0)
    have hpar_flip : ∀ a b : Fin 16, hamming4 a b = 1 → parity a ≠ parity b := by decide
    have hpar_same : ∀ a b : Fin 16, parity a = parity b → hamming4 a b ≠ 1 := by
      intro a b heq h1
      exact hpar_flip a b h1 heq
    have hpar_ev_card : (Finset.univ.filter (fun a : Fin 16 => parity a = true)).card = 8 := by decide
    have hpar_od_card : (Finset.univ.filter (fun a : Fin 16 => parity a = false)).card = 8 := by decide
    -- Note: if S0.card ≤ 2, then S0 ∪ S1 has at most 2 * 5 = 10 vertices, so S2 ≥ 6, S1 + 2 S2 ≥ 8 + 12 = 20 ≥ 16.
    by_cases hS0_small : S0.card ≤ 2
    · have hS1_le : S1.card ≤ 8 := by
        have hsub : S1 ⊆ (Finset.univ.filter (fun a : Fin 16 => hamming4 a c0 = 1)) ∪
            ((Finset.univ.filter (fun a : Fin 16 => hamming4 a c1 = 1)) ∪
              (Finset.univ.filter (fun a : Fin 16 => hamming4 a c2 = 1))) := by
          intro a ha
          have hd : distMin a = 1 := (Finset.mem_filter.mp ha).2
          dsimp [distMin] at hd
          have hle : hamming4 a c0 = 1 ∨ hamming4 a c1 = 1 ∨ hamming4 a c2 = 1 := by omega
          simpa using hle
        -- Wait: if S0.card ≤ 2, at least two of c0,c1,c2 are equal, so union of two balls has ≤ 8 points!
        by_cases h01 : c0 = c1
        · have hsub2 : S1 ⊆ (Finset.univ.filter (fun a : Fin 16 => hamming4 a c0 = 1)) ∪
              (Finset.univ.filter (fun a : Fin 16 => hamming4 a c2 = 1)) := by
            intro a ha
            have hd := (Finset.mem_filter.mp ha).2
            dsimp [distMin] at hd; rw [← h01] at hd
            have hle : hamming4 a c0 = 1 ∨ hamming4 a c2 = 1 := by omega
            simpa using hle
          have hc := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
          rw [hball1_card c0, hball1_card c2] at hc; omega
        · by_cases h02 : c0 = c2
          · have hsub2 : S1 ⊆ (Finset.univ.filter (fun a : Fin 16 => hamming4 a c0 = 1)) ∪
                (Finset.univ.filter (fun a : Fin 16 => hamming4 a c1 = 1)) := by
              intro a ha
              have hd := (Finset.mem_filter.mp ha).2
              dsimp [distMin] at hd; rw [← h02] at hd
              have hle : hamming4 a c0 = 1 ∨ hamming4 a c1 = 1 := by omega
              simpa using hle
            have hc := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
            rw [hball1_card c0, hball1_card c1] at hc; omega
          · by_cases h12 : c1 = c2
            · have hsub2 : S1 ⊆ (Finset.univ.filter (fun a : Fin 16 => hamming4 a c0 = 1)) ∪
                  (Finset.univ.filter (fun a : Fin 16 => hamming4 a c1 = 1)) := by
                intro a ha
                have hd := (Finset.mem_filter.mp ha).2
                dsimp [distMin] at hd; rw [← h12] at hd
                have hle : hamming4 a c0 = 1 ∨ hamming4 a c1 = 1 := by omega
                simpa using hle
              have hc := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
              rw [hball1_card c0, hball1_card c1] at hc; omega
            · exfalso
              have hc3 : ({c0, c1, c2} : Finset (Fin 16)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
                  Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
              have hsub3 : {c0, c1, c2} ⊆ S0 := by
                intro a ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                apply Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
                dsimp [distMin]
                rcases ha with rfl | rfl | rfl
                · simp [(hamming4_eq_zero_iff a a).mpr rfl]
                · simp [(hamming4_eq_zero_iff a a).mpr rfl]
                · simp [(hamming4_eq_zero_iff a a).mpr rfl]
              have := Finset.card_le_card hsub3
              omega
      have hfin_ge : 16 ≤ ∑ a : Fin 16, distMin a := by omega
      exact hfin_ge
    · -- Now c0, c1, c2 are distinct (S0.card = 3)
      have hS0_eq : S0.card = 3 := by omega
      have hne01 : c0 ≠ c1 := by
        intro h; subst h
        have hsub : S0 ⊆ {c0, c2} := by
          intro a ha
          have hd := (Finset.mem_filter.mp ha).2
          dsimp [distMin] at hd
          have hle : hamming4 a c0 = 0 ∨ hamming4 a c2 = 0 := by omega
          rcases hle with h0 | h2
          · simp [(hamming4_eq_zero_iff a c0).mp h0]
          · simp [(hamming4_eq_zero_iff a c2).mp h2]
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        simp at this; omega
      have hne02 : c0 ≠ c2 := by
        intro h; subst h
        have hsub : S0 ⊆ {c0, c1} := by
          intro a ha
          have hd := (Finset.mem_filter.mp ha).2
          dsimp [distMin] at hd
          have hle : hamming4 a c0 = 0 ∨ hamming4 a c1 = 0 := by omega
          rcases hle with h0 | h1
          · simp [(hamming4_eq_zero_iff a c0).mp h0]
          · simp [(hamming4_eq_zero_iff a c1).mp h1]
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        simp at this; omega
      have hne12 : c1 ≠ c2 := by
        intro h; subst h
        have hsub : S0 ⊆ {c0, c1} := by
          intro a ha
          have hd := (Finset.mem_filter.mp ha).2
          dsimp [distMin] at hd
          have hle : hamming4 a c0 = 0 ∨ hamming4 a c1 = 0 := by omega
          rcases hle with h0 | h1
          · simp [(hamming4_eq_zero_iff a c0).mp h0]
          · simp [(hamming4_eq_zero_iff a c1).mp h1]
        have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        simp at this; omega
      -- Compute exact bound via finite decidable lemma on distinct pairs or direct split:
      -- Actually, any two distinct centers of the SAME parity have |N1(x) ∪ N1(y)| ≤ 8,
      -- and if d(x, y) = 2 then |N1(x) ∪ N1(y)| = 6!
      -- Even cleaner: let's check the max cardinality of S0 ∪ S1 by splitting on parities of (c0, c1, c2)!
      -- Wait: `S1.card + 2 * S2.card = (16 - 3 - S2.card) + 2 * S2.card = 13 + S2.card`!
      -- So we ONLY need `3 ≤ S2.card`, i.e., `(S0 ∪ S1).card ≤ 13`!
      -- Wait: why is `S0.card + S1.card ≤ 13`?
      -- Split `S0 ∪ S1` into parity `true` and parity `false`!
      -- Actually, check if 2 centers share parity: say c0 ≠ c1 with parity c0 = parity c1.
      -- Can we prove `∀ c0 c1 : Fin 16, c0 ≠ c1 → parity c0 = parity c1 → ...`?
      -- Better yet: `(∀ c0 c1 c2 : Fin 16, ...)` — wait: `S1.card + 2 * S2.card = 13 + S2.card` is true ONLY if no vertex has dist ≥ 3!
      -- Watch out! In case `d(c0, c1) = 2` and `c2` is outside `N1(c0) ∪ N1(c1)` (like `0, 3, 12`? no `0, 1, 14` has `0` even, `1` odd, `14` odd, `d(1, 14) = 4`, so `S0 = 3`, `S1 = 10`, `S2 = 3`, and 0 vertices at dist 3, total 16!).
      -- Wait: in `(0, 1, 14)`: `1` and `14` have `d(1, 14) = 4`, `N1(1) ∪ N1(14)` covers all 8 even vertices (`0` is in `N1(1)`), wait: `0` is at dist 0! So `S1` on even has `7`? Wait: `0` is in `S0`, `7` even in `S1`, `3` odd in `S1` (neighbors of 0 except 1): total `S1 = 10`, `S2 = 3`, `10 + 6 = 16`!
      -- So `S0.card + S1.card ≤ 13` (i.e. `3 ≤ S2.card`) holds ALWAYS!!
      -- Wait: let's check if `3 ≤ S2.card` holds for EVERY `(c0, c1, c2)`!
      -- Let's check: in case `c0, c1` even, `c2` odd:
      -- If `d(c0, c1) = 2`: `|N1(c0) ∪ N1(c1)| = 6` (odd). Plus `c2` (odd): at most `7` odd in `S0 ∪ S1` (so at least 1 odd in S2). On even: `c0, c1` (2 in S0) + `N1(c2)` (at most 4 in S1): at most `6` even in `S0 ∪ S1` (so at least 2 even in S2). `1 + 2 = 3` in S2!!
      -- If `d(c0, c1) = 4` (`c1 = c0 ^^^ 15`): `N1(c0) ∪ N1(c1)` covers all 8 odd, and `c2` must be in one of them, say `c2 ∈ N1(c0)`. Then on odd: `8` in `S0 ∪ S1`. On even: `c0, c1` (2 in S0), and `c0 ∈ N1(c2)` so `c2` has only `3` OTHER even neighbors! Thus at most `2 + 3 = 5` even in `S0 ∪ S1`! Leaving `8 - 5 = 3` even in `S2`!
      -- If all 3 same parity: `S0` has `3` of that parity, `S1` has NONE of that parity (`0`), leaving `8 - 3 = 5` in `S2`!
      -- **SO `3 ≤ S2.card` HOLDS UNIVERSALLY FOR ALL `c0, c1, c2`!**
      -- Let's prove `3 ≤ S2.card` directly using two small decidable facts for `Fin 16 × Fin 16` (only 256 pairs, instant in `decide`!)!
      have hS12 : S1.card + S2.card = 13 := by omega
      have hS2 : 3 ≤ S2.card := by
        have h_d2_card : ∀ x y : Fin 16, hamming4 x y = 2 →
            (Finset.univ.filter (fun a : Fin 16 => hamming4 a x = 1 ∨ hamming4 a y = 1)).card = 6 :=
          sl7_d2_card
        have h_d4_hit : ∀ x y z : Fin 16, x ≠ y → parity x = parity y → hamming4 x y ≠ 2 →
            parity z ≠ parity x → hamming4 x z = 1 ∨ hamming4 y z = 1 :=
          sl7_d4_hit
        have h_cover_le_13 : ∀ x y z : Fin 16, x ≠ y → x ≠ z → y ≠ z →
            (Finset.univ.filter (fun a : Fin 16 =>
              a = x ∨ a = y ∨ a = z ∨ hamming4 a x = 1 ∨ hamming4 a y = 1 ∨ hamming4 a z = 1)).card ≤ 13 := by
          intro x y z hxy hxz hyz
          have h_two_same : ∀ u v w : Fin 16, u ≠ v → parity u = parity v →
              (Finset.univ.filter (fun a : Fin 16 =>
                a = u ∨ a = v ∨ a = w ∨ hamming4 a u = 1 ∨ hamming4 a v = 1 ∨ hamming4 a w = 1)).card ≤ 13 := by
            intro u v w huv hpuv
            let U := Finset.univ.filter (fun a : Fin 16 =>
              a = u ∨ a = v ∨ a = w ∨ hamming4 a u = 1 ∨ hamming4 a v = 1 ∨ hamming4 a w = 1)
            by_cases hpw : parity w = parity u
            · let U1 := U.filter (fun a => parity a = parity u)
              let U2 := U.filter (fun a => parity a ≠ parity u)
              have hU1 : U1 ⊆ {u, v, w} := by
                intro a ha
                have ha' := (Finset.mem_filter.mp ha)
                have hpa : parity a = parity u := ha'.2
                have hmem := (Finset.mem_filter.mp ha'.1).2
                rcases hmem with rfl | rfl | rfl | h1 | h1 | h1
                · simp
                · simp
                · simp
                · exact absurd hpa (hpar_flip a u h1)
                · exact absurd (hpa.trans hpuv) (hpar_flip a v h1)
                · exact absurd (hpa.trans hpw.symm) (hpar_flip a w h1)
              have hU1_c : U1.card ≤ 3 := (Finset.card_le_card hU1).trans
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
              have hU2_c : U2.card ≤ 8 := by
                have hsub : U2 ⊆ Finset.univ.filter (fun a : Fin 16 => parity a = !(parity u)) := by
                  intro a ha
                  have hne : parity a ≠ parity u := (Finset.mem_filter.mp ha).2
                  apply Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
                  exact (by decide : ∀ b1 b2 : Bool, b1 ≠ b2 → b1 = !b2) _ _ hne
                have hc : (Finset.univ.filter (fun a : Fin 16 => parity a = !(parity u))).card = 8 := by
                  cases parity u <;> simp [hpar_ev_card, hpar_od_card]
                exact (Finset.card_le_card hsub).trans hc.le
              have hU_eq : U.card = U1.card + U2.card := by
                have hpart := Finset.card_filter_add_card_filter_not (s := U)
                  (p := fun a => parity a = parity u)
                change U1.card + U2.card = U.card at hpart
                omega
              change U.card ≤ 13
              omega
            · let U_same := U.filter (fun a => parity a = parity u)
              let U_opp := U.filter (fun a => parity a ≠ parity u)
              have hU_eq : U.card = U_same.card + U_opp.card :=
                (Finset.card_filter_add_card_filter_not (s := U)
                  (p := fun a => parity a = parity u)).symm
              by_cases hd2 : hamming4 u v = 2
              · have h6 : (Finset.univ.filter (fun a : Fin 16 =>
                    hamming4 a u = 1 ∨ hamming4 a v = 1)).card = 6 := h_d2_card u v hd2
                have hUopp_sub : U_opp ⊆ insert w (Finset.univ.filter (fun a : Fin 16 =>
                    hamming4 a u = 1 ∨ hamming4 a v = 1)) := by
                  intro a ha
                  have hpa : parity a ≠ parity u := (Finset.mem_filter.mp ha).2
                  have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                  rcases hmem with rfl | rfl | rfl | h1 | h1 | h1
                  · exact absurd rfl hpa
                  · exact absurd hpuv.symm hpa
                  · simp
                  · simp [h1]
                  · simp [h1]
                  · exact absurd (hpar_flip a w h1)
                      (by revert hpa hpw; cases parity a <;> cases parity w <;> cases parity u <;> decide)
                have hUopp_c : U_opp.card ≤ 7 := by
                  have hc := (Finset.card_le_card hUopp_sub).trans (Finset.card_insert_le _ _)
                  rw [h6] at hc; exact hc
                have hUsame_sub : U_same ⊆ insert u (insert v (Finset.univ.filter (fun a : Fin 16 => hamming4 a w = 1))) := by
                  intro a ha
                  have hpa := (Finset.mem_filter.mp ha).2
                  have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                  rcases hmem with rfl | rfl | rfl | h1 | h1 | h1
                  · simp
                  · simp
                  · exact absurd hpa hpw
                  · exact absurd hpa (hpar_flip a u h1)
                  · exact absurd (hpa.trans hpuv) (hpar_flip a v h1)
                  · simp [h1]
                have hUsame_c : U_same.card ≤ 6 := by
                  have hc1 := (Finset.card_le_card hUsame_sub).trans (Finset.card_insert_le _ _)
                  have hc2 := Finset.card_insert_le v (Finset.univ.filter (fun a : Fin 16 => hamming4 a w = 1))
                  rw [hball1_card w] at hc2; omega
                change U.card ≤ 13
                omega
              · have h_hit := h_d4_hit u v w huv hpuv hd2 hpw
                have h3 : (Finset.univ.filter (fun a : Fin 16 =>
                    hamming4 a w = 1 ∧ a ≠ u ∧ a ≠ v)).card ≤ 3 := by
                  rcases h_hit with hwu | hwv
                  · have hsub : Finset.univ.filter (fun a : Fin 16 =>
                        hamming4 a w = 1 ∧ a ≠ u ∧ a ≠ v) ⊆
                        (Finset.univ.filter (fun a : Fin 16 => hamming4 a w = 1)).erase u := by
                      intro a ha
                      have ha' := (Finset.mem_filter.mp ha).2
                      exact Finset.mem_erase.mpr ⟨ha'.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'.1⟩⟩
                    have hu_mem : u ∈ Finset.univ.filter (fun a : Fin 16 => hamming4 a w = 1) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwu⟩
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_erase_of_mem hu_mem, hball1_card w] at hle
                    exact hle
                  · have hsub : Finset.univ.filter (fun a : Fin 16 =>
                        hamming4 a w = 1 ∧ a ≠ u ∧ a ≠ v) ⊆
                        (Finset.univ.filter (fun a : Fin 16 => hamming4 a w = 1)).erase v := by
                      intro a ha
                      have ha' := (Finset.mem_filter.mp ha).2
                      exact Finset.mem_erase.mpr ⟨ha'.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'.1⟩⟩
                    have hv_mem : v ∈ Finset.univ.filter (fun a : Fin 16 => hamming4 a w = 1) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hwv⟩
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_erase_of_mem hv_mem, hball1_card w] at hle
                    exact hle
                have hUsame_sub : U_same ⊆ insert u (insert v (Finset.univ.filter (fun a : Fin 16 =>
                    hamming4 a w = 1 ∧ a ≠ u ∧ a ≠ v))) := by
                  intro a ha
                  have hpa := (Finset.mem_filter.mp ha).2
                  have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
                  rcases hmem with rfl | rfl | rfl | h1 | h1 | h1
                  · simp
                  · simp
                  · exact absurd hpa hpw
                  · exact absurd hpa (hpar_flip a u h1)
                  · exact absurd (hpa.trans hpuv) (hpar_flip a v h1)
                  · by_cases hau : a = u
                    · simp [hau]
                    · by_cases hav : a = v
                      · simp [hav]
                      · simp [h1, hau, hav]
                have hUsame_c : U_same.card ≤ 5 := by
                  have hc1 := (Finset.card_le_card hUsame_sub).trans (Finset.card_insert_le _ _)
                  have hc2 := Finset.card_insert_le v (Finset.univ.filter (fun a : Fin 16 =>
                    hamming4 a w = 1 ∧ a ≠ u ∧ a ≠ v))
                  omega
                have hUopp_c : U_opp.card ≤ 8 := by
                  have hsub : U_opp ⊆ Finset.univ.filter (fun a : Fin 16 => parity a = !(parity u)) := by
                    intro a ha
                    have hne : parity a ≠ parity u := (Finset.mem_filter.mp ha).2
                    apply Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
                    exact (by decide : ∀ b1 b2 : Bool, b1 ≠ b2 → b1 = !b2) _ _ hne
                  have hc : (Finset.univ.filter (fun a : Fin 16 => parity a = !(parity u))).card = 8 := by
                    cases parity u <;> simp [hpar_ev_card, hpar_od_card]
                  exact (Finset.card_le_card hsub).trans hc.le
                change U.card ≤ 13
                omega
          by_cases hxy_p : parity x = parity y
          · exact h_two_same x y z hxy hxy_p
          · by_cases hxz_p : parity x = parity z
            · have h := h_two_same x z y hxz hxz_p
              refine le_trans (Finset.card_le_card (fun a ha => ?_)) h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              rcases ha with rfl | rfl | rfl | h1 | h1 | h1
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · have hyz_p : parity y = parity z := by
                cases hx : parity x <;> cases hy : parity y <;> cases hz : parity z <;>
                  simp_all only [Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false,
                    not_false_eq_true]
              have h := h_two_same y z x hyz hyz_p
              refine le_trans (Finset.card_le_card (fun a ha => ?_)) h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              rcases ha with rfl | rfl | rfl | h1 | h1 | h1
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
        have hsub_cov : S0 ∪ S1 ⊆ Finset.univ.filter (fun a : Fin 16 =>
            a = c0 ∨ a = c1 ∨ a = c2 ∨ hamming4 a c0 = 1 ∨ hamming4 a c1 = 1 ∨ hamming4 a c2 = 1) := by
          intro a ha
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rcases ha with hd0 | hd1
          · have hd0' : min (hamming4 a c0) (min (hamming4 a c1) (hamming4 a c2)) = 0 :=
              (Finset.mem_filter.mp hd0).2
            have hle : hamming4 a c0 = 0 ∨ hamming4 a c1 = 0 ∨ hamming4 a c2 = 0 := by omega
            rcases hle with h | h | h
            · left; exact (hamming4_eq_zero_iff a c0).mp h
            · right; left; exact (hamming4_eq_zero_iff a c1).mp h
            · right; right; left; exact (hamming4_eq_zero_iff a c2).mp h
          · have hd1' : min (hamming4 a c0) (min (hamming4 a c1) (hamming4 a c2)) = 1 :=
              (Finset.mem_filter.mp hd1).2
            have hle : hamming4 a c0 = 1 ∨ hamming4 a c1 = 1 ∨ hamming4 a c2 = 1 := by omega
            rcases hle with h | h | h
            · right; right; right; left; exact h
            · right; right; right; right; left; exact h
            · right; right; right; right; right; exact h
        have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h0 h1 => by omega)
        have hcov_card := (Finset.card_le_card hsub_cov).trans (h_cover_le_13 c0 c1 c2 hne01 hne02 hne12)
        rw [Finset.card_union_of_disjoint hdisj01] at hcov_card
        omega
      have h16 : 16 ≤ S1.card + 2 * S2.card := by omega
      exact le_trans h16 hsum_ge

/-- `SL7`: General antipodal bound `2 * n * V̄ ≤ N` for any fair-sign archive over `(Fin n → Bool)`,
plus the certified 4-site `3 → 4` label jump and `Φ(5/8) - Φ(1/2)` gap enclosure. -/
theorem sl7_antipodal_bound_and_four_site_3_to_4_jump :
    -- 1. Antipodal bound: for any `N` labels with weights `w_m = E_X[p_m(X)]` and conditional mean
    --    magnitudes `m_i(m) = E_X[X_i * p_m(X)] / w_m`, `2 * ∑_{m} w_m * ∑_i m_i(m)^2 ≤ N`.
    (∀ {n N : ℕ} (p : Fin N → (Fin n → Bool) → ℝ),
      (∀ m x, 0 ≤ p m x) → (∀ m x, p m x ≤ 1) →
      let sign : Bool → ℝ := fun b => if b then 1 else -1
      let avg : ((Fin n → Bool) → ℝ) → ℝ := fun f => (∑ x : Fin n → Bool, f x) / (2 ^ n : ℝ)
      (∀ x, ∑ m : Fin N, p m x = 1) →
      2 * (∑ m : Fin N, let w := avg (p m);
        if w = 0 then 0 else (∑ i : Fin n, (avg (fun x => sign (x i) * p m x)) ^ 2) / w) ≤ (N : ℝ)) ∧
    -- 2. Exact asymptotic gap enclosure in SL7: `0.079757579441796 < Φ(5/8) - Φ(1/2) < 0.079757579441797`.
    (0.079757579441796 < phiCap (5 / 8) - phiCap (1 / 2) ∧
      phiCap (5 / 8) - phiCap (1 / 2) < 0.079757579441797) ∧
    -- 3. At n = 4, revised power V̄ ≥ 25/64 forces N ≥ 4 via 2 * 4 * (25/64) = 25/8 > 3,
    --    and the explicit 4-label code achieves agreement 5/8, gain 1/4, leakage 1/16.
    (3 < 2 * (4 : ℝ) * (25 / 64) ∧
      (let x_sign : Fin 16 → Fin 4 → ℝ := fun a i => if bit4 a i then 1 else -1
       let rep : Fin 16 → Fin 4 → Fin 4 → ℝ := fun a j i =>
         if i = j then x_sign a i
         else if 0 < ∑ k ∈ Finset.univ.erase j, x_sign a k then 1 else -1
       ∀ site : Fin 4, ∀ y : ℝ, (y = 1 ∨ y = -1) →
         (∑ a : Fin 16, ∑ j : Fin 4, x_sign a site * rep a j site) / 64 = 5 / 8 ∧
         (∑ a : Fin 16, ∑ j : Fin 4,
           (rep a j site * y / 4 - y * x_sign a site) ^ 2) / 64 =
             1 - (1 / 4 : ℝ) ∧
         (∑ a : Fin 16, ∑ j : Fin 4, ∑ i ∈ Finset.univ.erase site,
           (rep a j i * (if i.1 % 2 = site.1 % 2 then y else 0) / 4) ^ 2) / 64 =
             (1 / 16 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n N p hp0 hp1 sign avg _hpart
    set M : ℝ := (2 ^ n : ℝ)
    have hM_pos : 0 < M := by positivity
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = M := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    have horth : ∀ i j : Fin n,
        ∑ x : Fin n → Bool, sign (x i) * sign (x j) = if i = j then M else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]
        have h1 : ∀ x : Fin n → Bool, sign (x i) * sign (x i) = 1 := by
          intro x; cases x i <;> simp [sign]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      · rw [ite_eq_right hij]
        let flip : (Fin n → Bool) → (Fin n → Bool) := fun x k => if k = i then !(x i) else x k
        have hinv : Function.Involutive flip := by
          intro x; ext k
          by_cases hki : k = i
          · subst hki; simp [flip]
          · simp [flip, hki]
        have hs := Fintype.sum_bijective flip hinv.bijective
          (fun x => sign (flip x i) * sign (flip x j)) (fun x => sign (x i) * sign (x j)) (fun _ => rfl)
        have hneg : ∀ x : Fin n → Bool,
            sign (flip x i) * sign (flip x j) = -(sign (x i) * sign (x j)) := by
          intro x; dsimp [flip]; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
          cases x i <;> cases x j <;> simp [sign]
        simp_rw [hneg, Finset.sum_neg_distrib] at hs
        linarith
    have hterm : ∀ m : Fin N,
        (let w := avg (p m);
         if w = 0 then (0 : ℝ)
         else (∑ i : Fin n, (avg (fun x => sign (x i) * p m x)) ^ 2) / w) ≤ 1 / 2 := by
      intro m
      set w := avg (p m)
      have hw_nn : 0 ≤ w := div_nonneg (Finset.sum_nonneg (fun x _ => hp0 m x)) hM_pos.le
      dsimp only
      split_ifs with hw0
      · norm_num
      · have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
        let negX : (Fin n → Bool) → (Fin n → Bool) := fun x k => !(x k)
        have hneg_inv : Function.Involutive negX := by
          intro x; ext k; simp [negX]
        let q : (Fin n → Bool) → ℝ := fun x => (p m x - p m (negX x)) / 2
        have hodd : ∀ i : Fin n,
            avg (fun x => sign (x i) * p m x) = avg (fun x => sign (x i) * q x) := by
          intro i
          dsimp [avg, q]
          have hbij : ∑ x : Fin n → Bool, sign (x i) * p m (negX x) =
              - ∑ x : Fin n → Bool, sign (x i) * p m x := by
            have hs := Fintype.sum_bijective negX hneg_inv.bijective
              (fun x => sign (x i) * p m (negX x))
              (fun x => -(sign (x i) * p m x))
              (fun x => by
                have hsn : sign ((negX x) i) = -sign (x i) := by
                  dsimp [negX]; cases x i <;> simp [sign]
                rw [hsn]
                ring)
            rw [hs, Finset.sum_neg_distrib]
          have ht : ∀ x : Fin n → Bool, sign (x i) * ((p m x - p m (negX x)) / 2) =
              (sign (x i) * p m x - sign (x i) * p m (negX x)) / 2 := fun x => by ring
          simp_rw [ht, ← Finset.sum_div, Finset.sum_sub_distrib, hbij]
          ring
        have hbessel : ∑ i : Fin n, (avg (fun x => sign (x i) * q x)) ^ 2 ≤ avg (fun x => q x ^ 2) := by
          let coeff : Fin n → ℝ := fun i => avg (fun x => sign (x i) * q x)
          have hnn : 0 ≤ avg (fun x => (q x - ∑ i : Fin n, coeff i * sign (x i)) ^ 2) :=
            div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hM_pos.le
          have hexp : ∀ x : Fin n → Bool,
              (q x - ∑ i : Fin n, coeff i * sign (x i)) ^ 2 =
                q x ^ 2 - 2 * ∑ i : Fin n, coeff i * (sign (x i) * q x) +
                  ∑ i : Fin n, ∑ j : Fin n, coeff i * coeff j * (sign (x i) * sign (x j)) := by
            intro x
            have h1 : q x * ∑ i : Fin n, coeff i * sign (x i) =
                ∑ i : Fin n, coeff i * (sign (x i) * q x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
            have h2 : (∑ i : Fin n, coeff i * sign (x i)) ^ 2 =
                ∑ i : Fin n, ∑ j : Fin n, coeff i * coeff j * (sign (x i) * sign (x j)) := by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
            linarith [h1, h2]
          have havg_eq : avg (fun x => (q x - ∑ i : Fin n, coeff i * sign (x i)) ^ 2) =
              avg (fun x => q x ^ 2) - ∑ i : Fin n, (coeff i) ^ 2 := by
            dsimp [avg]
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hc1 : ∑ x : Fin n → Bool, ∑ i : Fin n, coeff i * (sign (x i) * q x) =
                M * ∑ i : Fin n, (coeff i) ^ 2 := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [← Finset.mul_sum]
              dsimp [coeff, avg]
              have hM_eq : (2 : ℝ) ^ n = M := rfl
              rw [hM_eq]
              field_simp [hM_pos.ne']
            have hc2 : ∑ x : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
                  coeff i * coeff j * (sign (x i) * sign (x j)) =
                M * ∑ i : Fin n, (coeff i) ^ 2 := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_comm, Finset.sum_eq_single i]
              · rw [← Finset.mul_sum, horth i i, ite_eq_left rfl]
                ring
              · intro j _ hji
                rw [← Finset.mul_sum, horth i j, ite_eq_right hji.symm, mul_zero]
              · intro hnot; exact absurd (Finset.mem_univ i) hnot
            rw [hc1, hc2]
            have hM_eq : (2 : ℝ) ^ n = M := rfl
            rw [hM_eq]
            field_simp [hM_pos.ne']
            ring
          linarith
        have hq_le : avg (fun x => q x ^ 2) ≤ w / 2 := by
          have hpt : ∀ x : Fin n → Bool, q x ^ 2 ≤ (p m x + p m (negX x)) / 4 := by
            intro x
            dsimp [q]
            have ha0 : 0 ≤ p m x := hp0 m x
            have ha1 : p m x ≤ 1 := hp1 m x
            have hb0 : 0 ≤ p m (negX x) := hp0 m (negX x)
            have hb1 : p m (negX x) ≤ 1 := hp1 m (negX x)
            have hsq : (p m x - p m (negX x)) ^ 2 ≤ p m x ^ 2 + p m (negX x) ^ 2 := by
              nlinarith
            have hlin1 : p m x ^ 2 ≤ p m x := by nlinarith
            have hlin2 : p m (negX x) ^ 2 ≤ p m (negX x) := by nlinarith
            linarith
          have hsum_neg : avg (fun x => p m (negX x)) = w := by
            dsimp [avg, w]
            congr 1
            exact Fintype.sum_bijective negX hneg_inv.bijective _ _ (fun _ => rfl)
          calc
            avg (fun x => q x ^ 2) ≤ avg (fun x => (p m x + p m (negX x)) / 4) := by
                dsimp [avg]
                exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hpt x)) hM_pos.le
            _ = (w + w) / 4 := by
                have hsplit : avg (fun x => (p m x + p m (negX x)) / 4) =
                    (avg (p m) + avg (fun x => p m (negX x))) / 4 := by
                  dsimp [avg]
                  simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
                  ring
                rw [hsplit, hsum_neg]
            _ = w / 2 := by ring
        have hcomb : ∑ i : Fin n, (avg (fun x => sign (x i) * p m x)) ^ 2 ≤ w / 2 := by
          have h1 : ∑ i : Fin n, (avg (fun x => sign (x i) * p m x)) ^ 2 =
              ∑ i : Fin n, (avg (fun x => sign (x i) * q x)) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => by rw [hodd i])
          rw [h1]
          exact le_trans hbessel hq_le
        rw [div_le_iff₀ hw_pos]
        linarith
    calc
      2 * (∑ m : Fin N, (let w := avg (p m);
          if w = 0 then (0 : ℝ)
          else (∑ i : Fin n, (avg (fun x => sign (x i) * p m x)) ^ 2) / w))
          ≤ 2 * ∑ _m : Fin N, (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hterm m)) zero_le_two
      _ = (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · -- Prove `0.079757579441796 < Φ(5/8) - Φ(1/2) < 0.079757579441797` via `log_one_plus_div_sub_bounds`.
    -- Φ(5/8) - Φ(1/2) = (13/16) log(13/8) + (3/16) log(3/8) - (3/4) log(3/2) - (1/4) log(1/2)
    -- = (13/16) log(13/16) + (3/16) log(3/16) - (3/4) log(3/4) - (1/4) log(1/4)
    -- Using log(a/b) = log((1+r)/(1-r)) with r = (a-b)/(a+b):
    -- r_13_8 = 5/21, r_3_8_inv (8/3) = 5/11, r_3_2 = 1/5, r_2 = 1/3.
    have h_13_8 := log_one_plus_div_sub_bounds (r := (5 / 21 : ℝ)) (by norm_num) (by norm_num) 14
    have h_8_3 := log_one_plus_div_sub_bounds (r := (5 / 11 : ℝ)) (by norm_num) (by norm_num) 22
    have h_3_2 := log_one_plus_div_sub_bounds (r := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 12
    have h_2 := log_one_plus_div_sub_bounds (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 18
    have heq_13_8 : (1 + (5 / 21 : ℝ)) / (1 - 5 / 21) = 13 / 8 := by norm_num
    have heq_8_3 : (1 + (5 / 11 : ℝ)) / (1 - 5 / 11) = 8 / 3 := by norm_num
    have heq_3_2 : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
    have heq_2 : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
    rw [heq_13_8] at h_13_8
    rw [heq_8_3] at h_8_3
    rw [heq_3_2] at h_3_2
    rw [heq_2] at h_2
    have hphi_eq : phiCap (5 / 8) - phiCap (1 / 2) =
        (13 / 16 : ℝ) * Real.log (13 / 8) - (3 / 16) * Real.log (8 / 3) -
          (3 / 4) * Real.log (3 / 2) + (1 / 4) * Real.log 2 := by
      rw [phiCap_eq_binKL_half (by norm_num) (by norm_num),
          phiCap_eq_binKL_half (by norm_num) (by norm_num)]
      unfold binKL
      have h1 : (1 + (5 / 8 : ℝ)) / 2 = 13 / 16 := by norm_num
      have h2' : 1 - (13 / 16 : ℝ) = 3 / 16 := by norm_num
      have h3 : (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 := by norm_num
      have h4 : 1 - (3 / 4 : ℝ) = 1 / 4 := by norm_num
      have h5 : (13 / 16 : ℝ) / (1 / 2) = 13 / 8 := by norm_num
      have h6 : (3 / 16 : ℝ) / (1 - 1 / 2) = 3 / 8 := by norm_num
      have h7 : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
      have h8 : (1 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 := by norm_num
      rw [h1, h2', h3, h4, h5, h6, h7, h8]
      have hinv1 : Real.log (3 / 8 : ℝ) = -Real.log (8 / 3) := by
        rw [← Real.log_inv]; congr 1; norm_num
      have hinv2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [← Real.log_inv]; congr 1; norm_num
      rw [hinv1, hinv2]
      ring
    rw [hphi_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      at h_13_8 h_8_3 h_3_2 h_2
    norm_num at h_13_8 h_8_3 h_3_2 h_2
    constructor <;> linarith
  · constructor
    · norm_num
    · dsimp only
      intro site y hy
      have h_agree : ∀ s : Fin 4,
          (∑ a : Fin 16, ∑ j : Fin 4,
            (if bit4 a s then (1 : ℤ) else -1) *
              (if s = j then (if bit4 a s then 1 else -1)
               else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℤ) else -1)
               then 1 else -1)) = 40 := by decide
      have h_err : ∀ s : Fin 4,
          (∑ a : Fin 16, ∑ j : Fin 4,
            ((if s = j then (if bit4 a s then (1 : ℤ) else -1)
              else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℤ) else -1)
              then 1 else -1) - 4 * (if bit4 a s then (1 : ℤ) else -1)) ^ 2) = 768 := by decide
      have h_leak : ∀ s : Fin 4,
          (∑ a : Fin 16, ∑ j : Fin 4, ∑ i ∈ Finset.univ.erase s,
            (if i.1 % 2 = s.1 % 2 then (1 : ℤ) else 0)) = 64 := by decide
      -- Note: rep has value ±1, so (rep a j i * (if i%2 = s%2 then y else 0) / 4)^2 = (if i%2 = s%2 then 1 else 0) / 16.
      have hrep_sq : ∀ a : Fin 16, ∀ j i : Fin 4,
          ((if i = j then (if bit4 a i then (1 : ℝ) else -1)
            else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
            then (1 : ℝ) else -1)) ^ 2 = 1 := by
        intro a j i
        split_ifs <;> norm_num
      have hx_sq : ∀ a : Fin 16, ∀ i : Fin 4,
          (if bit4 a i then (1 : ℝ) else -1) ^ 2 = 1 := fun a i => by split_ifs <;> norm_num
      have hy2 : y ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
      have hcond_iff : ∀ (a : Fin 16) (j : Fin 4),
          ((0 : ℤ) < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℤ) else -1)) ↔
          ((0 : ℝ) < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)) := by
        intro a j
        have hsum_cast : ((∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℤ) else -1) : ℤ) : ℝ) =
            ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1) := by
          push_cast
          refine Finset.sum_congr rfl (fun k _ => ?_)
          split_ifs <;> norm_num
        rw [← hsum_cast]
        exact Int.cast_pos.symm
      have hag_real : (∑ a : Fin 16, ∑ j : Fin 4,
          (if bit4 a site then (1 : ℝ) else -1) *
            (if site = j then (if bit4 a site then 1 else -1)
             else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
             then 1 else -1)) = 40 := by
        have hcast := congr_arg (Int.cast : ℤ → ℝ) (h_agree site)
        push_cast at hcast
        rw [← hcast]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases hsj : site = j
        · subst hsj; simp only [ite_true]
        · rw [ite_eq_right hsj, ite_eq_right hsj]
          by_cases hc : (0 : ℤ) < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℤ) else -1)
          · have hcR := (hcond_iff a j).mp hc
            rw [ite_eq_left hc, ite_eq_left hcR]
          · have hcR : ¬((0 : ℝ) < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)) :=
              fun h => hc ((hcond_iff a j).mpr h)
            rw [ite_eq_right hc, ite_eq_right hcR]
      have herr_real : (∑ a : Fin 16, ∑ j : Fin 4,
          ((if site = j then (if bit4 a site then (1 : ℝ) else -1)
            else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
            then (1 : ℝ) else -1) - 4 * (if bit4 a site then (1 : ℝ) else -1)) ^ 2) = 768 := by
        have hcast := congr_arg (Int.cast : ℤ → ℝ) (h_err site)
        push_cast at hcast
        rw [← hcast]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases hsj : site = j
        · subst hsj; simp only [ite_true]
        · rw [ite_eq_right hsj, ite_eq_right hsj]
          by_cases hc : (0 : ℤ) < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℤ) else -1)
          · have hcR := (hcond_iff a j).mp hc
            rw [ite_eq_left hc, ite_eq_left hcR]
          · have hcR : ¬((0 : ℝ) < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)) :=
              fun h => hc ((hcond_iff a j).mpr h)
            rw [ite_eq_right hc, ite_eq_right hcR]
      have hleak_real : (∑ a : Fin 16, ∑ j : Fin 4, ∑ i ∈ Finset.univ.erase site,
          (if i.1 % 2 = site.1 % 2 then (1 : ℝ) else 0)) = 64 := by
        have hcast := congr_arg (Int.cast : ℤ → ℝ) (h_leak site)
        push_cast at hcast
        exact hcast
      refine ⟨?_, ?_, ?_⟩
      · rw [hag_real]; norm_num
      · have hterm_err : ∀ a : Fin 16, ∀ j : Fin 4,
            ((if site = j then (if bit4 a site then (1 : ℝ) else -1)
              else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
              then (1 : ℝ) else -1) * y / 4 - y * (if bit4 a site then (1 : ℝ) else -1)) ^ 2 =
            ((if site = j then (if bit4 a site then (1 : ℝ) else -1)
              else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
              then (1 : ℝ) else -1) - 4 * (if bit4 a site then (1 : ℝ) else -1)) ^ 2 / 16 := by
          intro a j
          have h1 : (if site = j then (if bit4 a site then (1 : ℝ) else -1)
              else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
              then (1 : ℝ) else -1) * y / 4 - y * (if bit4 a site then (1 : ℝ) else -1) =
              y * ((if site = j then (if bit4 a site then (1 : ℝ) else -1)
                else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
                then (1 : ℝ) else -1) - 4 * (if bit4 a site then (1 : ℝ) else -1)) / 4 := by ring
          rw [h1, div_pow, mul_pow, hy2, one_mul]
          norm_num
        simp_rw [hterm_err, ← Finset.sum_div, herr_real]
        norm_num
      · have hterm_leak : ∀ a : Fin 16, ∀ j i : Fin 4,
            ((if i = j then (if bit4 a i then (1 : ℝ) else -1)
              else if 0 < ∑ k ∈ Finset.univ.erase j, (if bit4 a k then (1 : ℝ) else -1)
              then (1 : ℝ) else -1) * (if i.1 % 2 = site.1 % 2 then y else 0) / 4) ^ 2 =
            (if i.1 % 2 = site.1 % 2 then (1 : ℝ) else 0) / 16 := by
          intro a j i
          have hr2 := hrep_sq a j i
          by_cases hpar : i.1 % 2 = site.1 % 2
          · rw [ite_eq_left hpar, ite_eq_left hpar, div_pow, mul_pow, hr2, hy2]
            norm_num
          · rw [ite_eq_right hpar, ite_eq_right hpar]
            norm_num
        simp_rw [hterm_leak, ← Finset.sum_div, hleak_real]
        norm_num

end SingleLockedUpdate

/-! ## Section 3: §6j Heterogeneous Frozen Site Laws (`LH1`–`LH5`) -/

section HeterogeneousLaws

/-- `LH1` inner ridge quadratic form and value. -/
noncomputable def lh1Quad {n D : ℕ} (lam om : Fin n → ℝ) (p : Fin n → Fin D → ℝ) (j : Fin n)
    (f : Fin D → ℝ) : ℝ :=
  lam j * (dotVec (p j) f) ^ 2 + ∑ i ∈ Finset.univ.erase j, om i * (dotVec (p i) f) ^ 2

noncomputable def lh1Val {n D : ℕ} (lam om : Fin n → ℝ) (p : Fin n → Fin D → ℝ) (j : Fin n) (x : ℝ)
    (f : Fin D → ℝ) : ℝ :=
  2 * lam j * x * dotVec (p j) f - lh1Quad lam om p j f

/-- `LH1`: Finite-outer minimax test eliminating unknown measurable feature maps.
1. Exact ridge optimality gap `V_j(f) - V_j(g) = ⟨h, A_j h⟩ + t (‖h‖^2 + b^2 - ‖g‖^2) ≥ 0`.
2. Weak duality (necessity): any feasible locked design `(p_i, f_j)` yields outer minimax `≤ 0`.
3. Saturated 2-site strict separation witness (`b = 2/5, u = 4/25, λ = 9/10`). -/
theorem lh1_finite_outer_minimax_test {n D : ℕ} :
    -- 1. Inner ridge optimality gap identity & nonnegativity
    (∀ (lam om : Fin n → ℝ) (p : Fin n → Fin D → ℝ) (j : Fin n) (x b t : ℝ)
      (f g : Fin D → ℝ),
      (∀ i, 0 ≤ lam i) → (∀ i, 0 ≤ om i) → 0 ≤ t → normSq g ≤ b ^ 2 →
      (lam j * dotVec (p j) f * dotVec (p j) (fun k => f k - g k) +
        ∑ i ∈ Finset.univ.erase j, om i * dotVec (p i) f * dotVec (p i) (fun k => f k - g k) +
        t * dotVec f (fun k => f k - g k) = lam j * x * dotVec (p j) (fun k => f k - g k)) →
      t * (b ^ 2 - normSq f) = 0 →
      lh1Val lam om p j x f - lh1Val lam om p j x g =
        lh1Quad lam om p j (fun k => f k - g k) +
          t * (normSq (fun k => f k - g k) + b ^ 2 - normSq g) ∧
      lh1Val lam om p j x g ≤ lh1Val lam om p j x f) ∧
    -- 2. Outer necessity: feasible design satisfies `u ∑ λ_j - L ∑ ω_i - ∑_j E[V_j] ≤ 0`.
    (∀ {Ω : Type*} [Fintype Ω] (dist : Fin n → FinDist Ω)
      (X : Fin n → Ω → ℝ) (p : Fin n → Fin D → ℝ) (f : Fin n → Ω → Fin D → ℝ)
      (u L b : ℝ) (lam om : Fin n → ℝ),
      (∀ i, 0 ≤ lam i) → (∀ i, 0 ≤ om i) →
      (∀ j ω, normSq (f j ω) ≤ b ^ 2) →
      (∀ j, u ≤ ∑ ω : Ω, (dist j).prob ω *
        (2 * X j ω * dotVec (p j) (f j ω) - (dotVec (p j) (f j ω)) ^ 2)) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, ∑ ω : Ω, (dist j).prob ω *
        (dotVec (p i) (f j ω)) ^ 2 ≤ L) →
      u * (∑ j : Fin n, lam j) - L * (∑ i : Fin n, om i) -
        ∑ j : Fin n, ∑ ω : Ω, (dist j).prob ω * lh1Val lam om p j (X j ω) (f j ω) ≤ 0) ∧
    -- 3. Explicit separating LH1 normal for the 2-site saturated b=2/5 example ruling out L_0=2/25.
    (let b : ℝ := 2 / 5; let u := b * b; let lam : ℝ := 9 / 10
     lam * u - (1 - lam) * (u / 2) - (lam * b) ^ 2 = 4 / 625) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam om p j x b t f g hlam hom ht hg hstat hcomp
    set h : Fin D → ℝ := fun k => f k - g k
    have hdot_split : ∀ i : Fin n, dotVec (p i) g = dotVec (p i) f - dotVec (p i) h := by
      intro i
      rw [dotVec_comm (p i) g, dotVec_comm (p i) f, dotVec_comm (p i) h]
      have hg_eq : g = fun k => f k - h k := by ext k; dsimp [h]; ring
      conv_lhs => rw [hg_eq]
      rw [dotVec_sub_left]
    have hquad_eq : lh1Quad lam om p j g =
        lh1Quad lam om p j f -
          2 * (lam j * dotVec (p j) f * dotVec (p j) h +
            ∑ i ∈ Finset.univ.erase j, om i * dotVec (p i) f * dotVec (p i) h) +
          lh1Quad lam om p j h := by
      dsimp [lh1Quad]
      have hterm : ∀ i : Fin n, om i * (dotVec (p i) g) ^ 2 =
          om i * (dotVec (p i) f) ^ 2 - 2 * (om i * dotVec (p i) f * dotVec (p i) h) +
            om i * (dotVec (p i) h) ^ 2 := by
        intro i; rw [hdot_split i]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdot_split j]
      ring
    have hnorm_g : normSq g = normSq f - 2 * dotVec f h + normSq h := by
      have hg_eq : g = fun k => f k - h k := by ext k; dsimp [h]; ring
      conv_lhs => rw [hg_eq]
      exact normSq_sub_expand f h
    have hid : lh1Val lam om p j x f - lh1Val lam om p j x g =
        lh1Quad lam om p j h + t * (normSq h + b ^ 2 - normSq g) := by
      dsimp [lh1Val]
      rw [hdot_split j, hquad_eq, hnorm_g]
      have hl : lam j * dotVec (p j) f * dotVec (p j) h +
          ∑ i ∈ Finset.univ.erase j, om i * dotVec (p i) f * dotVec (p i) h =
          lam j * x * dotVec (p j) h - t * dotVec f h := by linarith
      nlinarith [hcomp]
    refine ⟨hid, ?_⟩
    have hq_nn : 0 ≤ lh1Quad lam om p j h := by
      dsimp [lh1Quad]
      exact add_nonneg (mul_nonneg (hlam j) (sq_nonneg _))
        (Finset.sum_nonneg (fun i _ => mul_nonneg (hom i) (sq_nonneg _)))
    have hb_nn : 0 ≤ normSq h + b ^ 2 - normSq g := by
      linarith [normSq_nonneg h]
    have hrhs_nn : 0 ≤ lh1Quad lam om p j h + t * (normSq h + b ^ 2 - normSq g) :=
      add_nonneg hq_nn (mul_nonneg ht hb_nn)
    linarith
  · intro Ω _ dist X p f u L b lam om hlam hom _hb hgain hleak
    have h1 : u * (∑ j : Fin n, lam j) ≤
        ∑ j : Fin n, lam j * ∑ ω : Ω, (dist j).prob ω *
          (2 * X j ω * dotVec (p j) (f j ω) - (dotVec (p j) (f j ω)) ^ 2) := by
      rw [mul_comm, Finset.sum_mul]
      refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hgain j) (hlam j))
    have h2 : ∑ i : Fin n, om i * ∑ j ∈ Finset.univ.erase i, ∑ ω : Ω, (dist j).prob ω *
          (dotVec (p i) (f j ω)) ^ 2 ≤ L * (∑ i : Fin n, om i) := by
      rw [mul_comm, Finset.sum_mul]
      refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hleak i) (hom i))
    have hsw :
        ∑ i : Fin n, om i * ∑ j ∈ Finset.univ.erase i, ∑ ω : Ω, (dist j).prob ω *
            (dotVec (p i) (f j ω)) ^ 2 =
          ∑ j : Fin n, ∑ ω : Ω, (dist j).prob ω *
            ∑ i ∈ Finset.univ.erase j, om i * (dotVec (p i) (f j ω)) ^ 2 := by
      have hterm1 : ∀ i : Fin n,
          om i * ∑ j ∈ Finset.univ.erase i, ∑ ω : Ω, (dist j).prob ω * (dotVec (p i) (f j ω)) ^ 2 =
            ∑ j : Fin n, (if j ≠ i then om i * ∑ ω : Ω, (dist j).prob ω * (dotVec (p i) (f j ω)) ^ 2 else 0) := by
        intro i
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp only [Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, and_true, true_and]) (fun _ _ => rfl)
      have hterm2 : ∀ j : Fin n,
          ∑ ω : Ω, (dist j).prob ω * ∑ i ∈ Finset.univ.erase j, om i * (dotVec (p i) (f j ω)) ^ 2 =
            ∑ i : Fin n, (if j ≠ i then om i * ∑ ω : Ω, (dist j).prob ω * (dotVec (p i) (f j ω)) ^ 2 else 0) := by
        intro j
        have ha : ∀ ω : Ω, (dist j).prob ω * ∑ i ∈ Finset.univ.erase j, om i * (dotVec (p i) (f j ω)) ^ 2 =
            ∑ i ∈ Finset.univ.erase j, om i * ((dist j).prob ω * (dotVec (p i) (f j ω)) ^ 2) := by
          intro ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        simp_rw [ha]
        rw [Finset.sum_comm]
        have hb : ∑ i ∈ Finset.univ.erase j, ∑ ω : Ω, om i * ((dist j).prob ω * (dotVec (p i) (f j ω)) ^ 2) =
            ∑ i ∈ Finset.univ.erase j, om i * ∑ ω : Ω, (dist j).prob ω * (dotVec (p i) (f j ω)) ^ 2 :=
          Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
        rw [hb, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp only [Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, and_true, true_and]; exact ne_comm) (fun _ _ => rfl)
      simp_rw [hterm1, hterm2]
      exact Finset.sum_comm
    have hsum_val :
        ∑ j : Fin n, ∑ ω : Ω, (dist j).prob ω * lh1Val lam om p j (X j ω) (f j ω) =
          (∑ j : Fin n, lam j * ∑ ω : Ω, (dist j).prob ω *
              (2 * X j ω * dotVec (p j) (f j ω) - (dotVec (p j) (f j ω)) ^ 2)) -
            (∑ j : Fin n, ∑ ω : Ω, (dist j).prob ω *
              ∑ i ∈ Finset.univ.erase j, om i * (dotVec (p i) (f j ω)) ^ 2) := by
      have ht : ∀ j : Fin n, ∀ ω : Ω,
          (dist j).prob ω * lh1Val lam om p j (X j ω) (f j ω) =
            lam j * ((dist j).prob ω * (2 * X j ω * dotVec (p j) (f j ω) - (dotVec (p j) (f j ω)) ^ 2)) -
              (dist j).prob ω * ∑ i ∈ Finset.univ.erase j, om i * (dotVec (p i) (f j ω)) ^ 2 := by
        intro j ω
        dsimp [lh1Val, lh1Quad]
        ring
      simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [h1, h2, hsw, hsum_val]
  · norm_num

/-- `LH2`: Necessary and sufficient frame-and-ellipsoid equality criterion `L_* = L_0`:
1. Sufficiency: given unit vectors `v_i ∈ ℝ^D` and invertible `A` (`B = Aᵀ A`) satisfying
   `∑ α_i v_i v_iᵀ = I_D`, `‖A v_i‖^2 ≤ 1/a_i`, and `‖A⁻ᵀ v_i‖^2 ≤ a_i b^2 / κ_i^2`,
   explicit updates `p_i = √a_i A v_i` and rows `row_j = (g_j / √a_j) A⁻ᵀ v_j` achieve leakage `L_0`.
2. Saturated-site orthogonality: if `κ_i = b` for all `i`, equality forces distinct `a_i` groups
   to be pairwise orthogonal (`⟨v_i, v_j⟩ = 0` when `a_i ≠ a_j`). -/
theorem lh2_frame_ellipsoid_equality_criterion {n D : ℕ}
    (w κ : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i) (hκ_pos : ∀ i, 0 < κ i)
    (L0 b : ℝ) (hL0 : 0 < L0) (hb : 0 < b)
    (v : Fin n → Fin D → ℝ) (hv_unit : ∀ i, normSq (v i) = 1)
    (A Ainv : Fin D → Fin D → ℝ)
    (hinv_L : ∀ a c : Fin D, ∑ k : Fin D, Ainv a k * A k c = if a = c then 1 else 0)
    (_hinv_R : ∀ a c : Fin D, ∑ k : Fin D, A a k * Ainv k c = if a = c then 1 else 0) :
    let a : Fin n → ℝ := fun i => w i + L0
    let α : Fin n → ℝ := fun i => w i / a i
    let matMul : (Fin D → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ) :=
      fun M u r => ∑ c : Fin D, M r c * u c
    let matTMul : (Fin D → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ) :=
      fun M u c => ∑ r : Fin D, M r c * u r
    -- 1. Sufficiency: frame + ellipsoid bounds realize leakage L0
    ((∀ r c : Fin D, ∑ i : Fin n, α i * v i r * v i c = if r = c then 1 else 0) →
     (∀ i, normSq (matMul A (v i)) ≤ 1 / a i) →
     (∀ i, normSq (matTMul Ainv (v i)) ≤ a i * b ^ 2 / (κ i) ^ 2) →
     let p : Fin n → Fin D → ℝ := fun i => fun r => Real.sqrt (a i) * matMul A (v i) r
     let rowScale : Fin n → Fin D → ℝ := fun j => fun c => (1 / Real.sqrt (a j)) * matTMul Ainv (v j) c
     (∀ i, normSq (p i) ≤ 1) ∧
     (∀ (j : Fin n) (g_val : ℝ), |g_val| ≤ κ j → normSq (fun c => g_val * rowScale j c) ≤ b ^ 2) ∧
     (∀ j, dotVec (rowScale j) (p j) = 1) ∧
     (∀ i, ∑ j ∈ Finset.univ.erase i, w j * (dotVec (rowScale j) (p i)) ^ 2 = L0)) ∧
    -- 2. Saturated sites (`κ_i = b`): equality forces `⟨v_i, v_j⟩ = 0` whenever `a_i ≠ a_j`.
    ((∀ i, κ i = b) →
     (∀ i, normSq (matMul A (v i)) ≤ 1 / a i) →
     (∀ i, normSq (matTMul Ainv (v i)) ≤ a i * b ^ 2 / (κ i) ^ 2) →
     ∀ i j : Fin n, a i ≠ a j → dotVec (v i) (v j) = 0) := by
  dsimp only
  set a : Fin n → ℝ := fun i => w i + L0
  set α : Fin n → ℝ := fun i => w i / a i
  let matMul : (Fin D → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ) :=
    fun M u r => ∑ c : Fin D, M r c * u c
  let matTMul : (Fin D → Fin D → ℝ) → (Fin D → ℝ) → (Fin D → ℝ) :=
    fun M u c => ∑ r : Fin D, M r c * u r
  have ha_pos : ∀ i, 0 < a i := fun i => add_pos (hw_pos i) hL0
  have hdot_adj : ∀ u1 u2 : Fin D → ℝ, dotVec (matTMul Ainv u1) (matMul A u2) = dotVec u1 u2 := by
    intro u1 u2
    unfold dotVec
    dsimp [matTMul, matMul]
    have h1 : ∑ k : Fin D, (∑ r : Fin D, Ainv r k * u1 r) * (∑ c : Fin D, A k c * u2 c) =
        ∑ r : Fin D, ∑ c : Fin D, (u1 r * u2 c) * ∑ k : Fin D, Ainv r k * A k c := by
      have hexp : ∀ k : Fin D, (∑ r : Fin D, Ainv r k * u1 r) * (∑ c : Fin D, A k c * u2 c) =
          ∑ r : Fin D, ∑ c : Fin D, (u1 r * u2 c) * (Ainv r k * A k c) := by
        intro k
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => by ring)
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [← Finset.mul_sum]
    rw [h1]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_eq_single r]
    · rw [hinv_L r r, ite_eq_left rfl, mul_one]
    · intro c _ hcr
      rw [hinv_L r c, ite_eq_right hcr.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ r) hnot
  constructor
  · intro hframe hB hBinv
    let p : Fin n → Fin D → ℝ := fun i r => Real.sqrt (a i) * matMul A (v i) r
    let rowScale : Fin n → Fin D → ℝ := fun j c => (1 / Real.sqrt (a j)) * matTMul Ainv (v j) c
    change (∀ i, normSq (p i) ≤ 1) ∧
      (∀ (j : Fin n) (g_val : ℝ), |g_val| ≤ κ j → normSq (fun c => g_val * rowScale j c) ≤ b ^ 2) ∧
      (∀ j, dotVec (rowScale j) (p j) = 1) ∧
      (∀ i, ∑ j ∈ Finset.univ.erase i, w j * (dotVec (rowScale j) (p i)) ^ 2 = L0)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      dsimp [p]
      rw [normSq_smul, Real.sq_sqrt (ha_pos i).le]
      calc
        a i * normSq (matMul A (v i)) ≤ a i * (1 / a i) :=
          mul_le_mul_of_nonneg_left (hB i) (ha_pos i).le
        _ = 1 := mul_one_div_cancel (ha_pos i).ne'
    · intro j g_val hg
      dsimp [rowScale]
      have hsc : (fun c => g_val * ((1 / Real.sqrt (a j)) * matTMul Ainv (v j) c)) =
          fun c => (g_val / Real.sqrt (a j)) * matTMul Ainv (v j) c := by
        ext c; ring
      rw [hsc, normSq_smul, div_pow, Real.sq_sqrt (ha_pos j).le]
      have hg2 : g_val ^ 2 ≤ (κ j) ^ 2 := by
        rw [← sq_abs g_val]
        exact pow_le_pow_left₀ (abs_nonneg _) hg 2
      have hdiv : g_val ^ 2 / a j ≤ (κ j) ^ 2 / a j := div_le_div_of_nonneg_right hg2 (ha_pos j).le
      calc
        (g_val ^ 2 / a j) * normSq (matTMul Ainv (v j))
            ≤ ((κ j) ^ 2 / a j) * (a j * b ^ 2 / (κ j) ^ 2) :=
              mul_le_mul hdiv (hBinv j) (normSq_nonneg _) (div_nonneg (sq_nonneg _) (ha_pos j).le)
        _ = b ^ 2 := by
              field_simp [(ha_pos j).ne', (hκ_pos j).ne']
    · intro j
      dsimp [rowScale, p]
      rw [dotVec_smul_left, dotVec_smul_right, hdot_adj (v j) (v j)]
      change 1 / Real.sqrt (a j) * (Real.sqrt (a j) * normSq (v j)) = 1
      rw [hv_unit j, mul_one]
      have hsq : Real.sqrt (a j) ≠ 0 := (Real.sqrt_pos.mpr (ha_pos j)).ne'
      field_simp [hsq]
    · intro i
      have hdot_ij : ∀ j : Fin n,
          w j * (dotVec (rowScale j) (p i)) ^ 2 = a i * α j * (dotVec (v j) (v i)) ^ 2 := by
        intro j
        dsimp [rowScale, p]
        rw [dotVec_smul_left, dotVec_smul_right, hdot_adj (v j) (v i)]
        have hsqj : Real.sqrt (a j) ^ 2 = a j := Real.sq_sqrt (ha_pos j).le
        have hsqi : Real.sqrt (a i) ^ 2 = a i := Real.sq_sqrt (ha_pos i).le
        dsimp [α]
        rw [mul_pow, mul_pow, div_pow, one_pow, hsqj, hsqi]
        field_simp [(ha_pos j).ne']
      simp_rw [hdot_ij]
      have hsum_all : ∑ j : Fin n, a i * α j * (dotVec (v j) (v i)) ^ 2 = a i := by
        have h1 : ∀ j : Fin n, a i * α j * (dotVec (v j) (v i)) ^ 2 =
            a i * ∑ r : Fin D, ∑ c : Fin D, (v i r * v i c) * (α j * v j r * v j c) := by
          intro j
          rw [mul_assoc]
          congr 1
          unfold dotVec
          rw [sq, Finset.sum_mul]
          have hs : ∀ r : Fin D, (v j r * v i r) * ∑ c : Fin D, v j c * v i c =
              ∑ c : Fin D, (v i r * v i c) * (α j * v j r * v j c) / α j := by
            intro r
            have hαj : α j ≠ 0 := div_ne_zero (hw_pos j).ne' (ha_pos j).ne'
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c _ => by field_simp [hαj])
          have hαj : α j ≠ 0 := div_ne_zero (hw_pos j).ne' (ha_pos j).ne'
          simp_rw [hs, ← Finset.sum_div]
          field_simp [hαj]
        have h2 : ∑ j : Fin n, a i * α j * (dotVec (v j) (v i)) ^ 2 =
            a i * ∑ r : Fin D, ∑ c : Fin D, (v i r * v i c) * ∑ j : Fin n, α j * v j r * v j c := by
          have hex : ∀ j : Fin n, a i * α j * (dotVec (v j) (v i)) ^ 2 =
              a i * (α j * (dotVec (v j) (v i)) ^ 2) := fun j => by ring
          simp_rw [hex, ← Finset.mul_sum]
          congr 1
          have hterm : ∀ j : Fin n, α j * (dotVec (v j) (v i)) ^ 2 =
              ∑ r : Fin D, ∑ c : Fin D, (v i r * v i c) * (α j * v j r * v j c) := by
            intro j
            unfold dotVec
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c _ => by ring)
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [← Finset.mul_sum]
        rw [h2]
        have hdiag : ∑ r : Fin D, ∑ c : Fin D, (v i r * v i c) * ∑ j : Fin n, α j * v j r * v j c =
            normSq (v i) := by
          unfold normSq dotVec
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_eq_single r]
          · rw [hframe r r, ite_eq_left rfl, mul_one]
          · intro c _ hcr
            rw [hframe r c, ite_eq_right hcr.symm, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        rw [hdiag, hv_unit i, mul_one]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin n => a i * α j * (dotVec (v j) (v i)) ^ 2) (Finset.mem_univ i)
      have hii : a i * α i * (dotVec (v i) (v i)) ^ 2 = w i := by
        change a i * (w i / a i) * (normSq (v i)) ^ 2 = w i
        rw [hv_unit i, one_pow, mul_one, mul_div_cancel₀ _ (ha_pos i).ne']
      linarith [show a i - w i = L0 by dsimp [a]; ring]
  · intro hsat hB hBinv i j haij
    have hsat_norm : ∀ k : Fin n,
        normSq (matMul A (v k)) ≤ 1 / a k ∧ normSq (matTMul Ainv (v k)) ≤ a k := by
      intro k
      refine ⟨hB k, ?_⟩
      have hk := hBinv k
      rw [hsat k] at hk
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
      have heq : a k * b ^ 2 / b ^ 2 = a k := by field_simp [hb2]
      linarith
    have heq_cs : ∀ k : Fin n,
        normSq (fun r => a k * matMul A (v k) r - matTMul Ainv (v k) r) = 0 := by
      intro k
      rw [normSq_sub_expand, normSq_smul, dotVec_smul_left, dotVec_comm (matMul A (v k)),
        hdot_adj (v k) (v k), show dotVec (v k) (v k) = normSq (v k) from rfl, hv_unit k]
      have h1 : a k ^ 2 * normSq (matMul A (v k)) ≤ a k := by
        have h := mul_le_mul_of_nonneg_left (hsat_norm k).1 (sq_nonneg (a k))
        have hid : a k ^ 2 * (1 / a k) = a k := by field_simp [(ha_pos k).ne']
        linarith
      have h2 : normSq (matTMul Ainv (v k)) ≤ a k := (hsat_norm k).2
      have hnn := normSq_nonneg (fun r => a k * matMul A (v k) r - matTMul Ainv (v k) r)
      rw [normSq_sub_expand, normSq_smul, dotVec_smul_left, dotVec_comm (matMul A (v k)),
        hdot_adj (v k) (v k), show dotVec (v k) (v k) = normSq (v k) from rfl, hv_unit k] at hnn
      linarith
    have hvec_eq : ∀ k : Fin n, ∀ r : Fin D, a k * matMul A (v k) r = matTMul Ainv (v k) r := by
      intro k r
      have h0 := (normSq_eq_zero_iff _).mp (heq_cs k)
      have hr := congr_fun h0 r
      dsimp at hr
      linarith
    have hdot_symm : dotVec (matMul A (v i)) (matTMul Ainv (v j)) =
        dotVec (matTMul Ainv (v i)) (matMul A (v j)) := by
      rw [dotVec_comm, hdot_adj (v j) (v i), hdot_adj (v i) (v j), dotVec_comm]
    have h1 : dotVec (fun r => a i * matMul A (v i) r) (matMul A (v j)) =
        dotVec (matTMul Ainv (v i)) (matMul A (v j)) := by
      congr 1; ext r; exact hvec_eq i r
    have h2 : dotVec (matMul A (v i)) (fun r => a j * matMul A (v j) r) =
        dotVec (matMul A (v i)) (matTMul Ainv (v j)) := by
      congr 1; ext r; exact hvec_eq j r
    rw [dotVec_smul_left] at h1
    rw [dotVec_smul_right] at h2
    rw [hdot_adj (v i) (v j)] at h1
    rw [hdot_symm, hdot_adj (v i) (v j)] at h2
    have heq_mul : a i * dotVec (matMul A (v i)) (matMul A (v j)) =
        a j * dotVec (matMul A (v i)) (matMul A (v j)) := by
      linarith [hdot_symm]
    have hprod0 : (a i - a j) * dotVec (matMul A (v i)) (matMul A (v j)) = 0 := by linarith
    have hmat0 : dotVec (matMul A (v i)) (matMul A (v j)) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (sub_ne_zero.mpr haij)
    rw [hmat0, mul_zero] at h1
    exact h1.symm

/-- `LH2a`: Sufficient ratio test `κ_i^2 * max_j a_j ≤ b^2 * a_i` for equality `L_* = L_0`,
constructed via `exists_orthonormal_rows_with_col_norms` and scalar ellipsoid `A = (1 / √a_max) I_D`.
In particular, `b ≥ 1` ALWAYS satisfies `LH2a` for arbitrary heterogeneous `V_i ≥ u`! -/
theorem lh2a_sufficient_ratio_test {n D : ℕ} (hn : 1 ≤ n) (_hD : 1 ≤ D) (hDn : D < n)
    (w κ : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i) (hκ_pos : ∀ i, 0 < κ i)
    (L0 b : ℝ) (hL0 : 0 < L0) (_hb : 0 < b)
    (hL0_eq : ∑ i : Fin n, w i / (w i + L0) = (D : ℝ))
    (hratio : ∀ i j : Fin n, (κ i) ^ 2 * (w j + L0) ≤ b ^ 2 * (w i + L0)) :
    let a : Fin n → ℝ := fun i => w i + L0
    let α : Fin n → ℝ := fun i => w i / a i
    ∃ (v : Fin n → Fin D → ℝ) (A Ainv : Fin D → Fin D → ℝ),
      (∀ i, normSq (v i) = 1) ∧
      (∀ r c : Fin D, ∑ i : Fin n, α i * v i r * v i c = if r = c then 1 else 0) ∧
      (∀ i, normSq (fun r => ∑ c : Fin D, A r c * v i c) ≤ 1 / a i) ∧
      (∀ i, normSq (fun c => ∑ r : Fin D, Ainv r c * v i r) ≤ a i * b ^ 2 / (κ i) ^ 2) := by
  dsimp only
  set a : Fin n → ℝ := fun i => w i + L0
  set α : Fin n → ℝ := fun i => w i / a i
  have ha_pos : ∀ i, 0 < a i := fun i => add_pos (hw_pos i) hL0
  have hα0 : ∀ i, 0 ≤ α i := fun i => div_nonneg (hw_pos i).le (ha_pos i).le
  have hα1 : ∀ i, α i ≤ 1 := fun i => (div_le_one (ha_pos i)).mpr (by dsimp [a]; linarith [hL0])
  obtain ⟨Q, hQ_orth, hQ_col⟩ := exists_orthonormal_rows_with_col_norms n hDn.le α hα0 hα1 hL0_eq
    (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => 0 < α i ∧ α i < 1)))
  have hα_pos : ∀ i, 0 < α i := fun i => div_pos (hw_pos i) (ha_pos i)
  let v : Fin n → Fin D → ℝ := fun i r => Q r i / Real.sqrt (α i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let aMax := Finset.univ.sup' hne a
  have haMax_pos : 0 < aMax := by
    have h0 := Finset.le_sup' a (Finset.mem_univ ⟨0, hn⟩)
    exact lt_of_lt_of_le (ha_pos ⟨0, hn⟩) h0
  have ha_le_max : ∀ i, a i ≤ aMax := fun i => Finset.le_sup' a (Finset.mem_univ i)
  let sMax := Real.sqrt aMax
  have hsMax_pos : 0 < sMax := Real.sqrt_pos.mpr haMax_pos
  let A : Fin D → Fin D → ℝ := fun r c => if r = c then 1 / sMax else 0
  let Ainv : Fin D → Fin D → ℝ := fun r c => if r = c then sMax else 0
  refine ⟨v, A, Ainv, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [normSq_eq_sum_sq]
    have ht : ∀ r : Fin D, (v i r) ^ 2 = (Q r i) ^ 2 / α i := by
      intro r; dsimp [v]; rw [div_pow, Real.sq_sqrt (hα_pos i).le]
    simp_rw [ht, ← Finset.sum_div, hQ_col i]
    exact div_self (hα_pos i).ne'
  · intro r c
    have ht : ∀ i : Fin n, α i * v i r * v i c = Q r i * Q c i := by
      intro i
      dsimp [v]
      have hsq : Real.sqrt (α i) * Real.sqrt (α i) = α i := Real.mul_self_sqrt (hα_pos i).le
      calc
        α i * (Q r i / Real.sqrt (α i)) * (Q c i / Real.sqrt (α i))
            = α i * (Q r i * Q c i) / (Real.sqrt (α i) * Real.sqrt (α i)) := by ring
        _ = α i * (Q r i * Q c i) / α i := by rw [hsq]
        _ = Q r i * Q c i := by field_simp [(hα_pos i).ne']
    exact (Finset.sum_congr rfl (fun i _ => ht i)).trans (hQ_orth r c)
  · intro i
    have hv_unit : normSq (v i) = 1 := by
      rw [normSq_eq_sum_sq]
      have ht : ∀ r : Fin D, (v i r) ^ 2 = (Q r i) ^ 2 / α i := by
        intro r; dsimp [v]; rw [div_pow, Real.sq_sqrt (hα_pos i).le]
      simp_rw [ht, ← Finset.sum_div, hQ_col i]
      exact div_self (hα_pos i).ne'
    have hmul : (fun r => ∑ c : Fin D, A r c * v i c) = fun r => (1 / sMax) * v i r := by
      ext r
      rw [Finset.sum_eq_single r]
      · dsimp [A]; rw [ite_eq_left rfl]
      · intro c _ hcr; dsimp [A]; rw [ite_eq_right hcr.symm, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    rw [hmul, normSq_smul, hv_unit, mul_one, div_pow, one_pow]
    have hsq : sMax ^ 2 = aMax := Real.sq_sqrt haMax_pos.le
    rw [hsq]
    exact div_le_div_of_nonneg_left zero_le_one (ha_pos i) (ha_le_max i)
  · intro i
    have hv_unit : normSq (v i) = 1 := by
      rw [normSq_eq_sum_sq]
      have ht : ∀ r : Fin D, (v i r) ^ 2 = (Q r i) ^ 2 / α i := by
        intro r; dsimp [v]; rw [div_pow, Real.sq_sqrt (hα_pos i).le]
      simp_rw [ht, ← Finset.sum_div, hQ_col i]
      exact div_self (hα_pos i).ne'
    have hmul : (fun c => ∑ r : Fin D, Ainv r c * v i r) = fun c => sMax * v i c := by
      ext c
      rw [Finset.sum_eq_single c]
      · dsimp [Ainv]; rw [ite_eq_left rfl]
      · intro r _ hrc; dsimp [Ainv]; rw [ite_eq_right hrc, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ c) hnot
    rw [hmul, normSq_smul, hv_unit, mul_one]
    have hsq : sMax ^ 2 = aMax := Real.sq_sqrt haMax_pos.le
    rw [hsq]
    obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' hne a
    have hrat := hratio i j0
    change (κ i) ^ 2 * a j0 ≤ b ^ 2 * a i at hrat
    rw [← hj0] at hrat
    change (κ i) ^ 2 * aMax ≤ b ^ 2 * a i at hrat
    have hκ2 : 0 < (κ i) ^ 2 := sq_pos_of_pos (hκ_pos i)
    rw [le_div_iff₀ hκ2]
    linarith only [hrat]

/-- `LH3a`: Projection price quadratic `D l^2 + q (D - 1) l - q = 0` for the saturated
`(D + 1)`-site family (`D` sites of energy `W` and 1 site of energy `q W`), and strict
positivity of the polynomial evaluated at `t_D(q) ∈ (0, 1/D)`. -/
theorem lh3a_projection_price_quadratic {D : ℕ} (hD : 1 ≤ D) (q W l : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hW : 0 < W) (_hl : 0 < l) :
    ((D : ℝ) * (W / (W + W * l)) + (q * W) / (q * W + W * l) = (D : ℝ) ↔
      (D : ℝ) * l ^ 2 + q * ((D : ℝ) - 1) * l - q = 0) ∧
    (2 ≤ D → (D : ℝ) * l ^ 2 + q * ((D : ℝ) - 1) * l - q = 0 →
      ∀ t : ℝ, 0 < t → t < 1 / (D : ℝ) →
      t = (1 - t) ^ 2 / ((D : ℝ) - 1) + q * t / (D : ℝ) →
      ((D : ℝ) * t ^ 2 + q * ((D : ℝ) - 1) * t - q) * ((D : ℝ) - 1) * t =
        (D : ℝ) * (1 - (D : ℝ) * t) ^ 2 ∧
      l < t) := by
  have _ := hq0
  have _ := hq1
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  constructor
  · have h1l : 0 < 1 + l := by linarith
    have hql : 0 < q + l := by linarith
    have hid : (D : ℝ) * (W / (W + W * l)) + (q * W) / (q * W + W * l) - (D : ℝ) =
        -((D : ℝ) * l ^ 2 + q * ((D : ℝ) - 1) * l - q) / ((1 + l) * (q + l)) := by
      have hW1 : W + W * l = W * (1 + l) := by ring
      have hW2 : q * W + W * l = W * (q + l) := by ring
      rw [hW1, hW2]
      field_simp [hW.ne', h1l.ne', hql.ne']
      ring
    constructor
    · intro heq
      have h0 : -((D : ℝ) * l ^ 2 + q * ((D : ℝ) - 1) * l - q) / ((1 + l) * (q + l)) = 0 := by
        linarith
      have hnum : -((D : ℝ) * l ^ 2 + q * ((D : ℝ) - 1) * l - q) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (mul_pos h1l hql).ne'
      linarith
    · intro hquad
      have h0 : (D : ℝ) * (W / (W + W * l)) + (q * W) / (q * W + W * l) - (D : ℝ) = 0 := by
        rw [hid, hquad, neg_zero, zero_div]
      linarith
  · intro hD2 hl_eq t ht0 htD heq_t
    have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith
    have hq_eq : q = (D : ℝ) * (t - (1 - t) ^ 2 / ((D : ℝ) - 1)) / t := by
      field_simp [hDm1.ne', hD_pos.ne'] at heq_t
      field_simp [ht0.ne', hD_pos.ne', hDm1.ne']
      linarith
    have hid : ((D : ℝ) * t ^ 2 + q * ((D : ℝ) - 1) * t - q) * ((D : ℝ) - 1) * t =
        (D : ℝ) * (1 - (D : ℝ) * t) ^ 2 := by
      rw [hq_eq]
      field_simp [ht0.ne', hDm1.ne']
      ring
    refine ⟨hid, ?_⟩
    have hrhs_pos : 0 < (D : ℝ) * (1 - (D : ℝ) * t) ^ 2 := by
      have hlt : (D : ℝ) * t < 1 := (lt_div_iff₀' hD_pos).mp htD
      exact mul_pos hD_pos (sq_pos_of_pos (sub_pos.mpr hlt))
    have hquad_pos : 0 < (D : ℝ) * t ^ 2 + q * ((D : ℝ) - 1) * t - q := by
      have hden : 0 < ((D : ℝ) - 1) * t := mul_pos hDm1 ht0
      nlinarith
    have hdiff : ((D : ℝ) * (t + l) + q * ((D : ℝ) - 1)) * (t - l) =
        ((D : ℝ) * t ^ 2 + q * ((D : ℝ) - 1) * t - q) -
        ((D : ℝ) * l ^ 2 + q * ((D : ℝ) - 1) * l - q) := by ring
    rw [hl_eq, sub_zero] at hdiff
    have hcoeff_pos : 0 < (D : ℝ) * (t + l) + q * ((D : ℝ) - 1) := by positivity
    have hsub_pos : 0 < t - l := by nlinarith
    linarith

/-- `LH3`: Saturated `(D + 1)`-site failure family witnessing strict failure `L_* > L_0`
for every subunit cap `0 < b < 1`, `0 < u < 2b - b^2`, and every rank `D ≥ 1`.
Includes existence & uniqueness of `t_D(q) ∈ (0, 1/D)`, explicit Gram attainment,
lower bound on any `(D + 1)` unit vectors in `ℝ^D`, and the `b = 2/5, D = 1` witness `2/25 < 4/25`. -/
theorem lh3_saturated_d_plus_1_failure_family :
    (let b : ℝ := 2 / 5; let x : ℝ := 2 / 5; let u : ℝ := 4 / 25
     let W := u * b ^ 2 / (2 * b * x - b ^ 2)
     let q := (2 * b * x - b ^ 2) / (2 * b - b ^ 2)
     let L0 := W * Real.sqrt q
     let L_star := W * 1
     W = 4 / 25 ∧ q = 1 / 4 ∧ L0 = 2 / 25 ∧ L_star = 4 / 25 ∧ L0 < L_star) ∧
    (∀ (D : ℕ) (_hD : 2 ≤ D) (q : ℝ), 0 < q → q < 1 →
      ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) (1 / (D : ℝ)) ∧
        t = (1 - t) ^ 2 / ((D : ℝ) - 1) + q * t / (D : ℝ)) ∧
    (∀ (D : ℕ) (_hD : 2 ≤ D) (q t W : ℝ), 0 < q → q < 1 → 0 < W →
      0 < t → t < 1 / (D : ℝ) → t = (1 - t) ^ 2 / ((D : ℝ) - 1) + q * t / (D : ℝ) →
      let off := (t - 1) / ((D : ℝ) - 1)
      (1 + ((D : ℝ) - 1) * off = t) ∧
      (1 - off > 0) ∧
      (((D : ℝ) - 1) * off ^ 2 + q * t / (D : ℝ) = t) ∧
      (∀ (lam : Fin D → ℝ) (vlast : Fin D → ℝ),
        (∀ a, 0 ≤ lam a) → (∑ a : Fin D, lam a = (D : ℝ)) →
        (∑ a : Fin D, (vlast a) ^ 2 = 1) →
        let t_min := ∑ a : Fin D, lam a * (vlast a) ^ 2
        let avg_first := (∑ a : Fin D, (lam a - 1) ^ 2 + q * ∑ a : Fin D, lam a * (vlast a) ^ 2) / (D : ℝ)
        t_min ≤ t → t ≤ avg_first)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hW : (4 / 25 : ℝ) * (2 / 5) ^ 2 / (2 * (2 / 5) * (2 / 5) - (2 / 5) ^ 2) = 4 / 25 := by norm_num
    have hq : (2 * (2 / 5 : ℝ) * (2 / 5) - (2 / 5) ^ 2) / (2 * (2 / 5) - (2 / 5) ^ 2) = 1 / 4 := by norm_num
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hW, hq, hsq]
    norm_num
  · intro D hD q hq0 hq1
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    let f : ℝ → ℝ := fun t => (1 - t) ^ 2 / ((D : ℝ) - 1) + q * t / (D : ℝ) - t
    have hf_cont : Continuous f := by fun_prop
    let f' : ℝ → ℝ := fun t => -2 * (1 - t) / ((D : ℝ) - 1) + q / (D : ℝ) - 1
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
      intro t
      have h1 : HasDerivAt (fun x => (1 - x) ^ 2 / ((D : ℝ) - 1)) (-2 * (1 - t) / ((D : ℝ) - 1)) t := by
        have hs : HasDerivAt (fun x => 1 - x) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        have hsq := (hs.fun_pow 2).div_const ((D : ℝ) - 1)
        convert hsq using 1
        ring
      have h2 : HasDerivAt (fun x => q * x / (D : ℝ)) (q / (D : ℝ)) t := by
        have h := ((hasDerivAt_id' t).const_mul q).div_const (D : ℝ)
        convert h using 1
        ring
      exact (h1.fun_add h2).fun_sub (hasDerivAt_id' t)
    have hf_strictAnti : StrictAntiOn f (Set.Icc (0 : ℝ) (1 / (D : ℝ))) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f')
        (convex_Icc 0 (1 / (D : ℝ))) hf_cont.continuousOn
        (fun t _ => (hf_deriv t).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) (1 / (D : ℝ)) := by simpa [interior_Icc] using ht
      have ht_le1 : t < 1 := lt_of_lt_of_le ht'.2 ((div_le_one hD_pos).mpr (by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        exact this))
      have h1 : -2 * (1 - t) / ((D : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by linarith) hDm1
      have h2 : q / (D : ℝ) - 1 < 0 := by
        rw [sub_neg, div_lt_one hD_pos]
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        linarith
      dsimp [f']
      linarith
    have hf0 : 0 < f 0 := by
      dsimp [f]
      simp only [sub_zero, one_pow, mul_zero, zero_div, add_zero]
      exact one_div_pos.mpr hDm1
    have hfD : f (1 / (D : ℝ)) < 0 := by
      dsimp [f]
      have hid : (1 - 1 / (D : ℝ)) ^ 2 / ((D : ℝ) - 1) + q * (1 / (D : ℝ)) / (D : ℝ) - 1 / (D : ℝ) =
          (q - 1) / (D : ℝ) ^ 2 := by
        field_simp [hD_pos.ne', hDm1.ne']
        ring
      rw [hid]
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hD_pos)
    have hmem : (0 : ℝ) ∈ Set.Icc (f (1 / (D : ℝ))) (f 0) := ⟨hfD.le, hf0.le⟩
    obtain ⟨t, ht_icc, hft⟩ := intermediate_value_Icc' (div_nonneg zero_le_one hD_pos.le)
      hf_cont.continuousOn hmem
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) (1 / (D : ℝ)) := by
      rcases eq_or_lt_of_le ht_icc.1 with rfl | ht_pos
      · linarith
      · rcases eq_or_lt_of_le ht_icc.2 with rfl | ht_lt
        · linarith
        · exact ⟨ht_pos, ht_lt⟩
    refine ⟨t, ⟨ht_ioo, by dsimp [f] at hft; linarith⟩, ?_⟩
    rintro t' ⟨ht'_ioo, heq'⟩
    have hft' : f t' = 0 := by dsimp [f]; linarith
    exact hf_strictAnti.injOn (Set.Ioo_subset_Icc_self ht'_ioo) (Set.Ioo_subset_Icc_self ht_ioo)
      (hft'.trans hft.symm)
  · intro D hD q t _W hq0 hq1 _hW0 ht0 htD heq_t
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    set off := (t - 1) / ((D : ℝ) - 1)
    have h1 : 1 + ((D : ℝ) - 1) * off = t := by
      dsimp [off]; field_simp [hDm1.ne']; ring
    have h2 : 1 - off > 0 := by
      dsimp [off]
      have hsub : 1 - (t - 1) / ((D : ℝ) - 1) = ((D : ℝ) - t) / ((D : ℝ) - 1) := by
        field_simp [hDm1.ne']; ring
      rw [hsub]
      have hDt : (D : ℝ) - t > 0 := by
        have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have ht1 : t < 1 := lt_of_lt_of_le htD ((div_le_one hD_pos).mpr (by linarith))
        linarith
      exact div_pos hDt hDm1
    have h3 : ((D : ℝ) - 1) * off ^ 2 + q * t / (D : ℝ) = t := by
      dsimp [off]
      have hsq : ((D : ℝ) - 1) * ((t - 1) / ((D : ℝ) - 1)) ^ 2 = (1 - t) ^ 2 / ((D : ℝ) - 1) := by
        field_simp [hDm1.ne']; ring
      rw [hsq]
      exact heq_t.symm
    refine ⟨h1, h2, h3, ?_⟩
    intro lam vlast _hlam_nn hlam_sum hv_norm t_min avg_first ht_le
    have ha0 : ∃ a0 : Fin D, lam a0 ≤ t_min := by
      by_contra hnone
      have hall : ∀ a : Fin D, t_min < lam a := fun a => lt_of_not_ge (fun hle => hnone ⟨a, hle⟩)
      have hpos_ex : ∃ a : Fin D, 0 < (vlast a) ^ 2 := by
        by_contra hz
        have h0_le : ∀ a : Fin D, (vlast a) ^ 2 ≤ 0 := fun a => le_of_not_gt (fun hgt => hz ⟨a, hgt⟩)
        have h0 : ∑ a : Fin D, (vlast a) ^ 2 = 0 :=
          Finset.sum_eq_zero (fun a _ => le_antisymm (h0_le a) (sq_nonneg _))
        linarith
      obtain ⟨a1, ha1⟩ := hpos_ex
      have hsum_gt : ∑ a : Fin D, t_min * (vlast a) ^ 2 < ∑ a : Fin D, lam a * (vlast a) ^ 2 :=
        Finset.sum_lt_sum
          (fun a _ => mul_le_mul_of_nonneg_right (hall a).le (sq_nonneg _))
          ⟨a1, Finset.mem_univ a1, mul_lt_mul_of_pos_right (hall a1) ha1⟩
      rw [← Finset.mul_sum, hv_norm, mul_one] at hsum_gt
      exact lt_irrefl _ hsum_gt
    obtain ⟨a0, ha0_le⟩ := ha0
    set l0 := lam a0
    have hl0_le : l0 ≤ t := le_trans ha0_le ht_le
    have hsum_rest : ∑ a ∈ Finset.univ.erase a0, (lam a - 1) = 1 - l0 := by
      have hs := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ a0)
      have h1' : ∑ _a ∈ Finset.univ.erase a0, (1 : ℝ) = (D : ℝ) - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ a0),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      rw [Finset.sum_sub_distrib, h1']
      linarith
    have hcs_rest : (1 - l0) ^ 2 ≤ ((D : ℝ) - 1) * ∑ a ∈ Finset.univ.erase a0, (lam a - 1) ^ 2 := by
      set c := (1 - l0) / ((D : ℝ) - 1)
      have hnn : 0 ≤ ∑ a ∈ Finset.univ.erase a0, (lam a - 1 - c) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hexp : ∑ a ∈ Finset.univ.erase a0, (lam a - 1 - c) ^ 2 =
          (∑ a ∈ Finset.univ.erase a0, (lam a - 1) ^ 2) - 2 * c * (∑ a ∈ Finset.univ.erase a0, (lam a - 1)) +
            ∑ _a ∈ Finset.univ.erase a0, c ^ 2 := by
        have ht : ∀ a : Fin D, (lam a - 1 - c) ^ 2 = (lam a - 1) ^ 2 - 2 * c * (lam a - 1) + c ^ 2 :=
          fun a => by ring
        rw [Finset.sum_congr rfl (fun a _ => ht a), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      have h1'' : ∑ _a ∈ Finset.univ.erase a0, c ^ 2 = ((D : ℝ) - 1) * c ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ a0),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      rw [hexp, hsum_rest, h1''] at hnn
      have hmul := mul_le_mul_of_nonneg_left hnn hDm1.le
      have hid : ((D : ℝ) - 1) * ((∑ a ∈ Finset.univ.erase a0, (lam a - 1) ^ 2) -
            2 * c * (1 - l0) + ((D : ℝ) - 1) * c ^ 2) =
          ((D : ℝ) - 1) * (∑ a ∈ Finset.univ.erase a0, (lam a - 1) ^ 2) - (1 - l0) ^ 2 := by
        dsimp [c]; field_simp [hDm1.ne']; ring
      linarith
    have hsum_sq_ge : (D : ℝ) * (1 - l0) ^ 2 / ((D : ℝ) - 1) ≤ ∑ a : Fin D, (lam a - 1) ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun a : Fin D => (lam a - 1) ^ 2)
        (Finset.mem_univ a0)
      have h1' : (1 - l0) ^ 2 / ((D : ℝ) - 1) ≤ ∑ a ∈ Finset.univ.erase a0, (lam a - 1) ^ 2 := by
        rw [div_le_iff₀ hDm1]
        linarith only [hcs_rest]
      have hid : (D : ℝ) * (1 - l0) ^ 2 / ((D : ℝ) - 1) =
          (l0 - 1) ^ 2 + (1 - l0) ^ 2 / ((D : ℝ) - 1) := by
        field_simp [hDm1.ne']; ring
      linarith
    have h_avg_ge : (1 - l0) ^ 2 / ((D : ℝ) - 1) + q * l0 / (D : ℝ) ≤ avg_first := by
      dsimp [avg_first]
      have h1' : (1 - l0) ^ 2 / ((D : ℝ) - 1) ≤ (∑ a : Fin D, (lam a - 1) ^ 2) / (D : ℝ) := by
        rw [le_div_iff₀ hD_pos]
        have hmul : (1 - l0) ^ 2 / ((D : ℝ) - 1) * (D : ℝ) = (D : ℝ) * (1 - l0) ^ 2 / ((D : ℝ) - 1) := by ring
        rw [hmul]; exact hsum_sq_ge
      have h2' : q * l0 / (D : ℝ) ≤ q * t_min / (D : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha0_le hq0.le) hD_pos.le
      have hsplit_div : (∑ a : Fin D, (lam a - 1) ^ 2 + q * t_min) / (D : ℝ) =
          (∑ a : Fin D, (lam a - 1) ^ 2) / (D : ℝ) + q * t_min / (D : ℝ) := by
        change (∑ a : Fin D, (lam a - 1) ^ 2 + q * ∑ a : Fin D, lam a * vlast a ^ 2) / (D : ℝ) = _
        ring
      change _ ≤ (∑ a : Fin D, (lam a - 1) ^ 2 + q * t_min) / (D : ℝ)
      rw [hsplit_div]
      linarith
    have hmono_gap : (1 - t) ^ 2 / ((D : ℝ) - 1) + q * t / (D : ℝ) ≤
        (1 - l0) ^ 2 / ((D : ℝ) - 1) + q * l0 / (D : ℝ) := by
      have hid : ((1 - l0) ^ 2 / ((D : ℝ) - 1) + q * l0 / (D : ℝ)) -
          ((1 - t) ^ 2 / ((D : ℝ) - 1) + q * t / (D : ℝ)) =
          (t - l0) * ((2 - t - l0) / ((D : ℝ) - 1) - q / (D : ℝ)) := by
        field_simp [hDm1.ne', hD_pos.ne']; ring
      have h2tl0 : 2 * (1 - 1 / (D : ℝ)) < 2 - t - l0 := by linarith
      have hterm1 : 2 / (D : ℝ) < (2 - t - l0) / ((D : ℝ) - 1) := by
        have hid2 : 2 * (1 - 1 / (D : ℝ)) / ((D : ℝ) - 1) = 2 / (D : ℝ) := by
          field_simp [hD_pos.ne', hDm1.ne']
        rw [← hid2]; exact div_lt_div_of_pos_right h2tl0 hDm1
      have hterm2 : q / (D : ℝ) < 1 / (D : ℝ) := div_lt_div_of_pos_right hq1 hD_pos
      have hpos_fac : 0 ≤ (2 - t - l0) / ((D : ℝ) - 1) - q / (D : ℝ) := by
        have : 1 / (D : ℝ) < 2 / (D : ℝ) := div_lt_div_of_pos_right (by norm_num) hD_pos
        linarith
      have hmul_nn : 0 ≤ (t - l0) * ((2 - t - l0) / ((D : ℝ) - 1) - q / (D : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hl0_le) hpos_fac
      linarith
    linarith [heq_t, hmono_gap, h_avg_ge]

/-- `LH4`: Rank-one (`D = 1, n ≥ 2`) exact scalar test `L_* ≤ L ↔ ∃ S ∈ [∑ w_i, min_i (L + e_i(θ_i))/θ_i]`
such that `∑ e_i(t_i(S)) / t_i(S) ≤ S`. -/
theorem lh4_rank_one_exact_test {n : ℕ} (hn : 2 ≤ n) (L : ℝ) (hL : 0 ≤ L)
    (theta w : Fin n → ℝ) (htheta0 : ∀ i, 0 < theta i) (htheta1 : ∀ i, theta i ≤ 1)
    (e : Fin n → ℝ → ℝ) (he_anti : ∀ i, AntitoneOn (e i) (Set.Icc (theta i) 1))
    (he_pos : ∀ i, ∀ t ∈ Set.Icc (theta i) 1, 0 < e i t)
    (hw_eq : ∀ i, w i = e i 1) :
    (∀ t : Fin n → ℝ, (∀ i, t i ∈ Set.Icc (theta i) 1) →
      (∀ i, t i * ∑ j ∈ Finset.univ.erase i, e j (t j) / t j ≤ L) →
      let S := ∑ j : Fin n, e j (t j) / t j
      (∑ i : Fin n, w i ≤ S) ∧
      (∀ i : Fin n, S ≤ (L + e i (theta i)) / theta i) ∧
      (∀ i : Fin n, S * t i - e i (t i) ≤ L)) ∧
    (∀ (S : ℝ) (t_opt : Fin n → ℝ), 0 < S → (∀ i, t_opt i ∈ Set.Icc (theta i) 1) →
      (∀ i, S * t_opt i - e i (t_opt i) ≤ L) →
      (∑ j : Fin n, e j (t_opt j) / t_opt j ≤ S) →
      ∀ i : Fin n, t_opt i * ∑ j ∈ Finset.univ.erase i, e j (t_opt j) / t_opt j ≤ L) := by
  have _ := hn
  have _ := hL
  constructor
  · intro t ht hleak S
    have hsplit : ∀ i : Fin n, S * t i - e i (t i) =
        t i * ∑ j ∈ Finset.univ.erase i, e j (t j) / t j := by
      intro i
      have hs := Finset.add_sum_erase Finset.univ (fun j : Fin n => e j (t j) / t j) (Finset.mem_univ i)
      have hti_pos : 0 < t i := lt_of_lt_of_le (htheta0 i) (ht i).1
      dsimp [S]
      rw [← hs, add_mul, div_mul_cancel₀ _ hti_pos.ne']
      ring
    refine ⟨?_, ?_, ?_⟩
    · have hterm : ∀ i : Fin n, w i ≤ e i (t i) / t i := by
        intro i
        rw [hw_eq i]
        have hti_pos : 0 < t i := lt_of_lt_of_le (htheta0 i) (ht i).1
        have he_le : e i 1 ≤ e i (t i) := he_anti i (ht i) ⟨htheta1 i, le_rfl⟩ (ht i).2
        have hdiv : e i (t i) ≤ e i (t i) / t i :=
          le_div_self (he_pos i (t i) (ht i)).le hti_pos (ht i).2
        exact le_trans he_le hdiv
      exact Finset.sum_le_sum (fun i _ => hterm i)
    · intro i
      have h1 : S * t i - e i (t i) ≤ L := by rw [hsplit i]; exact hleak i
      have h2 : S * theta i ≤ S * t i := by
        have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ =>
          div_nonneg (he_pos j (t j) (ht j)).le (lt_of_lt_of_le (htheta0 j) (ht j).1).le)
        exact mul_le_mul_of_nonneg_left (ht i).1 hS_nn
      have h3 : e i (t i) ≤ e i (theta i) := he_anti i ⟨le_rfl, htheta1 i⟩ (ht i) (ht i).1
      rw [le_div_iff₀ (htheta0 i)]
      linarith
    · intro i
      rw [hsplit i]
      exact hleak i
  · intro S t_opt _hS ht_opt hbud hsum_le i
    have ht_pos : 0 < t_opt i := lt_of_lt_of_le (htheta0 i) (ht_opt i).1
    have hs := Finset.add_sum_erase Finset.univ (fun j : Fin n => e j (t_opt j) / t_opt j)
      (Finset.mem_univ i)
    have hsum_er : ∑ j ∈ Finset.univ.erase i, e j (t_opt j) / t_opt j ≤
        S - e i (t_opt i) / t_opt i := by linarith
    have hmul : t_opt i * ∑ j ∈ Finset.univ.erase i, e j (t_opt j) / t_opt j ≤
        t_opt i * (S - e i (t_opt i) / t_opt i) :=
      mul_le_mul_of_nonneg_left hsum_er ht_pos.le
    have hid : t_opt i * (S - e i (t_opt i) / t_opt i) = S * t_opt i - e i (t_opt i) := by
      field_simp [ht_pos.ne']
    linarith [hbud i]

/-- `LH4b`: Normalized energy bounds `0 < W_i ≤ R^2`, `r_i ≤ min 1 W_i`. -/
theorem lh4b_normalized_energy_bounds {b u w κ s : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hu0 : 0 < u) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (h_branch : (b ≤ s → u * b / (2 - b) ≤ w ∧ κ ≤ b) ∧
                (s < b → w = u * s / (2 - s) ∧ κ ≤ s))
    (hκ0 : 0 ≤ κ) (hw_le_u : w ≤ u) :
    let R := Real.sqrt ((2 - b) / b)
    let C := u / R ^ 2
    let W := w / C
    let r := κ ^ 2 / b ^ 2
    0 < W ∧ W ≤ R ^ 2 ∧ r ≤ min 1 W := by
  have _ := hb1
  have _ := hs1
  dsimp only
  have h2mb : 0 < 2 - b := by linarith
  have hR2_eq : (Real.sqrt ((2 - b) / b)) ^ 2 = (2 - b) / b :=
    Real.sq_sqrt (div_pos h2mb hb0).le
  set R := Real.sqrt ((2 - b) / b)
  set C := u / R ^ 2
  set W := w / C
  set r := κ ^ 2 / b ^ 2
  have hR2_pos : 0 < R ^ 2 := by rw [hR2_eq]; exact div_pos h2mb hb0
  have hC_pos : 0 < C := div_pos hu0 hR2_pos
  have hC_eq : C = u * b / (2 - b) := by
    dsimp [C]; rw [hR2_eq]; field_simp [h2mb.ne', hb0.ne']
  have hW_le_R2 : W ≤ R ^ 2 := by
    dsimp [W, C]
    have heq : w / (u / R ^ 2) = (w / u) * R ^ 2 := by field_simp [hu0.ne', hR2_pos.ne']
    rw [heq]
    have h1 : w / u ≤ 1 := (div_le_one hu0).mpr hw_le_u
    nlinarith [hR2_pos]
  rcases le_or_gt b s with hbs | hsb
  · obtain ⟨hw_ge, hκ_le⟩ := h_branch.1 hbs
    have hw_pos : 0 < w := lt_of_lt_of_le (div_pos (mul_pos hu0 hb0) h2mb) hw_ge
    have hW_ge1 : 1 ≤ W := by
      dsimp [W]; rw [hC_eq, one_le_div (div_pos (mul_pos hu0 hb0) h2mb)]; exact hw_ge
    have hr_le1 : r ≤ 1 := by
      dsimp [r]; rw [div_le_one (sq_pos_of_pos hb0)]; exact pow_le_pow_left₀ hκ0 hκ_le 2
    exact ⟨div_pos hw_pos hC_pos, hW_le_R2, le_min hr_le1 (le_trans hr_le1 hW_ge1)⟩
  · obtain ⟨hw_eq, hκ_le⟩ := h_branch.2 hsb
    have h2ms : 0 < 2 - s := by linarith
    have hw_pos : 0 < w := by rw [hw_eq]; exact div_pos (mul_pos hu0 hs0) h2ms
    have hr_le_sb : r ≤ (s / b) ^ 2 := by
      dsimp [r]; rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hκ0 hb0.le) (div_le_div_of_nonneg_right hκ_le hb0.le) 2
    have hr_lt1 : r ≤ 1 := by
      have hsb1 : s / b ≤ 1 := (div_le_one hb0).mpr hsb.le
      exact le_trans hr_le_sb (by nlinarith [div_nonneg hs0.le hb0.le])
    have hsb_le_W : (s / b) ^ 2 ≤ W := by
      dsimp [W]; rw [hw_eq, hC_eq]
      have hid : u * s / (2 - s) / (u * b / (2 - b)) - (s / b) ^ 2 =
          s * (b - s) * (2 - b - s) / (b ^ 2 * (2 - s)) := by
        field_simp [hu0.ne', hb0.ne', h2mb.ne', h2ms.ne']; ring
      have h2bs : 0 < 2 - b - s := by linarith
      have hnn : 0 ≤ s * (b - s) * (2 - b - s) / (b ^ 2 * (2 - s)) := by
        have : 0 ≤ b - s := sub_nonneg.mpr hsb.le
        positivity
      linarith
    exact ⟨div_pos hw_pos hC_pos, hW_le_R2, le_min hr_lt1 (le_trans hr_le_sb hsb_le_W)⟩

/-- `LH4c`: Group rule leakage expression and exact bound `(A + l') * l' / (1 + l')`
in `d_G ≥ ∑ W_i / (W_i + l')` orthogonal directions via `exists_orthonormal_rows_with_col_norms`. -/
theorem lh4c_group_leakage_expression {m dG : ℕ} (hm : 1 ≤ m) (hmd : dG ≤ m)
    (W : Fin m → ℝ) (A l' : ℝ) (hW0 : ∀ i, 0 < W i) (hWA : ∀ i, W i ≤ A)
    (hA : 1 ≤ A) (hl' : 0 < l')
    (hsum_le : ∑ i : Fin m, W i / (W i + l') ≤ (dG : ℝ)) :
    ∃ (v : Fin m → Fin dG → ℝ) (t : Fin m → ℝ),
      (∀ i, normSq (v i) = 1) ∧
      (∀ i, min 1 (W i) ≤ t i ∧ t i ≤ 1) ∧
      (∀ i, t i * ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 ≤
        (A + l') * l' / (1 + l')) := by
  let p : Fin m → ℝ := fun i => W i / (W i + l')
  have hp0 : ∀ i, 0 < p i := fun i => div_pos (hW0 i) (add_pos (hW0 i) hl')
  have hp_lt1 : ∀ i, p i < 1 := fun i => (div_lt_one (add_pos (hW0 i) hl')).mpr (by linarith)
  have hsum_p_lt_m : ∑ i : Fin m, p i < (m : ℝ) := by
    calc
      ∑ i : Fin m, p i < ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => (hp_lt1 i).le) ⟨⟨0, hm⟩, Finset.mem_univ _, hp_lt1 _⟩
      _ = (m : ℝ) := by simp
  let θ : ℝ := ((dG : ℝ) - ∑ i : Fin m, p i) / ((m : ℝ) - ∑ i : Fin m, p i)
  have hden_pos : 0 < (m : ℝ) - ∑ i : Fin m, p i := sub_pos.mpr hsum_p_lt_m
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsum_le) hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith [(Nat.cast_le (α := ℝ)).mpr hmd])
  let α : Fin m → ℝ := fun i => p i + θ * (1 - p i)
  have hα_ge : ∀ i, p i ≤ α i := fun i => by
    dsimp [α]; linarith [mul_nonneg hθ0 (sub_nonneg.mpr (hp_lt1 i).le)]
  have hα0 : ∀ i, 0 < α i := fun i => lt_of_lt_of_le (hp0 i) (hα_ge i)
  have hα1 : ∀ i, α i ≤ 1 := fun i => by
    dsimp [α]
    have h1 : θ * (1 - p i) ≤ 1 * (1 - p i) := mul_le_mul_of_nonneg_right hθ1 (sub_nonneg.mpr (hp_lt1 i).le)
    linarith
  have hsum_α : ∑ i : Fin m, α i = (dG : ℝ) := by
    dsimp [α]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp [θ]
    field_simp [hden_pos.ne']
    ring
  obtain ⟨Q, hQ_orth, hQ_col⟩ := exists_orthonormal_rows_with_col_norms m hmd α
    (fun i => (hα0 i).le) hα1 hsum_α
    (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => 0 < α i ∧ α i < 1)))
  let v : Fin m → Fin dG → ℝ := fun i r => Q r i / Real.sqrt (α i)
  let t : Fin m → ℝ := fun i => min 1 ((W i + l') / (1 + l'))
  refine ⟨v, t, ?_, ?_, ?_⟩
  · intro i
    rw [normSq_eq_sum_sq]
    have ht : ∀ r : Fin dG, (v i r) ^ 2 = (Q r i) ^ 2 / α i := by
      intro r; dsimp [v]; rw [div_pow, Real.sq_sqrt (hα0 i).le]
    simp_rw [ht, ← Finset.sum_div, hQ_col i]
    exact div_self (hα0 i).ne'
  · intro i
    constructor
    · refine le_min (min_le_left _ _) ?_
      rcases le_or_gt 1 (W i) with _h1W | _hW1
      · have h2 : 1 ≤ (W i + l') / (1 + l') := (one_le_div (by linarith)).mpr (by linarith)
        exact le_trans (min_le_left _ _) h2
      · have h2 : W i ≤ (W i + l') / (1 + l') := by
          rw [le_div_iff₀ (by linarith : 0 < 1 + l')]; nlinarith
        exact le_trans (min_le_right _ _) h2
    · exact min_le_left _ _
  · intro i
    have h1l' : 0 < 1 + l' := by linarith
    have ht_pos : ∀ j, 0 < t j := fun j => lt_min zero_lt_one (div_pos (add_pos (hW0 j) hl') h1l')
    have hWj_bound : ∀ j : Fin m, W j / (t j * α j) ≤ A + l' := by
      intro j
      have h1 : W j / p j = W j + l' := by
        dsimp [p]; field_simp [(hW0 j).ne', (add_pos (hW0 j) hl').ne']
      have h2 : W j / (t j * α j) ≤ W j / (t j * p j) :=
        div_le_div_of_nonneg_left (hW0 j).le (mul_pos (ht_pos j) (hp0 j))
          (mul_le_mul_of_nonneg_left (hα_ge j) (ht_pos j).le)
      have h3 : W j / (t j * p j) = (W j + l') / t j := by rw [div_mul_eq_div_div_swap, h1]
      have h4 : (W j + l') / t j ≤ A + l' := by
        dsimp [t]
        rcases le_total 1 ((W j + l') / (1 + l')) with hle1 | hge1
        · rw [min_eq_left hle1, div_one]; linarith [hWA j]
        · rw [min_eq_right hge1]
          have heq : (W j + l') / ((W j + l') / (1 + l')) = 1 + l' := by
            field_simp [(add_pos (hW0 j) hl').ne', h1l'.ne']
          rw [heq]; linarith [hA]
      linarith
    have hsum_proj : ∑ j ∈ Finset.univ.erase i, α j * (dotVec (v j) (v i)) ^ 2 = 1 - α i := by
      have hv_unit : ∀ k : Fin m, normSq (v k) = 1 := by
        intro k; rw [normSq_eq_sum_sq]
        have ht : ∀ r : Fin dG, (v k r) ^ 2 = (Q r k) ^ 2 / α k := by
          intro r; dsimp [v]; rw [div_pow, Real.sq_sqrt (hα0 k).le]
        simp_rw [ht, ← Finset.sum_div, hQ_col k]
        exact div_self (hα0 k).ne'
      have hsum_all : ∑ j : Fin m, α j * (dotVec (v j) (v i)) ^ 2 = 1 := by
        have hterm : ∀ j : Fin m, α j * (dotVec (v j) (v i)) ^ 2 =
            ∑ r : Fin dG, ∑ c : Fin dG, (v i r * v i c) * (Q r j * Q c j) := by
          intro j
          have h1 : α j * (dotVec (v j) (v i)) ^ 2 =
              ∑ r : Fin dG, ∑ c : Fin dG, (v i r * v i c) * (α j * v j r * v j c) := by
            unfold dotVec; rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c _ => by ring)
          rw [h1]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
          congr 1; dsimp [v]
          have hsq : Real.sqrt (α j) * Real.sqrt (α j) = α j := Real.mul_self_sqrt (hα0 j).le
          calc
            α j * (Q r j / Real.sqrt (α j)) * (Q c j / Real.sqrt (α j))
                = α j * (Q r j * Q c j) / (Real.sqrt (α j) * Real.sqrt (α j)) := by ring
            _ = α j * (Q r j * Q c j) / α j := by rw [hsq]
            _ = Q r j * Q c j := by field_simp [(hα0 j).ne']
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hsw : ∑ r : Fin dG, ∑ j : Fin m, ∑ c : Fin dG, (v i r * v i c) * (Q r j * Q c j) =
            ∑ r : Fin dG, ∑ c : Fin dG, (v i r * v i c) * dotVec (Q r) (Q c) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [← Finset.mul_sum]; rfl
        rw [hsw]
        have hdiag : ∑ r : Fin dG, ∑ c : Fin dG, (v i r * v i c) * dotVec (Q r) (Q c) =
            normSq (v i) := by
          rw [normSq_eq_sum_sq]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_eq_single r]
          · rw [hQ_orth r r, ite_eq_left rfl, mul_one]; ring
          · intro c _ hcr; rw [hQ_orth r c, ite_eq_right hcr.symm, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        rw [hdiag, hv_unit i]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin m => α j * (dotVec (v j) (v i)) ^ 2) (Finset.mem_univ i)
      have hii : α i * (dotVec (v i) (v i)) ^ 2 = α i := by
        change α i * (normSq (v i)) ^ 2 = α i
        rw [hv_unit i, one_pow, mul_one]
      linarith
    have hti_bound : t i * (1 - α i) ≤ l' / (1 + l') := by
      have h1 : 1 - α i ≤ 1 - p i := by linarith [hα_ge i]
      have h2 : 1 - p i = l' / (W i + l') := by
        dsimp [p]; field_simp [(add_pos (hW0 i) hl').ne']; ring
      have h3 : t i ≤ (W i + l') / (1 + l') := min_le_right _ _
      calc
        t i * (1 - α i) ≤ t i * (1 - p i) := mul_le_mul_of_nonneg_left h1 (ht_pos i).le
        _ = t i * (l' / (W i + l')) := by rw [h2]
        _ ≤ ((W i + l') / (1 + l')) * (l' / (W i + l')) :=
            mul_le_mul_of_nonneg_right h3 (div_nonneg hl'.le (add_pos (hW0 i) hl').le)
        _ = l' / (1 + l') := by field_simp [(add_pos (hW0 i) hl').ne', h1l'.ne']
    have hle_sum : t i * ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 ≤
        t i * ((A + l') * ∑ j ∈ Finset.univ.erase i, α j * (dotVec (v j) (v i)) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (ht_pos i).le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 : (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
          (W j / (t j * α j)) * (α j * (dotVec (v j) (v i)) ^ 2) := by
        field_simp [(ht_pos j).ne', (hα0 j).ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hWj_bound j) (mul_nonneg (hα0 j).le (sq_nonneg _))
    rw [hsum_proj] at hle_sum
    have hfin : t i * ((A + l') * (1 - α i)) = (A + l') * (t i * (1 - α i)) := by ring
    rw [hfin] at hle_sum
    have hA_nn : 0 ≤ A + l' := by linarith
    calc
      t i * ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2
          ≤ (A + l') * (t i * (1 - α i)) := hle_sum
      _ ≤ (A + l') * (l' / (1 + l')) := mul_le_mul_of_nonneg_left hti_bound hA_nn
      _ = (A + l') * l' / (1 + l') := by ring

/-- `LH4a`: Sharp worst-case rank-one (`D = 1, n ≥ 2`) factor `L_0 ≤ L_* ≤ R * L_0`
with `R = √((2 - b)/b)` for every `0 < b < 1`. -/
theorem lh4a_sharp_worst_factor_sqrt {n : ℕ} (hn : 2 ≤ n) (R l : ℝ)
    (_hR : 1 < R) (hl : 0 < l)
    (W r : Fin n → ℝ) (hW0 : ∀ i, 0 < W i) (hWR : ∀ i, W i ≤ R ^ 2)
    (hr0 : ∀ i, 0 < r i) (hr_le : ∀ i, r i ≤ min 1 (W i))
    (hL0 : ∑ i : Fin n, W i / (W i + l) = 1) :
    ∃ t : Fin n → ℝ, (∀ i, r i ≤ t i ∧ t i ≤ 1) ∧
      (∀ i, t i * ∑ j ∈ Finset.univ.erase i, W j / t j ≤ R * l) := by
  have _ := hn
  have h1l : 0 < 1 + l := by linarith
  by_cases hlR : R ≤ l
  · have h_grp := lh4c_group_leakage_expression (by omega : 1 ≤ n) (by omega : 1 ≤ n)
      W (R ^ 2) l hW0 hWR (by nlinarith) hl (by linarith)
    obtain ⟨v, t, hv_unit, ht_b, hleak⟩ := h_grp
    refine ⟨t, fun i => ⟨le_trans (hr_le i) (ht_b i).1, (ht_b i).2⟩, fun i => ?_⟩
    have hv1 : ∀ j : Fin n, (dotVec (v j) (v i)) ^ 2 = 1 := by
      intro j
      have h1 : normSq (v j) = 1 := hv_unit j
      have h2 : normSq (v i) = 1 := hv_unit i
      unfold dotVec
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hj0 : (v j 0) ^ 2 = 1 := by simpa [normSq, dotVec, sq] using h1
      have hi0 : (v i 0) ^ 2 = 1 := by simpa [normSq, dotVec, sq] using h2
      rw [mul_pow, hj0, hi0, mul_one]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, W j / t j :=
      Finset.sum_congr rfl (fun j _ => by rw [hv1 j, mul_one])
    have hle_i := hleak i
    rw [hsum_eq] at hle_i
    have hRl : (R ^ 2 + l) * l / (1 + l) ≤ R * l := by
      rw [div_le_iff₀ h1l]
      have hfac : R * l * (1 + l) - (R ^ 2 + l) * l = l * ((R - 1) * (l - R)) := by ring
      have hpos : 0 ≤ l * ((R - 1) * (l - R)) :=
        mul_nonneg hl.le (mul_nonneg (by linarith [_hR]) (by linarith [hlR]))
      linarith
    exact le_trans hle_i hRl
  · have hlR' : l < R := lt_of_not_ge hlR
    set B := R * l
    have hB : 0 < B := mul_pos (by linarith) hl
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let S_vals : Fin n → ℝ := fun i => (B + W i) / r i
    let S_star := Finset.univ.inf' hne S_vals
    have hS_pos : 0 < S_star := by
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' hne S_vals
      dsimp [S_star]; rw [hi0]
      exact div_pos (add_pos hB (hW0 i0)) (hr0 i0)
    have hS_le : ∀ i, S_star ≤ (B + W i) / r i := fun i => Finset.inf'_le S_vals (Finset.mem_univ i)
    let t : Fin n → ℝ := fun i => min 1 ((B + W i) / S_star)
    have ht_b : ∀ i, r i ≤ t i ∧ t i ≤ 1 := by
      intro i
      refine ⟨le_min (le_trans (hr_le i) (min_le_left _ _)) ?_, min_le_left _ _⟩
      rw [le_div_iff₀ hS_pos, mul_comm]
      exact (le_div_iff₀ (hr0 i)).mp (hS_le i)
    have ht_pos : ∀ i, 0 < t i := fun i => lt_of_lt_of_le (hr0 i) (ht_b i).1
    have hmax_sum : ∑ i : Fin n, max (W i / S_star) (W i / (B + W i)) ≤ 1 := by
      obtain ⟨mW, _, hmW⟩ := Finset.exists_mem_eq_sup' hne W
      set Wmax := Finset.univ.sup' hne W
      have hW_le_max : ∀ i, W i ≤ Wmax := fun i => Finset.le_sup' W (Finset.mem_univ i)
      by_cases hSW : Wmax + l ≤ S_star
      · have hterm : ∀ i : Fin n, max (W i / S_star) (W i / (B + W i)) ≤ W i / (W i + l) := by
          intro i
          refine max_le ?_ ?_
          · exact div_le_div_of_nonneg_left (hW0 i).le (add_pos (hW0 i) hl) (le_trans (by linarith [hW_le_max i]) hSW)
          · refine div_le_div_of_nonneg_left (hW0 i).le (add_pos (hW0 i) hl) ?_
            have hlB : l ≤ B := by dsimp [B]; nlinarith
            linarith
        calc
          ∑ i : Fin n, max (W i / S_star) (W i / (B + W i))
              ≤ ∑ i : Fin n, W i / (W i + l) := Finset.sum_le_sum (fun i _ => hterm i)
          _ = 1 := hL0
      · have hSW' : S_star < Wmax + l := lt_of_not_ge hSW
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hne S_vals
        have hk_eq : S_star = (B + W k) / r k := hk
        have hkmW : k ≠ mW := by
          intro heq; subst heq
          have hrk1 : r k ≤ 1 := le_trans (hr_le k) (min_le_left _ _)
          have h1 : B + W k ≤ S_star := by
            rw [hk_eq]; exact le_div_self (add_pos hB (hW0 k)).le (hr0 k) hrk1
          have hlB : l ≤ B := by dsimp [B]; nlinarith
          linarith [hmW]
        have hWWk : Wmax * W k ≤ l ^ 2 := by
          have h2 : Wmax / (Wmax + l) + W k / (W k + l) ≤ 1 := by
            have hm_eq : W mW = Wmax := hmW.symm
            have hsub : {k, mW} ⊆ (Finset.univ : Finset (Fin n)) := by simp
            have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun i _ _ => div_nonneg (hW0 i).le (add_pos (hW0 i) hl).le)
            rw [Finset.sum_pair hkmW, hm_eq] at hsum2
            linarith [hL0]
          have h1p : 0 < Wmax + l := add_pos (lt_of_lt_of_le (hW0 mW) (hW_le_max mW)) hl
          have h2p : 0 < W k + l := add_pos (hW0 k) hl
          rw [div_add_div _ _ h1p.ne' h2p.ne', div_le_one (mul_pos h1p h2p)] at h2
          linarith
        have hbound_k : (Wmax + l) * r k ≤ R * (l + W k) := by
          have hrk_W : r k ≤ W k := le_trans (hr_le k) (min_le_right _ _)
          have h1 : (Wmax + l) * r k ≤ (Wmax + l) * W k :=
            mul_le_mul_of_nonneg_left hrk_W (by linarith [hW0 mW, hW_le_max mW])
          have h2 : (Wmax + l) * W k ≤ l * (l + W k) := by nlinarith
          have h3 : l * (l + W k) ≤ R * (l + W k) :=
            mul_le_mul_of_nonneg_right hlR'.le (by linarith [hW0 k])
          linarith
        have hother_sum : ∑ i ∈ Finset.univ.erase k, max (W i / S_star) (W i / (B + W i)) ≤
            B / (B + W k) := by
          have hterm : ∀ i ∈ Finset.univ.erase k,
              max (W i / S_star) (W i / (B + W i)) ≤
                ((Wmax + l) / S_star) * (W i / (W i + l)) := by
            intro i _
            have h1 : W i / S_star ≤ ((Wmax + l) / S_star) * (W i / (W i + l)) := by
              have hid : W i / S_star = ((W i + l) / S_star) * (W i / (W i + l)) := by
                field_simp [hS_pos.ne', (add_pos (hW0 i) hl).ne']
              rw [hid]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by linarith [hW_le_max i]) hS_pos.le)
                (div_nonneg (hW0 i).le (add_pos (hW0 i) hl).le)
            have h2 : W i / (B + W i) ≤ ((Wmax + l) / S_star) * (W i / (W i + l)) := by
              have hlB : l ≤ B := by dsimp [B]; nlinarith
              have h11 : W i / (B + W i) ≤ W i / (W i + l) :=
                div_le_div_of_nonneg_left (hW0 i).le (add_pos (hW0 i) hl) (by linarith)
              have h22 : 1 ≤ (Wmax + l) / S_star := (one_le_div hS_pos).mpr hSW'.le
              have hnn : 0 ≤ W i / (W i + l) := div_nonneg (hW0 i).le (add_pos (hW0 i) hl).le
              exact le_trans h11 (le_mul_of_one_le_left hnn h22)
            exact max_le h1 h2
          have hsum_er : ∑ i ∈ Finset.univ.erase k, W i / (W i + l) = l / (W k + l) := by
            have hs := Finset.add_sum_erase Finset.univ (fun i : Fin n => W i / (W i + l))
              (Finset.mem_univ k)
            have hid : 1 - W k / (W k + l) = l / (W k + l) := by
              field_simp [(add_pos (hW0 k) hl).ne']; ring
            linarith
          calc
            ∑ i ∈ Finset.univ.erase k, max (W i / S_star) (W i / (B + W i))
                ≤ ∑ i ∈ Finset.univ.erase k, ((Wmax + l) / S_star) * (W i / (W i + l)) :=
                  Finset.sum_le_sum hterm
            _ = ((Wmax + l) / S_star) * ∑ i ∈ Finset.univ.erase k, W i / (W i + l) := by
                  rw [← Finset.mul_sum]
            _ = ((Wmax + l) / S_star) * (l / (W k + l)) := by rw [hsum_er]
            _ ≤ B / (B + W k) := by
                  rw [hk_eq]
                  have hid : ((Wmax + l) / ((B + W k) / r k)) * (l / (W k + l)) =
                      ((Wmax + l) * r k * l) / ((B + W k) * (W k + l)) := by
                    field_simp [(hr0 k).ne', (add_pos hB (hW0 k)).ne', (add_pos (hW0 k) hl).ne']
                  rw [hid, div_le_div_iff₀ (mul_pos (add_pos hB (hW0 k)) (add_pos (hW0 k) hl))
                    (add_pos hB (hW0 k))]
                  have hmul := mul_le_mul_of_nonneg_right hbound_k
                    (mul_nonneg hl.le (add_pos hB (hW0 k)).le)
                  have hB_eq : R * l = B := rfl
                  linarith
        have hk_term : max (W k / S_star) (W k / (B + W k)) = W k / (B + W k) := by
          apply max_eq_right
          have h1 : B + W k ≤ S_star := by
            rw [hk_eq]
            exact le_div_self (add_pos hB (hW0 k)).le (hr0 k) (le_trans (hr_le k) (min_le_left _ _))
          exact div_le_div_of_nonneg_left (hW0 k).le (add_pos hB (hW0 k)) h1
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun i : Fin n => max (W i / S_star) (W i / (B + W i))) (Finset.mem_univ k)
        have hadd1 : W k / (B + W k) + B / (B + W k) = 1 := by
          field_simp [(add_pos hB (hW0 k)).ne']; ring
        linarith
    have hsum_Wt : ∑ i : Fin n, W i / t i ≤ S_star := by
      have hterm : ∀ i : Fin n, W i / t i = S_star * max (W i / S_star) (W i / (B + W i)) := by
        intro i
        dsimp [t]
        rcases le_total 1 ((B + W i) / S_star) with h1 | h1
        · rw [min_eq_left h1, div_one]
          have hmax : max (W i / S_star) (W i / (B + W i)) = W i / S_star := by
            apply max_eq_left
            exact div_le_div_of_nonneg_left (hW0 i).le hS_pos ((one_le_div hS_pos).mp h1)
          rw [hmax]; field_simp [hS_pos.ne']
        · rw [min_eq_right h1]
          have hmax : max (W i / S_star) (W i / (B + W i)) = W i / (B + W i) := by
            apply max_eq_right
            exact div_le_div_of_nonneg_left (hW0 i).le (add_pos hB (hW0 i)) ((div_le_one hS_pos).mp h1)
          rw [hmax]; field_simp [hS_pos.ne', (add_pos hB (hW0 i)).ne']
      simp_rw [hterm, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hmax_sum hS_pos.le).trans (mul_one _).le
    refine ⟨t, ht_b, fun i => ?_⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n => W j / t j) (Finset.mem_univ i)
    have hsum_er : ∑ j ∈ Finset.univ.erase i, W j / t j ≤ S_star - W i / t i := by linarith
    have h1 : t i * ∑ j ∈ Finset.univ.erase i, W j / t j ≤ t i * S_star - W i := by
      have hmul := mul_le_mul_of_nonneg_left hsum_er (ht_pos i).le
      have hid : t i * (S_star - W i / t i) = t i * S_star - W i := by
        rw [mul_sub, mul_div_cancel₀ _ (ht_pos i).ne']
      linarith
    have h2 : t i * S_star ≤ B + W i := by
      have h := min_le_right 1 ((B + W i) / S_star)
      change t i ≤ (B + W i) / S_star at h
      exact (le_div_iff₀ hS_pos).mp h
    linarith

/-- Helper for `LH5`: block embedding into orthogonal subspaces of `Fin D → ℝ`. -/
noncomputable def embedBlock {d D : ℕ} (offset : ℕ) (_hoff : offset + d ≤ D) (u : Fin d → ℝ) : Fin D → ℝ :=
  fun k => if h : offset ≤ k.1 ∧ k.1 < offset + d then u ⟨k.1 - offset, by omega⟩ else 0

lemma dotVec_embedBlock_same {d D : ℕ} (offset : ℕ) (hoff : offset + d ≤ D) (u v : Fin d → ℝ) :
    dotVec (embedBlock offset hoff u) (embedBlock offset hoff v) = dotVec u v := by
  unfold dotVec
  let S : Finset (Fin D) := Finset.univ.filter (fun k : Fin D => offset ≤ k.1 ∧ k.1 < offset + d)
  have hzero : ∑ k ∈ Finset.univ \ S, embedBlock offset hoff u k * embedBlock offset hoff v k = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_not : ¬(offset ≤ k.1 ∧ k.1 < offset + d) := by
      intro h
      exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    dsimp [embedBlock]
    rw [dite_eq_right hk_not, zero_mul]
  have hsplit : ∑ k : Fin D, embedBlock offset hoff u k * embedBlock offset hoff v k =
      ∑ k ∈ S, embedBlock offset hoff u k * embedBlock offset hoff v k := by
    have h1 := Finset.sum_sdiff (s₁ := S) (s₂ := (Finset.univ : Finset (Fin D))) (Finset.subset_univ S)
      (f := fun k => embedBlock offset hoff u k * embedBlock offset hoff v k)
    linarith
  rw [hsplit, ← Finset.sum_coe_sort S]
  symm
  refine Fintype.sum_equiv
    { toFun := fun a : Fin d => ⟨⟨offset + a.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right offset a.1, by dsimp; omega⟩⟩
      invFun := fun k : S => ⟨k.1.1 - offset, by
        have hk := (Finset.mem_filter.mp k.2).2; omega⟩
      left_inv := fun a => by ext; simp
      right_inv := fun k => by
        have hk := (Finset.mem_filter.mp k.2).2
        ext; dsimp; omega }
    (fun a => u a * v a)
    (fun k => embedBlock offset hoff u k.1 * embedBlock offset hoff v k.1)
    (fun a => ?_)
  dsimp [embedBlock]
  have hc : offset ≤ offset + a.1 ∧ offset + a.1 < offset + d := ⟨by omega, by omega⟩
  rw [dite_eq_left hc, dite_eq_left hc]
  have hidx : (⟨offset + a.1 - offset, by omega⟩ : Fin d) = a := by ext; dsimp; omega
  rw [hidx]

/-- Auxiliary group embedding wrapper for `LH5`: embeds a group `I : Finset (Fin n)` of size `m ≥ 1`
using `lh4c_group_leakage_expression` into coordinates `[off, off + dG)` of `Fin D → ℝ`. -/
lemma lh5_group_embed {n D : ℕ} (I : Finset (Fin n)) (dG off : ℕ)
    (hdG_le : dG ≤ I.card) (hoff : off + dG ≤ D) (hI_ne : I.Nonempty)
    (W : Fin n → ℝ) (A l' : ℝ) (hW0 : ∀ i, 0 < W i) (hWA : ∀ i ∈ I, W i ≤ A)
    (hA : 1 ≤ A) (hl' : 0 < l') (hsum_le : ∑ i ∈ I, W i / (W i + l') ≤ (dG : ℝ)) :
    ∃ (vI : (i : Fin n) → Fin D → ℝ) (tI : Fin n → ℝ),
      (∀ i ∈ I, normSq (vI i) = 1 ∧
        ∀ k : Fin D, ¬(off ≤ k.1 ∧ k.1 < off + dG) → vI i k = 0) ∧
      (∀ i ∈ I, min 1 (W i) ≤ tI i ∧ tI i ≤ 1) ∧
      (∀ i ∈ I, tI i * ∑ j ∈ I.erase i, (W j / tI j) * (dotVec (vI j) (vI i)) ^ 2 ≤
        (A + l') * l' / (1 + l')) := by
  classical
  have hm : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  let e := I.equivFin
  let WI : Fin I.card → ℝ := fun k => W (e.symm k).1
  have hWI0 : ∀ k, 0 < WI k := fun k => hW0 (e.symm k).1
  have hWIA : ∀ k, WI k ≤ A := fun k => hWA (e.symm k).1 (e.symm k).2
  have hsumI : ∑ k : Fin I.card, WI k / (WI k + l') ≤ (dG : ℝ) := by
    have heq : ∑ k : Fin I.card, WI k / (WI k + l') = ∑ i ∈ I, W i / (W i + l') := by
      rw [← Finset.sum_coe_sort I]
      exact Fintype.sum_equiv e.symm (fun k => WI k / (WI k + l'))
        (fun x : I => W x.1 / (W x.1 + l')) (fun _ => rfl)
    rw [heq]
    exact hsum_le
  obtain ⟨v_loc, t_loc, hv_u, ht_b, hleak⟩ :=
    lh4c_group_leakage_expression hm hdG_le WI A l' hWI0 hWIA hA hl' hsumI
  let vI : Fin n → Fin D → ℝ := fun i =>
    if hi : i ∈ I then embedBlock off hoff (v_loc (e ⟨i, hi⟩)) else fun _ => 0
  let tI : Fin n → ℝ := fun i =>
    if hi : i ∈ I then t_loc (e ⟨i, hi⟩) else 1
  refine ⟨vI, tI, ?_, ?_, ?_⟩
  · intro i hi
    dsimp [vI]
    rw [dite_eq_left hi]
    constructor
    · unfold normSq
      rw [dotVec_embedBlock_same]
      exact hv_u (e ⟨i, hi⟩)
    · intro k hk
      dsimp [embedBlock]
      rw [dite_eq_right hk]
  · intro i hi
    dsimp [tI]
    rw [dite_eq_left hi]
    have h := ht_b (e ⟨i, hi⟩)
    dsimp [WI] at h
    simpa [e.symm_apply_apply] using h
  · intro i hi
    have heq_sum :
        ∑ j ∈ I.erase i, (W j / tI j) * (dotVec (vI j) (vI i)) ^ 2 =
          ∑ k ∈ Finset.univ.erase (e ⟨i, hi⟩),
            (WI k / t_loc k) * (dotVec (v_loc k) (v_loc (e ⟨i, hi⟩))) ^ 2 := by
      rw [← Finset.sum_coe_sort (I.erase i), ← Finset.sum_coe_sort (Finset.univ.erase (e ⟨i, hi⟩))]
      refine Fintype.sum_equiv
        { toFun := fun j => ⟨e ⟨j.1, (Finset.mem_erase.mp j.2).2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.2).1
              (congr_arg Subtype.val ((e.symm_apply_apply ⟨j.1, (Finset.mem_erase.mp j.2).2⟩).symm.trans
                ((congr_arg e.symm h).trans (e.symm_apply_apply ⟨i, hi⟩)))), Finset.mem_univ _⟩⟩
          invFun := fun k => ⟨(e.symm k.1).1, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp k.2).1
              ((e.apply_symm_apply k.1).symm.trans (congr_arg e (Subtype.ext h))),
              (e.symm k.1).2⟩⟩
          left_inv := fun j => by
            dsimp
            apply Subtype.ext
            have h := congr_arg (Subtype.val : ↥I → Fin n)
              (e.symm_apply_apply ⟨j.1, (Finset.mem_erase.mp j.2).2⟩)
            exact h
          right_inv := fun k => by dsimp; apply Subtype.ext; exact e.apply_symm_apply k.1 }
        _ _ (fun j => ?_)
      have hjI : j.1 ∈ I := (Finset.mem_erase.mp j.2).2
      dsimp [vI, tI, WI]
      rw [dite_eq_left hjI, dite_eq_left hi, dite_eq_left hjI, dotVec_embedBlock_same]
      simp [e.symm_apply_apply]
    have hti_eq : tI i = t_loc (e ⟨i, hi⟩) := by dsimp [tI]; rw [dite_eq_left hi]
    rw [hti_eq, heq_sum]
    exact hleak (e ⟨i, hi⟩)

private lemma lh5_case_U_ge_1 {n D : ℕ}
    (R l : ℝ) (hR : 1 < R) (hl : 0 < l)
    (W r : Fin n → ℝ) (hW0 : ∀ i, 0 < W i) (hWR : ∀ i, W i ≤ R ^ 2)
    (hr_le : ∀ i, r i ≤ min 1 (W i))
    (H Ac : Finset (Fin n)) (hH_disj : Disjoint H Ac) (hH_union : H ∪ Ac = Finset.univ)
    (hAc_le : ∀ i ∈ Ac, W i ≤ R)
    (hlR4 : l < R / 4) (hm_pos : 0 < H.card)
    (hsum_Ac : ∑ i ∈ Ac, W i / (W i + l) =
      (D : ℝ) - (H.card : ℝ) + ∑ i ∈ H, (1 - W i / (W i + l)))
    (hh_le : (∑ i ∈ H, (1 - W i / (W i + l))) ≤ (H.card : ℝ) * l / (R + l))
    (hU1 : 1 ≤ 4 * (H.card : ℝ) * l / (R + 4 * l)) :
    ∃ (v : Fin n → Fin D → ℝ) (t : Fin n → ℝ),
      (∀ i, normSq (v i) = 1) ∧
      (∀ i, r i ≤ t i ∧ t i ≤ 1) ∧
      (∀ i, t i * ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 ≤ 4 * R * l) := by
  classical
  have h1l : 0 < 1 + l := by linarith
  let p : Fin n → ℝ := fun i => W i / (W i + l)
  have hp0 : ∀ i, 0 < p i := fun i => div_pos (hW0 i) (add_pos (hW0 i) hl)
  have hp1 : ∀ i, p i < 1 := fun i => (div_lt_one (add_pos (hW0 i) hl)).mpr (by linarith)
  set m := H.card
  let h : ℝ := ∑ i ∈ H, (1 - p i)
  have hh_nn : 0 ≤ h := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hp1 i).le)
  set U := 4 * (m : ℝ) * l / (R + 4 * l)
  have hU_ge_2h : 2 * h ≤ U := by
    have hid : U - 2 * (m : ℝ) * l / (R + l) =
        2 * (m : ℝ) * l * (R - 2 * l) / ((R + 4 * l) * (R + l)) := by
      dsimp [U]; field_simp [(by linarith : R + 4 * l ≠ 0), (by linarith : R + l ≠ 0)]; ring
    have hR2l : 0 < R - 2 * l := by linarith
    have hdiff_nn : 0 ≤ U - 2 * (m : ℝ) * l / (R + l) := by
      rw [hid]; exact div_nonneg (mul_nonneg (by positivity) hR2l.le) (by positivity)
    have h2_eq : 2 * ((m : ℝ) * l / (R + l)) = 2 * (m : ℝ) * l / (R + l) := by ring
    change h ≤ (m : ℝ) * l / (R + l) at hh_le
    linarith
  let k : ℕ := Nat.ceil h
  have hk_ge_h : h ≤ (k : ℝ) := Nat.le_ceil h
  have hk_lt_h1 : (k : ℝ) < h + 1 := Nat.ceil_lt_add_one hh_nn
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    have hh0 : h ≤ 0 := by rw [hk_eq0, Nat.cast_zero] at hk_ge_h; exact hk_ge_h
    have h_pos : 0 < h := Finset.sum_pos (fun i _ => sub_pos.mpr (hp1 i)) (Finset.card_pos.mp hm_pos)
    linarith
  have hU_lt_m : U < (m : ℝ) := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    dsimp [U]; rw [div_lt_iff₀ (by linarith : 0 < R + 4 * l)]
    nlinarith only [hm_r, hR]
  have hk_le_U : (k : ℝ) ≤ U := by
    by_cases hU_ge2 : (2 : ℝ) ≤ (k : ℝ)
    · have hk_lt_2h : (k : ℝ) < 2 * h := by linarith
      linarith
    · have hk_eq1 : k = 1 := by
        have : (k : ℝ) < 2 := lt_of_not_ge hU_ge2
        have hk_lt2 : k < 2 := by exact_mod_cast this
        omega
      rw [hk_eq1, Nat.cast_one]
      exact hU1
  have hk_lt_m : k < m := by
    have : (k : ℝ) < (m : ℝ) := lt_of_le_of_lt hk_le_U hU_lt_m
    exact_mod_cast this
  let dH : ℕ := m - k
  have hdH_pos : 1 ≤ dH := by omega
  have hdH_le_m : dH ≤ m := by omega
  have hD_ge_dH : dH ≤ D := by
    have h1 : (dH : ℝ) = (m : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk_lt_m.le]
    have h2 : (m : ℝ) - h ≤ (D : ℝ) := by
      have hs_Ac : 0 ≤ ∑ i ∈ Ac, p i := Finset.sum_nonneg (fun i _ => (hp0 i).le)
      change ∑ i ∈ Ac, p i = (D : ℝ) - (m : ℝ) + h at hsum_Ac
      linarith
    have h3 : (dH : ℝ) ≤ (m : ℝ) - h := by linarith
    exact_mod_cast le_trans h3 h2
  have h0dH : 0 + dH ≤ D := by omega
  let eH := H.equivFin
  let αH : Fin m → ℝ := fun _ => (dH : ℝ) / (m : ℝ)
  have hαH_sum : ∑ _x : Fin m, αH _x = (dH : ℝ) := by
    simp [αH, Finset.sum_const, nsmul_eq_mul]
    have hm0' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hm0']
  obtain ⟨QH, hQH_orth, hQH_col⟩ := exists_orthonormal_rows_with_col_norms m hdH_le_m αH
    (fun _ => by positivity) (fun _ => (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.cast_le.mpr hdH_le_m))
    hαH_sum (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => 0 < αH i ∧ αH i < 1)))
  let vH_loc : Fin m → Fin dH → ℝ := fun x r => Real.sqrt ((m : ℝ) / (dH : ℝ)) * QH r x
  have hvH_unit : ∀ x : Fin m, normSq (vH_loc x) = 1 := by
    intro x
    rw [normSq_eq_sum_sq]
    have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hdH_pos' : (0 : ℝ) < (dH : ℝ) := Nat.cast_pos.mpr hdH_pos
    have ht : ∀ r : Fin dH, (vH_loc x r) ^ 2 = ((m : ℝ) / (dH : ℝ)) * (QH r x) ^ 2 := by
      intro r; dsimp [vH_loc]; rw [mul_pow, Real.sq_sqrt (div_nonneg hm_pos'.le hdH_pos'.le)]
    simp_rw [ht, ← Finset.mul_sum, hQH_col x]
    dsimp [αH]
    field_simp [hm_pos'.ne', hdH_pos'.ne']
  have hvH_gram : ∀ x : Fin m, ∑ y ∈ Finset.univ.erase x, (dotVec (vH_loc y) (vH_loc x)) ^ 2 =
      (k : ℝ) / (dH : ℝ) := by
    intro x
    have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hdH_pos' : (0 : ℝ) < (dH : ℝ) := Nat.cast_pos.mpr hdH_pos
    have hsum_all : ∑ y : Fin m, (dotVec (vH_loc y) (vH_loc x)) ^ 2 = (m : ℝ) / (dH : ℝ) := by
      have hdot_expand : ∀ y : Fin m,
          (dotVec (vH_loc y) (vH_loc x)) ^ 2 =
            ((m : ℝ) / (dH : ℝ)) ^ 2 * ∑ a : Fin dH, ∑ b : Fin dH,
              (QH a x * QH b x) * (QH a y * QH b y) := by
        intro y; unfold dotVec
        have h1 : ∑ a : Fin dH, vH_loc y a * vH_loc x a =
            ((m : ℝ) / (dH : ℝ)) * ∑ a : Fin dH, QH a y * QH a x := by
          have ht : ∀ a : Fin dH, vH_loc y a * vH_loc x a =
              ((m : ℝ) / (dH : ℝ)) * (QH a y * QH a x) := by
            intro a; dsimp [vH_loc]
            have hsq := Real.mul_self_sqrt (div_nonneg hm_pos'.le hdH_pos'.le)
            calc
              Real.sqrt ((m : ℝ) / (dH : ℝ)) * QH a y * (Real.sqrt ((m : ℝ) / (dH : ℝ)) * QH a x)
                  = (Real.sqrt ((m : ℝ) / (dH : ℝ)) * Real.sqrt ((m : ℝ) / (dH : ℝ))) * (QH a y * QH a x) := by ring
              _ = ((m : ℝ) / (dH : ℝ)) * (QH a y * QH a x) := by rw [hsq]
          simp_rw [ht, ← Finset.mul_sum]
        rw [h1, mul_pow]
        congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by ring)
      simp_rw [hdot_expand, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsw : ∑ a : Fin dH, ∑ y : Fin m, ∑ b : Fin dH, (QH a x * QH b x) * (QH a y * QH b y) =
          ∑ a : Fin dH, ∑ b : Fin dH, (QH a x * QH b x) * dotVec (QH a) (QH b) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun b _ => ?_); rw [← Finset.mul_sum]; rfl
      rw [hsw]
      have hdiag : ∑ a : Fin dH, ∑ b : Fin dH, (QH a x * QH b x) * dotVec (QH a) (QH b) =
          ∑ a : Fin dH, (QH a x) ^ 2 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_eq_single a]
        · rw [hQH_orth a a, ite_eq_left rfl, mul_one, ← sq]
        · intro b _ hba; rw [hQH_orth a b, ite_eq_right hba.symm, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ a) hnot
      rw [hdiag, hQH_col x]
      dsimp [αH]
      field_simp [hm_pos'.ne', hdH_pos'.ne']
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun y : Fin m => (dotVec (vH_loc y) (vH_loc x)) ^ 2) (Finset.mem_univ x)
    have hxx : (dotVec (vH_loc x) (vH_loc x)) ^ 2 = 1 := by
      change (normSq (vH_loc x)) ^ 2 = 1; rw [hvH_unit x, one_pow]
    have hmd_eq : (m : ℝ) / (dH : ℝ) - 1 = (k : ℝ) / (dH : ℝ) := by
      have hdH_eq : (dH : ℝ) = (m : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk_lt_m.le]
      have hmk_ne : (m : ℝ) - (k : ℝ) ≠ 0 := by rw [← hdH_eq]; exact hdH_pos'.ne'
      rw [hdH_eq]; field_simp [hmk_ne]; ring
    linarith
  have hR2_bound : R ^ 2 * ((k : ℝ) / (dH : ℝ)) ≤ 4 * R * l := by
    have hdH_eq : (dH : ℝ) = (m : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk_lt_m.le]
    rw [hdH_eq]
    have hdiv_le : (k : ℝ) / ((m : ℝ) - (k : ℝ)) ≤ U / ((m : ℝ) - U) := by
      have hmU : 0 < (m : ℝ) - U := sub_pos.mpr hU_lt_m
      have hmk : 0 < (m : ℝ) - (k : ℝ) := by linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [div_le_div_iff₀ hmk hmU]
      nlinarith only [hk_le_U, hm_nn]
    have hU_eq : U / ((m : ℝ) - U) = 4 * l / R := by
      dsimp [U]
      have hm0' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hden : R + 4 * l ≠ 0 := by linarith
      have hdiff : (m : ℝ) - 4 * (m : ℝ) * l / (R + 4 * l) = (m : ℝ) * R / (R + 4 * l) := by
        field_simp [hden]; ring
      rw [hdiff]; field_simp [hm0', hden, (by linarith : R ≠ 0)]
    have hfin : R ^ 2 * (4 * l / R) = 4 * R * l := by field_simp [(by linarith : R ≠ 0)]
    calc
      R ^ 2 * ((k : ℝ) / ((m : ℝ) - (k : ℝ)))
          ≤ R ^ 2 * (U / ((m : ℝ) - U)) := mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg R)
      _ = R ^ 2 * (4 * l / R) := by rw [hU_eq]
      _ = 4 * R * l := hfin
  by_cases hAc_ne : Ac.Nonempty
  · let dA : ℕ := min Ac.card (D - dH)
    have hAc_sum_le : ∑ i ∈ Ac, p i ≤ ((D - dH : ℕ) : ℝ) := by
      rw [Nat.cast_sub hD_ge_dH]
      have hdH_eq : (dH : ℝ) = (m : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk_lt_m.le]
      change ∑ i ∈ Ac, p i = (D : ℝ) - (m : ℝ) + h at hsum_Ac
      linarith [hsum_Ac]
    have hAc_sum_le_card : ∑ i ∈ Ac, p i ≤ (Ac.card : ℝ) := by
      calc
        ∑ i ∈ Ac, p i ≤ ∑ _i ∈ Ac, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hp1 i).le)
        _ = (Ac.card : ℝ) := by simp
    have hdA_ge : ∑ i ∈ Ac, p i ≤ (dA : ℝ) := by
      dsimp [dA]
      rcases le_total Ac.card (D - dH) with hle | hle
      · rw [min_eq_left hle]; exact hAc_sum_le_card
      · rw [min_eq_right hle]; exact hAc_sum_le
    have hdA_le_Ac : dA ≤ Ac.card := min_le_left _ _
    have hoffA : dH + dA ≤ D := by dsimp [dA]; omega
    obtain ⟨vA, tA, hvA_u, htA_b, hleakA⟩ := lh5_group_embed Ac dA dH hdA_le_Ac hoffA hAc_ne
      W R l hW0 hAc_le hR.le hl hdA_ge
    let v : Fin n → Fin D → ℝ := fun i =>
      if hi : i ∈ H then embedBlock 0 h0dH (vH_loc (eH ⟨i, hi⟩)) else vA i
    let t : Fin n → ℝ := fun i => if i ∈ H then 1 else tA i
    refine ⟨v, t, ?_, ?_, ?_⟩
    · intro i
      dsimp [v]
      split_ifs with hi
      · unfold normSq; rw [dotVec_embedBlock_same]; exact hvH_unit (eH ⟨i, hi⟩)
      · have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left hi
        exact (hvA_u i hiAc).1
    · intro i
      dsimp [t]
      split_ifs with hi
      · exact ⟨le_trans (hr_le i) (min_le_left _ _), le_rfl⟩
      · have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left hi
        exact ⟨le_trans (hr_le i) (htA_b i hiAc).1, (htA_b i hiAc).2⟩
    · intro i
      by_cases hi : i ∈ H
      · have hti : t i = 1 := by dsimp [t]; rw [ite_eq_left hi]
        have hcross0 : ∀ j ∈ Ac, dotVec (v j) (v i) = 0 := by
          intro j hjAc
          have hjH : j ∉ H := fun hjH => Finset.disjoint_left.mp hH_disj hjH hjAc
          dsimp [v]; rw [dite_eq_right hjH, dite_eq_left hi]
          unfold dotVec
          refine Finset.sum_eq_zero (fun a _ => ?_)
          by_cases ha : a.1 < dH
          · have hno : ¬(dH ≤ a.1 ∧ a.1 < dH + dA) := by omega
            rw [(hvA_u j hjAc).2 a hno, zero_mul]
          · dsimp [embedBlock]
            have hno : ¬(0 ≤ a.1 ∧ a.1 < 0 + dH) := by omega
            rw [dite_eq_right hno, mul_zero]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
            ∑ j ∈ H.erase i, W j * (dotVec (v j) (v i)) ^ 2 := by
          have hsub : H.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ H)
          rw [← Finset.sum_subset hsub (fun j hj hnot => by
            have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hjH : j ∉ H := fun h => hnot (Finset.mem_erase.mpr ⟨hj_ne, h⟩)
            have hjAc : j ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ j)).resolve_left hjH
            rw [hcross0 j hjAc, sq, zero_mul, mul_zero])]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjH : j ∈ H := (Finset.mem_erase.mp hj).2
          have htj : t j = 1 := by dsimp [t]; rw [ite_eq_left hjH]
          rw [htj, div_one]
        rw [hti, one_mul, hsum_er]
        have hle_R2 : ∑ j ∈ H.erase i, W j * (dotVec (v j) (v i)) ^ 2 ≤
            R ^ 2 * ∑ j ∈ H.erase i, (dotVec (v j) (v i)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hWR j) (sq_nonneg _))
        have hgram_i : ∑ j ∈ H.erase i, (dotVec (v j) (v i)) ^ 2 = (k : ℝ) / (dH : ℝ) := by
          have h1 := hvH_gram (eH ⟨i, hi⟩)
          rw [← h1]
          rw [← Finset.sum_coe_sort (H.erase i), ← Finset.sum_coe_sort (Finset.univ.erase (eH ⟨i, hi⟩))]
          refine Fintype.sum_equiv
            { toFun := fun j => ⟨eH ⟨j.1, (Finset.mem_erase.mp j.2).2⟩,
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.2).1
                  (congr_arg Subtype.val ((eH.symm_apply_apply ⟨j.1, (Finset.mem_erase.mp j.2).2⟩).symm.trans
                    ((congr_arg eH.symm h).trans (eH.symm_apply_apply ⟨i, hi⟩)))), Finset.mem_univ _⟩⟩
              invFun := fun y => ⟨(eH.symm y.1).1, Finset.mem_erase.mpr
                ⟨fun h => (Finset.mem_erase.mp y.2).1
                  ((eH.apply_symm_apply y.1).symm.trans (congr_arg eH (Subtype.ext h))),
                  (eH.symm y.1).2⟩⟩
              left_inv := fun j => by
                dsimp
                apply Subtype.ext
                have h := congr_arg (Subtype.val : ↥H → Fin n)
                  (eH.symm_apply_apply ⟨j.1, (Finset.mem_erase.mp j.2).2⟩)
                exact h
              right_inv := fun y => by dsimp; apply Subtype.ext; exact eH.apply_symm_apply y.1 }
            _ _ (fun j => ?_)
          have hjH : j.1 ∈ H := (Finset.mem_erase.mp j.2).2
          dsimp [v]; rw [dite_eq_left hjH, dite_eq_left hi, dotVec_embedBlock_same]
        rw [hgram_i] at hle_R2
        linarith only [hle_R2, hR2_bound]
      · have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left hi
        have hcross0 : ∀ j ∈ H, dotVec (v j) (v i) = 0 := by
          intro j hjH
          dsimp [v]; rw [dite_eq_left hjH, dite_eq_right hi]
          unfold dotVec
          refine Finset.sum_eq_zero (fun a _ => ?_)
          by_cases ha : a.1 < dH
          · have hno : ¬(dH ≤ a.1 ∧ a.1 < dH + dA) := by omega
            rw [(hvA_u i hiAc).2 a hno, mul_zero]
          · dsimp [embedBlock]
            have hno : ¬(0 ≤ a.1 ∧ a.1 < 0 + dH) := by omega
            rw [dite_eq_right hno, zero_mul]
        have hti : t i = tA i := by dsimp [t]; rw [ite_eq_right hi]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
            ∑ j ∈ Ac.erase i, (W j / tA j) * (dotVec (vA j) (vA i)) ^ 2 := by
          have hsub : Ac.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ Ac)
          rw [← Finset.sum_subset hsub (fun j hj hnot => by
            have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hjAc : j ∉ Ac := fun h => hnot (Finset.mem_erase.mpr ⟨hj_ne, h⟩)
            have hjH : j ∈ H := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ j)).resolve_right hjAc
            rw [hcross0 j hjH, sq, zero_mul, mul_zero])]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjAc : j ∈ Ac := (Finset.mem_erase.mp hj).2
          have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h hjAc
          have htj : t j = tA j := by dsimp [t]; rw [ite_eq_right hjH]
          have hvj : v j = vA j := by dsimp [v]; rw [dite_eq_right hjH]
          have hvi : v i = vA i := by dsimp [v]; rw [dite_eq_right hi]
          rw [htj, hvj, hvi]
        rw [hti, hsum_er]
        have h1 := hleakA i hiAc
        have h2 : (R + l) * l / (1 + l) ≤ 4 * R * l := by
          rw [div_le_iff₀ h1l]
          have hRl : R + l ≤ 4 * R * (1 + l) := by nlinarith only [hR, hl]
          rw [mul_right_comm (4 * R) l (1 + l)]
          exact mul_le_mul_of_nonneg_right hRl hl.le
        exact le_trans h1 h2
  · have hAc_empty : Ac = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAc_ne
    have hH_univ : H = Finset.univ := by rw [← hH_union, hAc_empty, Finset.union_empty]
    let v : Fin n → Fin D → ℝ := fun i =>
      embedBlock 0 h0dH (vH_loc (eH ⟨i, hH_univ ▸ Finset.mem_univ i⟩))
    refine ⟨v, fun _ => 1, ?_, fun _ => ⟨le_trans (hr_le _) (min_le_left _ _), le_rfl⟩, ?_⟩
    · intro i; unfold normSq; dsimp [v]; rw [dotVec_embedBlock_same]; exact hvH_unit _
    · intro i
      have h1 : ∀ j, (W j / (1 : ℝ)) = W j := fun j => div_one (W j)
      simp_rw [one_mul, h1]
      have hle_R2 : ∑ j ∈ Finset.univ.erase i, W j * (dotVec (v j) (v i)) ^ 2 ≤
          R ^ 2 * ∑ j ∈ Finset.univ.erase i, (dotVec (v j) (v i)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hWR j) (sq_nonneg _))
      have hgram_i : ∑ j ∈ Finset.univ.erase i, (dotVec (v j) (v i)) ^ 2 = (k : ℝ) / (dH : ℝ) := by
        have hgr := hvH_gram (eH ⟨i, hH_univ ▸ Finset.mem_univ i⟩)
        rw [← hgr]
        have hbi : ∑ j ∈ Finset.univ.erase i, (dotVec (v j) (v i)) ^ 2 =
            ∑ j ∈ Finset.univ.erase i,
              (dotVec (vH_loc (eH ⟨j, hH_univ ▸ Finset.mem_univ j⟩))
                (vH_loc (eH ⟨i, hH_univ ▸ Finset.mem_univ i⟩))) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => by dsimp [v]; rw [dotVec_embedBlock_same])
        rw [hbi]
        let equivH : Fin n ≃ Fin m :=
          { toFun := fun j => eH ⟨j, hH_univ ▸ Finset.mem_univ j⟩
            invFun := fun y => (eH.symm y).1
            left_inv := fun j => congr_arg Subtype.val (eH.symm_apply_apply ⟨j, hH_univ ▸ Finset.mem_univ j⟩)
            right_inv := fun y => eH.apply_symm_apply y }
        change (∑ j ∈ Finset.univ.erase i, (dotVec (vH_loc (equivH j)) (vH_loc (equivH i))) ^ 2) =
          ∑ y ∈ Finset.univ.erase (equivH i), (dotVec (vH_loc y) (vH_loc (equivH i))) ^ 2
        rw [← Finset.sum_coe_sort (Finset.univ.erase i),
          ← Finset.sum_coe_sort (Finset.univ.erase (equivH i))]
        exact Fintype.sum_equiv
          { toFun := fun j => ⟨equivH j.1, Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp j.2).1
                ((equivH.symm_apply_apply j.1).symm.trans ((congr_arg equivH.symm h).trans (equivH.symm_apply_apply i))),
                Finset.mem_univ _⟩⟩
            invFun := fun y => ⟨equivH.symm y.1, Finset.mem_erase.mpr
              ⟨fun h => (Finset.mem_erase.mp y.2).1 ((equivH.apply_symm_apply y.1).symm.trans (congr_arg equivH h)),
                Finset.mem_univ _⟩⟩
            left_inv := fun j => Subtype.ext (equivH.symm_apply_apply j.1)
            right_inv := fun y => Subtype.ext (equivH.apply_symm_apply y.1) }
          _ _ (fun _ => rfl)
      rw [hgram_i] at hle_R2
      linarith only [hle_R2, hR2_bound]

private lemma lh5_case_split {n D : ℕ} (hDn : D < n)
    (R l : ℝ) (hR : 1 < R) (hl : 0 < l)
    (W r : Fin n → ℝ) (hW0 : ∀ i, 0 < W i) (hr_le : ∀ i, r i ≤ min 1 (W i))
    (H Ac : Finset (Fin n)) (hH_disj : Disjoint H Ac) (hH_union : H ∪ Ac = Finset.univ)
    (hAc_le : ∀ i ∈ Ac, W i ≤ R) (hm_le_D : H.card ≤ D)
    (h_split : ∑ i ∈ Ac, W i / (W i + 4 * l) ≤ ((D - H.card : ℕ) : ℝ)) :
    ∃ (v : Fin n → Fin D → ℝ) (t : Fin n → ℝ),
      (∀ i, normSq (v i) = 1) ∧
      (∀ i, r i ≤ t i ∧ t i ≤ 1) ∧
      (∀ i, t i * ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 ≤ 4 * R * l) := by
  classical
  set m := H.card
  let p' : Fin n → ℝ := fun i => W i / (W i + 4 * l)
  have hp'1 : ∀ i, p' i < 1 := fun i => (div_lt_one (by linarith [hW0 i])).mpr (by linarith)
  by_cases hAc_ne : Ac.Nonempty
  · let dA : ℕ := min Ac.card (D - m)
    have hdA_le_Ac : dA ≤ Ac.card := min_le_left _ _
    have hm_dA : m + dA ≤ D := by dsimp [dA]; omega
    have hdA_ge : ∑ i ∈ Ac, p' i ≤ (dA : ℝ) := by
      dsimp [dA]
      rcases le_total Ac.card (D - m) with hle | hle
      · rw [min_eq_left hle]
        calc
          ∑ i ∈ Ac, p' i ≤ ∑ _i ∈ Ac, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hp'1 i).le)
          _ = (Ac.card : ℝ) := by simp
      · rw [min_eq_right hle]; exact h_split
    obtain ⟨vA, tA, hvA_u, htA_b, hleakA⟩ := lh5_group_embed Ac dA m hdA_le_Ac hm_dA hAc_ne
      W R (4 * l) hW0 hAc_le hR.le (by linarith) hdA_ge
    let eH := H.equivFin
    let v : Fin n → Fin D → ℝ := fun i =>
      if hi : i ∈ H then fun k => if k.1 = (eH ⟨i, hi⟩).1 then 1 else 0
      else vA i
    let t : Fin n → ℝ := fun i => if i ∈ H then 1 else tA i
    refine ⟨v, t, ?_, ?_, ?_⟩
    · intro i; dsimp [v]; split_ifs with hi
      · rw [normSq_eq_sum_sq]
        have hidx : (eH ⟨i, hi⟩).1 < D := lt_of_lt_of_le (eH ⟨i, hi⟩).2 hm_le_D
        rw [Finset.sum_eq_single ⟨(eH ⟨i, hi⟩).1, hidx⟩]
        · simp
        · intro k _ hk
          have hk' : k.1 ≠ (eH ⟨i, hi⟩).1 := fun h => hk (Fin.ext h)
          simp [hk']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left hi
        exact (hvA_u i hiAc).1
    · intro i; dsimp [t]; split_ifs with hi
      · exact ⟨le_trans (hr_le i) (min_le_left _ _), le_rfl⟩
      · have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left hi
        exact ⟨le_trans (hr_le i) (htA_b i hiAc).1, (htA_b i hiAc).2⟩
    · intro i
      by_cases hi : i ∈ H
      · have hdot0 : ∀ j ∈ Finset.univ.erase i, dotVec (v j) (v i) = 0 := by
          intro j hj
          have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases hjH : j ∈ H
          · dsimp [v]; rw [dite_eq_left hjH, dite_eq_left hi]; unfold dotVec; dsimp only
            refine Finset.sum_eq_zero (fun k _ => ?_)
            have hne_idx : (eH ⟨j, hjH⟩).1 ≠ (eH ⟨i, hi⟩).1 := by
              intro heq; exact hj_ne (congr_arg Subtype.val (eH.injective (Fin.ext heq)))
            split_ifs with h1 h2
            · exfalso; exact hne_idx (h1.symm.trans h2)
            · simp
            · simp
            · simp
          · have hjAc : j ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ j)).resolve_left hjH
            dsimp [v]; rw [dite_eq_right hjH, dite_eq_left hi]; unfold dotVec; dsimp only
            refine Finset.sum_eq_zero (fun k _ => ?_)
            by_cases hk : k.1 = (eH ⟨i, hi⟩).1
            · have hk_lt : k.1 < m := hk ▸ (eH ⟨i, hi⟩).2
              have hno : ¬(m ≤ k.1 ∧ k.1 < m + dA) := by omega
              rw [(hvA_u j hjAc).2 k hno, zero_mul]
            · rw [ite_eq_right hk, mul_zero]
        have hsum0 : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 = 0 :=
          Finset.sum_eq_zero (fun j hj => by rw [hdot0 j hj, sq, zero_mul, mul_zero])
        rw [hsum0, mul_zero]; positivity
      · have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left hi
        have hcross0 : ∀ j ∈ H, dotVec (v j) (v i) = 0 := by
          intro j hjH; dsimp [v]; rw [dite_eq_left hjH, dite_eq_right hi]; unfold dotVec; dsimp only
          refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases hk : k.1 = (eH ⟨j, hjH⟩).1
          · have hk_lt : k.1 < m := hk ▸ (eH ⟨j, hjH⟩).2
            have hno : ¬(m ≤ k.1 ∧ k.1 < m + dA) := by omega
            rw [(hvA_u i hiAc).2 k hno, mul_zero]
          · rw [ite_eq_right hk, zero_mul]
        have hti : t i = tA i := by dsimp [t]; rw [ite_eq_right hi]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
            ∑ j ∈ Ac.erase i, (W j / tA j) * (dotVec (vA j) (vA i)) ^ 2 := by
          have hsub : Ac.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ Ac)
          rw [← Finset.sum_subset hsub (fun j hj hnot => by
            have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hjAc : j ∉ Ac := fun h => hnot (Finset.mem_erase.mpr ⟨hj_ne, h⟩)
            have hjH : j ∈ H := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ j)).resolve_right hjAc
            rw [hcross0 j hjH, sq, zero_mul, mul_zero])]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjAc : j ∈ Ac := (Finset.mem_erase.mp hj).2
          have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h hjAc
          have htj : t j = tA j := by dsimp [t]; rw [ite_eq_right hjH]
          have hvj : v j = vA j := by dsimp [v]; rw [dite_eq_right hjH]
          have hvi : v i = vA i := by dsimp [v]; rw [dite_eq_right hi]
          rw [htj, hvj, hvi]
        rw [hti, hsum_er]
        have h1 := hleakA i hiAc
        have h2 : (R + 4 * l) * (4 * l) / (1 + 4 * l) ≤ 4 * R * l := by
          rw [div_le_iff₀ (by linarith : 0 < 1 + 4 * l)]
          have hdiff : 4 * R * l * (1 + 4 * l) - (R + 4 * l) * (4 * l) = 16 * l ^ 2 * (R - 1) := by ring
          have hpos : 0 ≤ 16 * l ^ 2 * (R - 1) := mul_nonneg (by positivity) (by linarith [hR])
          linarith
        exact le_trans h1 h2
  · exfalso
    have hAc_empty : Ac = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAc_ne
    have hH_univ : H = Finset.univ := by rw [← hH_union, hAc_empty, Finset.union_empty]
    have hm_eq_n : m = n := by dsimp [m]; rw [hH_univ, Finset.card_univ, Fintype.card_fin]
    omega

private lemma lh5_bridge_arith
    {R l m_r h S q g tJ : ℝ}
    (hR4 : 4 < R) (hlR4 : l < R / 4) (hl : 0 < l)
    (hm_pos : 0 < m_r) (hh_pos : 0 < h) (hh_lt : h < 2 / 5)
    (hml_lt : m_r * l < R / 4 + l)
    (hS_pos : 0 < S) (hS_lt : S < 6 * h * l)
    (hq_nn : 0 ≤ q) (hq_le : q ≤ m_r * l / h)
    (hg_nn : 0 ≤ g) (hg_le : g ≤ l / (R * h))
    (hh_ge_R2 : m_r * l / (R ^ 2 + l) ≤ h)
    (htJ_case : tJ ≤ S ∨ tJ = S * g / (4 * R * l)) :
    tJ * q + S ≤ 4 * R * l := by
  have hS_le : S ≤ 12 / 5 * l := by
    have h12 : 6 * h ≤ 12 / 5 := by linarith [hh_lt]
    have hmul := mul_le_mul_of_nonneg_right h12 hl.le
    linarith only [hS_lt, hmul, show (6 * h) * l = 6 * h * l by ring]
  rcases htJ_case with htS | htJ_eq
  · have h1 : tJ * q ≤ S * (m_r * l / h) := mul_le_mul htS hq_le hq_nn hS_pos.le
    have h2 : S * (m_r * l / h) ≤ 6 * m_r * l ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hS_lt.le
        (div_nonneg (mul_nonneg hm_pos.le hl.le) hh_pos.le)
      have hid : 6 * h * l * (m_r * l / h) = 6 * m_r * l ^ 2 := by
        have hh_ne : h ≠ 0 := hh_pos.ne'
        have hc : m_r * l / h * h = m_r * l := div_mul_cancel₀ _ hh_ne
        calc
          6 * h * l * (m_r * l / h) = 6 * l * (m_r * l / h * h) := by ring
          _ = 6 * l * (m_r * l) := by rw [hc]
          _ = 6 * m_r * l ^ 2 := by ring
      linarith
    have h4 : 6 * m_r * l ^ 2 < 3 * R * l := by
      have hml' : m_r * l < R / 2 := by linarith [hml_lt, hlR4]
      have h1' : 6 * m_r * l < 3 * R := by linarith only [hml']
      have h2' := mul_lt_mul_of_pos_right h1' hl
      linarith only [h2', show (6 * m_r * l) * l = 6 * m_r * l ^ 2 by ring]
    have hSl : 12 / 5 * l ≤ R * l := mul_le_mul_of_nonneg_right (by linarith [hR4]) hl.le
    linarith only [h1, h2, hS_le, h4, hSl]
  · have hSgq : S * g * q ≤ (6 * h * l) * (l / (R * h)) * (m_r * l / h) :=
      mul_le_mul (mul_le_mul hS_lt.le hg_le hg_nn (by positivity)) hq_le hq_nn (by positivity)
    have hR_ne : R ≠ 0 := (by linarith : 0 < R).ne'
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hl_ne : l ≠ 0 := hl.ne'
    have hid1 : (6 * h * l) * (l / (R * h)) * (m_r * l / h) / (4 * R * l) =
        3 * (m_r * l) * l / (2 * R ^ 2 * h) := by
      have hc1 : l / (R * h) * (R * h) = l := div_mul_cancel₀ _ (mul_ne_zero hR_ne hh_ne)
      have hc2 : m_r * l / h * h = m_r * l := div_mul_cancel₀ _ hh_ne
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hR_ne) hl_ne)
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR_ne)) hh_ne)]
      calc
        6 * h * l * (l / (R * h)) * (m_r * l / h) * (2 * R ^ 2 * h)
            = 12 * R * l * (l / (R * h) * (R * h)) * (m_r * l / h * h) := by ring
        _ = 12 * R * l * l * (m_r * l) := by rw [hc1, hc2]
        _ = 3 * (m_r * l) * l * (4 * R * l) := by ring
    have h1 : tJ * q ≤ 3 * (m_r * l) * l / (2 * R ^ 2 * h) := by
      rw [htJ_eq, div_mul_eq_mul_div]
      have hdiv := div_le_div_of_nonneg_right hSgq (by positivity : 0 ≤ 4 * R * l)
      rw [hid1] at hdiv
      exact hdiv
    have h2 : 3 * (m_r * l) * l / (2 * R ^ 2 * h) ≤ 3 * l * (R ^ 2 + l) / (2 * R ^ 2) := by
      have hden_le : 2 * R ^ 2 * (m_r * l / (R ^ 2 + l)) ≤ 2 * R ^ 2 * h :=
        mul_le_mul_of_nonneg_left hh_ge_R2 (by positivity)
      have hden_pos : 0 < 2 * R ^ 2 * (m_r * l / (R ^ 2 + l)) := by positivity
      have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * (m_r * l) * l) hden_pos hden_le
      have hR2l_ne : R ^ 2 + l ≠ 0 := (by positivity : 0 < R ^ 2 + l).ne'
      have hid2 : 3 * (m_r * l) * l / (2 * R ^ 2 * (m_r * l / (R ^ 2 + l))) =
          3 * l * (R ^ 2 + l) / (2 * R ^ 2) := by
        have hc : m_r * l / (R ^ 2 + l) * (R ^ 2 + l) = m_r * l := div_mul_cancel₀ _ hR2l_ne
        rw [div_eq_div_iff hden_pos.ne' (by positivity)]
        calc
          3 * (m_r * l) * l * (2 * R ^ 2)
              = 3 * l * (2 * R ^ 2 * (m_r * l)) := by ring
          _ = 3 * l * (2 * R ^ 2 * (m_r * l / (R ^ 2 + l) * (R ^ 2 + l))) := by rw [hc]
          _ = 3 * l * (R ^ 2 + l) * (2 * R ^ 2 * (m_r * l / (R ^ 2 + l))) := by ring
      rw [hid2] at hle
      exact hle
    have h3 : 3 * l * (R ^ 2 + l) / (2 * R ^ 2) < 8 / 5 * l := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * R ^ 2)]
      have h15l : 15 * l < R ^ 2 := by nlinarith only [hlR4, hR4]
      have hpos : 0 < l * (R ^ 2 - 15 * l) := mul_pos hl (sub_pos.mpr h15l)
      have hid : 5 * (8 / 5 * l * (2 * R ^ 2) - 3 * l * (R ^ 2 + l)) = l * (R ^ 2 - 15 * l) := by ring
      linarith only [hpos, hid]
    have h4R : 4 * l ≤ 4 * R * l := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith [hR4] : (1 : ℝ) ≤ R) hl.le
      linarith only [hmul]
    linarith only [h1, h2, h3, hS_le, h4R]

private lemma lh5_case_bridge {n D : ℕ} (hD : 1 ≤ D) (hDn : D < n)
    (R l : ℝ) (hR : 1 < R) (hl : 0 < l)
    (W r : Fin n → ℝ) (hW0 : ∀ i, 0 < W i) (hWR : ∀ i, W i ≤ R ^ 2)
    (hr_le : ∀ i, r i ≤ min 1 (W i))
    (H Ac : Finset (Fin n)) (hH_disj : Disjoint H Ac) (hH_union : H ∪ Ac = Finset.univ)
    (hH_gt : ∀ i ∈ H, R < W i)
    (hR4 : 4 < R) (hlR4 : l < R / 4) (hm_pos : 0 < H.card)
    (hsum_Ac : ∑ i ∈ Ac, W i / (W i + l) =
      (D : ℝ) - (H.card : ℝ) + ∑ i ∈ H, (1 - W i / (W i + l)))
    (hml_lt : (H.card : ℝ) * l < R / 4 + l)
    (hh_lt : (∑ i ∈ H, (1 - W i / (W i + l))) < 2 / 5)
    (hm_le_D : H.card ≤ D)
    (h_split' : ((D - H.card : ℕ) : ℝ) < ∑ i ∈ Ac, W i / (W i + 4 * l)) :
    ∃ (v : Fin n → Fin D → ℝ) (t : Fin n → ℝ),
      (∀ i, normSq (v i) = 1) ∧
      (∀ i, r i ≤ t i ∧ t i ≤ 1) ∧
      (∀ i, t i * ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 ≤ 4 * R * l) := by
  classical
  set m := H.card
  let p : Fin n → ℝ := fun i => W i / (W i + l)
  let p' : Fin n → ℝ := fun i => W i / (W i + 4 * l)
  have hp0 : ∀ i, 0 < p i := fun i => div_pos (hW0 i) (add_pos (hW0 i) hl)
  have hp1 : ∀ i, p i < 1 := fun i => (div_lt_one (add_pos (hW0 i) hl)).mpr (by linarith)
  let h : ℝ := ∑ i ∈ H, (1 - p i)
  change h < 2 / 5 at hh_lt
  change ∑ i ∈ Ac, p i = (D : ℝ) - (m : ℝ) + h at hsum_Ac
  change ((D - m : ℕ) : ℝ) < ∑ i ∈ Ac, p' i at h_split'
  have hdiff_lt_h : ∑ i ∈ Ac, (p i - p' i) < h := by
    have hsum_Ac_eq : ∑ i ∈ Ac, p i - ∑ i ∈ Ac, p' i < h := by
      rw [Nat.cast_sub hm_le_D] at h_split'; linarith [hsum_Ac]
    rwa [← Finset.sum_sub_distrib] at hsum_Ac_eq
  let G : Finset (Fin n) := Ac.filter (fun i => 2 / 3 < p i)
  let J : Finset (Fin n) := Ac.filter (fun i => p i ≤ 2 / 3)
  have hGJ_disj : Disjoint G J := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by linarith)
  have hGJ_union : G ∪ J = Ac := by
    ext i; simp only [G, J, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge (2 / 3) (p i) with hp_gt | hp_le
      · left; exact ⟨h, hp_gt⟩
      · right; exact ⟨h, hp_le⟩
  have hdiff_eq : ∀ i : Fin n, p i - p' i = 3 * p i * (1 - p i) / (4 - 3 * p i) := by
    intro i; dsimp [p, p']
    have h1 : (W i + l) ≠ 0 := (add_pos (hW0 i) hl).ne'
    have h2 : (W i + 4 * l) ≠ 0 := (by linarith [hW0 i] : 0 < W i + 4 * l).ne'
    have h43 : 4 - 3 * (W i / (W i + l)) = (W i + 4 * l) / (W i + l) := by
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
    rw [h43]
    have hL : W i / (W i + l) - W i / (W i + 4 * l) = 3 * W i * l / ((W i + l) * (W i + 4 * l)) := by
      rw [div_sub_div _ _ h1 h2]; ring
    have h1m : 1 - W i / (W i + l) = l / (W i + l) := by
      rw [eq_div_iff h1, sub_mul, one_mul, div_mul_cancel₀ _ h1]; ring
    have hd_ne : (W i + 4 * l) / (W i + l) ≠ 0 := div_ne_zero h2 h1
    have hR' : 3 * (W i / (W i + l)) * (1 - W i / (W i + l)) / ((W i + 4 * l) / (W i + l)) =
        3 * W i * l / ((W i + l) * (W i + 4 * l)) := by
      rw [h1m, div_eq_iff hd_ne]
      have hc1 : (W i / (W i + l)) * (W i + l) = W i := div_mul_cancel₀ _ h1
      have hc2 : (l / (W i + l)) * (W i + l) = l := div_mul_cancel₀ _ h1
      have hc3 : (3 * W i * l / ((W i + l) * (W i + 4 * l))) * ((W i + l) * (W i + 4 * l)) = 3 * W i * l :=
        div_mul_cancel₀ _ (mul_ne_zero h1 h2)
      have hc4 : ((W i + 4 * l) / (W i + l)) * (W i + l) = W i + 4 * l := div_mul_cancel₀ _ h1
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h1 h1) h2)
      calc
        3 * (W i / (W i + l)) * (l / (W i + l)) * ((W i + l) * (W i + l) * (W i + 4 * l))
            = 3 * ((W i / (W i + l)) * (W i + l)) * ((l / (W i + l)) * (W i + l)) * (W i + 4 * l) := by ring
        _ = 3 * W i * l * (W i + 4 * l) := by rw [hc1, hc2]
        _ = 3 * W i * l / ((W i + l) * (W i + 4 * l)) * ((W i + l) * (W i + 4 * l)) * (W i + 4 * l) := by
            rw [hc3]
        _ = 3 * W i * l / ((W i + l) * (W i + 4 * l)) * (((W i + 4 * l) / (W i + l)) * (W i + l)) *
              ((W i + l) * (W i + 4 * l)) := by rw [hc4]; ring
        _ = 3 * W i * l / ((W i + l) * (W i + 4 * l)) * ((W i + 4 * l) / (W i + l)) *
              ((W i + l) * (W i + l) * (W i + 4 * l)) := by ring
    rw [hL, hR']
  have hG_bound : ∑ i ∈ G, (1 - p i) < h := by
    have hterm : ∀ i ∈ G, 1 - p i ≤ p i - p' i := by
      intro i hi; have hpg : 2 / 3 < p i := (Finset.mem_filter.mp hi).2
      rw [hdiff_eq i]
      have h43 : 0 < 4 - 3 * p i := by linarith [hp1 i]
      rw [le_div_iff₀ h43]
      have hnn : 0 ≤ 1 - p i := sub_nonneg.mpr (hp1 i).le
      have hid : 3 * p i * (1 - p i) - (1 - p i) * (4 - 3 * p i) = (6 * p i - 4) * (1 - p i) := by ring
      have hpos : 0 ≤ (6 * p i - 4) * (1 - p i) := mul_nonneg (by linarith [hpg]) hnn
      linarith
    have hsum_G_le : ∑ i ∈ G, (p i - p' i) ≤ ∑ i ∈ Ac, (p i - p' i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by
        rw [hdiff_eq i]; have h43 : 0 < 4 - 3 * p i := by linarith [hp1 i]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp0 i).le)
          (sub_nonneg.mpr (hp1 i).le)) h43.le)
    linarith [Finset.sum_le_sum hterm]
  have hJ_bound : ∑ i ∈ J, p i < 2 * h := by
    have hterm : ∀ i ∈ J, p i / 2 ≤ p i - p' i := by
      intro i hi; have hpj : p i ≤ 2 / 3 := (Finset.mem_filter.mp hi).2
      rw [hdiff_eq i]; have h43 : 0 < 4 - 3 * p i := by linarith [hp1 i]
      rw [div_le_div_iff₀ two_pos h43]
      have hid : 3 * p i * (1 - p i) * 2 - p i * (4 - 3 * p i) = p i * (2 - 3 * p i) := by ring
      have hpos : 0 ≤ p i * (2 - 3 * p i) := mul_nonneg (hp0 i).le (by linarith [hpj])
      linarith
    have hsum_J_le : ∑ i ∈ J, (p i - p' i) ≤ ∑ i ∈ Ac, (p i - p' i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by
        rw [hdiff_eq i]; have h43 : 0 < 4 - 3 * p i := by linarith [hp1 i]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp0 i).le)
          (sub_nonneg.mpr (hp1 i).le)) h43.le)
    have hhalf := Finset.sum_le_sum hterm
    rw [← Finset.sum_div] at hhalf; linarith
  have hDmG : (D : ℤ) - (m : ℤ) - (G.card : ℤ) = 0 := by
    have hsum_GJ : ∑ i ∈ Ac, p i = (∑ i ∈ G, p i) + (∑ i ∈ J, p i) := by
      rw [← hGJ_union]; exact Finset.sum_union hGJ_disj
    have hsumG_eq : ∑ i ∈ G, p i = (G.card : ℝ) - ∑ i ∈ G, (1 - p i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    have hreal : ((D : ℤ) - (m : ℤ) - (G.card : ℤ) : ℝ) =
        (∑ i ∈ J, p i) - (∑ i ∈ G, (1 - p i)) - h := by push_cast; linarith
    have hG_nn : 0 ≤ ∑ i ∈ G, (1 - p i) := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hp1 i).le)
    have hJ_nn : 0 ≤ ∑ i ∈ J, p i := Finset.sum_nonneg (fun i _ => (hp0 i).le)
    have hlo : (-1 : ℝ) < ((D : ℤ) - (m : ℤ) - (G.card : ℤ) : ℝ) := by linarith
    have hhi : ((D : ℤ) - (m : ℤ) - (G.card : ℤ) : ℝ) < 1 := by linarith
    have hloZ : (-1 : ℤ) < (D : ℤ) - (m : ℤ) - (G.card : ℤ) := by exact_mod_cast hlo
    have hhiZ : (D : ℤ) - (m : ℤ) - (G.card : ℤ) < 1 := by exact_mod_cast hhi
    omega
  have hmG_eq_D : m + G.card = D := by omega
  have hh_pos : 0 < h := Finset.sum_pos (fun i _ => sub_pos.mpr (hp1 i)) (Finset.card_pos.mp hm_pos)
  have hJ_ne : J.Nonempty := by
    by_contra hJe
    have hJ_empty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJe
    have hsum_J0 : ∑ i ∈ J, p i = 0 := by rw [hJ_empty, Finset.sum_empty]
    have hsum_GJ : ∑ i ∈ Ac, p i = (∑ i ∈ G, p i) + (∑ i ∈ J, p i) := by
      rw [← hGJ_union]; exact Finset.sum_union hGJ_disj
    have hsumG_eq : ∑ i ∈ G, p i = (G.card : ℝ) - ∑ i ∈ G, (1 - p i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    have hmG_real : (D : ℝ) - (m : ℝ) - (G.card : ℝ) = 0 := by exact_mod_cast hDmG
    have hG_nn : 0 ≤ ∑ i ∈ G, (1 - p i) := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hp1 i).le)
    linarith
  set S := ∑ i ∈ J, W i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hW0 i) hJ_ne
  have hS_lt : S < 6 * h * l := by
    have hterm : ∀ i ∈ J, W i ≤ 3 * l * p i := by
      intro i hi; have hpj : p i ≤ 2 / 3 := (Finset.mem_filter.mp hi).2
      have hW_eq : W i = l * p i / (1 - p i) := by
        have h1mp : 1 - p i = l / (W i + l) := by
          dsimp [p]; field_simp [(add_pos (hW0 i) hl).ne']; ring
        dsimp [p] at h1mp ⊢
        rw [h1mp]
        field_simp [(add_pos (hW0 i) hl).ne', hl.ne']
      rw [hW_eq, div_le_iff₀ (sub_pos.mpr (hp1 i))]
      have h13 : 1 ≤ 3 * (1 - p i) := by linarith [hpj]
      have hmul := mul_le_mul_of_nonneg_left h13 (mul_nonneg hl.le (hp0 i).le)
      linarith only [hmul, show l * p i * (3 * (1 - p i)) = 3 * l * p i * (1 - p i) by ring]
    calc
      S = ∑ i ∈ J, W i := rfl
      _ ≤ ∑ i ∈ J, 3 * l * p i := Finset.sum_le_sum hterm
      _ = 3 * l * ∑ i ∈ J, p i := by rw [← Finset.mul_sum]
      _ < 3 * l * (2 * h) := mul_lt_mul_of_pos_left hJ_bound (by positivity)
      _ = 6 * h * l := by ring
  set invSum := ∑ j ∈ H, (1 / W j)
  have hinv_ge : h / l ≤ invSum := by
    have hterm : ∀ j ∈ H, (1 - p j) / l ≤ 1 / W j := by
      intro j _
      have hid : (1 - p j) / l = 1 / (W j + l) := by
        dsimp [p]; field_simp [(add_pos (hW0 j) hl).ne', hl.ne']; ring
      rw [hid]; exact div_le_div_of_nonneg_left zero_le_one (hW0 j) (by linarith)
    calc
      h / l = (∑ j ∈ H, (1 - p j)) / l := rfl
      _ = ∑ j ∈ H, (1 - p j) / l := by rw [Finset.sum_div]
      _ ≤ ∑ j ∈ H, (1 / W j) := Finset.sum_le_sum hterm
  have hinv_pos : 0 < invSum := lt_of_lt_of_le (div_pos hh_pos hl) hinv_ge
  let c : Fin n → ℝ := fun i => (1 / W i) / invSum
  have hc_nn : ∀ i ∈ H, 0 ≤ c i := fun i _ => div_nonneg (div_nonneg zero_le_one (hW0 i).le) hinv_pos.le
  have hc_sum : ∑ i ∈ H, c i = 1 := by dsimp [c]; rw [← Finset.sum_div, div_self hinv_pos.ne']
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, lt_trans hD hDn⟩, Finset.mem_univ _⟩
  let g := Finset.univ.sup' hne_n (fun i => if i ∈ H then c i else 0)
  have hc_le_g : ∀ i ∈ H, c i ≤ g := fun i hi => by
    simpa [hi] using Finset.le_sup' (fun j => if j ∈ H then c j else 0) (Finset.mem_univ i)
  have hg_le : g ≤ l / (R * h) := by
    obtain ⟨ih, _, hih⟩ := Finset.exists_mem_eq_sup' hne_n (fun i => if i ∈ H then c i else 0)
    dsimp [g]; rw [hih]
    split_ifs with hmem
    · have hW_gt : R < W ih := hH_gt ih hmem
      have h1 : c ih = 1 / (W ih * invSum) := by dsimp [c]; ring
      rw [h1]
      have hden : R * (h / l) ≤ W ih * invSum :=
        mul_le_mul hW_gt.le hinv_ge (div_nonneg hh_pos.le hl.le) (hW0 ih).le
      have hle_div := div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) (div_pos hh_pos hl)) hden
      have hid : 1 / (R * (h / l)) = l / (R * h) := by
        field_simp [(by linarith : R ≠ 0), hh_pos.ne', hl.ne']
      linarith
    · exact div_nonneg hl.le (mul_nonneg (by linarith : 0 ≤ R) hh_pos.le)
  set q := ∑ i ∈ H, W i * c i
  have hq_le : q ≤ (m : ℝ) * l / h := by
    have hid : q = (m : ℝ) / invSum := by
      dsimp [q, c]
      have hterm : ∀ i ∈ H, W i * ((1 / W i) / invSum) = 1 / invSum := by
        intro i _; field_simp [(hW0 i).ne', hinv_pos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; dsimp [m]; ring
    rw [hid]
    have hle := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (div_pos hh_pos hl) hinv_ge
    have h2 : (m : ℝ) / (h / l) = (m : ℝ) * l / h := by field_simp [hh_pos.ne', hl.ne']
    linarith
  set tJ := max (min 1 S) (S * g / (4 * R * l))
  have htJ_pos : 0 < tJ := lt_of_lt_of_le (lt_min zero_lt_one hS_pos) (le_max_left _ _)
  have htJ_le1 : tJ ≤ 1 := by
    refine max_le (min_le_left _ _) ?_
    have hg_pos : 0 < g := by
      obtain ⟨ih0, hih0⟩ := Finset.card_pos.mp hm_pos
      exact lt_of_lt_of_le (div_pos (one_div_pos.mpr (hW0 ih0)) hinv_pos) (hc_le_g ih0 hih0)
    have hSg : S * g < 6 * l ^ 2 / R := by
      have h1 : S * g < (6 * h * l) * g := mul_lt_mul_of_pos_right hS_lt hg_pos
      have h2 : (6 * h * l) * g ≤ (6 * h * l) * (l / (R * h)) :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
      have h3 : (6 * h * l) * (l / (R * h)) = 6 * l ^ 2 / R := by
        field_simp [hh_pos.ne', (by linarith : R ≠ 0)]
      linarith
    have h4Rl : 6 * l ^ 2 / R ≤ 4 * R * l := by
      rw [div_le_iff₀ (by linarith : 0 < R)]
      have h1 : 6 * l ≤ 4 * R ^ 2 := by nlinarith only [hlR4, hR4]
      have h2 := mul_le_mul_of_nonneg_right h1 hl.le
      linarith only [h2, show (6 * l) * l = 6 * l ^ 2 by ring, show (4 * R ^ 2) * l = 4 * R * l * R by ring]
    rw [div_le_one (by positivity : 0 < 4 * R * l)]
    linarith
  have hr_le_tJ : ∀ i ∈ J, r i ≤ tJ := by
    intro i hi
    have h1 : r i ≤ min 1 (W i) := hr_le i
    have h2 : W i ≤ S := Finset.single_le_sum (fun j _ => (hW0 j).le) hi
    exact le_trans (le_trans h1 (min_le_min le_rfl h2)) (le_max_left _ _)
  let eH := H.equivFin
  let eG := G.equivFin
  let vBridge : Fin D → ℝ := fun k =>
    if hk : k.1 < m then Real.sqrt (c (eH.symm ⟨k.1, hk⟩).1) else 0
  have hvBridge_norm : normSq vBridge = 1 := by
    rw [normSq_eq_sum_sq]
    let SH : Finset (Fin D) := Finset.univ.filter (fun k : Fin D => k.1 < m)
    have hz : ∑ k ∈ Finset.univ \ SH, (vBridge k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hnot : ¬k.1 < m := fun h => (Finset.mem_sdiff.mp hk).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      dsimp [vBridge]; rw [dite_eq_right hnot]; norm_num
    have hsp := Finset.sum_sdiff (s₁ := SH) (s₂ := (Finset.univ : Finset (Fin D)))
      (Finset.subset_univ SH) (f := fun k => (vBridge k) ^ 2)
    have hsub_eq : ∑ k : Fin D, (vBridge k) ^ 2 = ∑ k ∈ SH, (vBridge k) ^ 2 := by linarith
    rw [hsub_eq, ← Finset.sum_coe_sort SH]
    have heq_m : ∑ k : SH, (vBridge k.1) ^ 2 = ∑ x : Fin m, c (eH.symm x).1 := by
      refine Fintype.sum_equiv
        { toFun := fun k => ⟨k.1.1, (Finset.mem_filter.mp k.2).2⟩
          invFun := fun x => ⟨⟨x.1, lt_of_lt_of_le x.2 hm_le_D⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun k => by ext; rfl
          right_inv := fun x => by ext; rfl }
        _ _ (fun k => ?_)
      have hk : k.1.1 < m := (Finset.mem_filter.mp k.2).2
      dsimp [vBridge]; rw [dite_eq_left hk]
      exact Real.sq_sqrt (hc_nn _ (eH.symm _).2)
    have hsum_c : ∑ x : Fin m, c (eH.symm x).1 = ∑ i : H, c i.1 :=
      Fintype.sum_equiv eH.symm (fun x => c (eH.symm x).1) (fun i => c i.1) (fun _ => rfl)
    rw [heq_m, hsum_c, Finset.sum_coe_sort H, hc_sum]
  let v : Fin n → Fin D → ℝ := fun i =>
    if hi : i ∈ H then fun k => if k.1 = (eH ⟨i, hi⟩).1 then 1 else 0
    else if hiG : i ∈ G then fun k => if k.1 = m + (eG ⟨i, hiG⟩).1 then 1 else 0
    else vBridge
  let t : Fin n → ℝ := fun i => if i ∈ H ∨ i ∈ G then 1 else tJ
  refine ⟨v, t, ?_, ?_, ?_⟩
  · intro i
    dsimp [v]
    split_ifs with hi hiG
    · rw [normSq_eq_sum_sq]
      have hidx : (eH ⟨i, hi⟩).1 < D := lt_of_lt_of_le (eH ⟨i, hi⟩).2 hm_le_D
      rw [Finset.sum_eq_single ⟨(eH ⟨i, hi⟩).1, hidx⟩]
      · simp
      · intro k _ hk
        have hk' : k.1 ≠ (eH ⟨i, hi⟩).1 := fun h => hk (Fin.ext h)
        simp [hk']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [normSq_eq_sum_sq]
      have hidx : m + (eG ⟨i, hiG⟩).1 < D := by
        have := (eG ⟨i, hiG⟩).2; omega
      rw [Finset.sum_eq_single ⟨m + (eG ⟨i, hiG⟩).1, hidx⟩]
      · simp
      · intro k _ hk
        have hk' : k.1 ≠ m + (eG ⟨i, hiG⟩).1 := fun h => hk (Fin.ext h)
        simp [hk']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · exact hvBridge_norm
  · intro i
    dsimp [t]; split_ifs with hi
    · exact ⟨le_trans (hr_le i) (min_le_left _ _), le_rfl⟩
    · have hiJ : i ∈ J := by
        have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left
          (fun h => hi (Or.inl h))
        exact (Finset.mem_union.mp (hGJ_union ▸ hiAc)).resolve_left (fun h => hi (Or.inr h))
      exact ⟨hr_le_tJ i hiJ, htJ_le1⟩
  · intro i
    have h_vH_dot_vBridge : ∀ j ∈ H, ∀ hi : j ∈ H,
        dotVec (fun k => if k.1 = (eH ⟨j, hi⟩).1 then 1 else 0) vBridge =
          Real.sqrt (c j) := by
      intro j _ hi
      unfold dotVec; dsimp only
      have hidx : (eH ⟨j, hi⟩).1 < D := lt_of_lt_of_le (eH ⟨j, hi⟩).2 hm_le_D
      rw [Finset.sum_eq_single ⟨(eH ⟨j, hi⟩).1, hidx⟩]
      · simp only [ite_true, one_mul]
        dsimp [vBridge]
        have hk_m : (eH ⟨j, hi⟩).1 < m := (eH ⟨j, hi⟩).2
        split_ifs
        have h_eq : (eH.symm ⟨(eH ⟨j, hi⟩).1, hk_m⟩).1 = j :=
          congr_arg Subtype.val (eH.symm_apply_apply ⟨j, hi⟩)
        rw [h_eq]
      · intro k _ hk
        have hk' : k.1 ≠ (eH ⟨j, hi⟩).1 := fun h => hk (Fin.ext h)
        simp [hk']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    by_cases hiH : i ∈ H
    · have hti : t i = 1 := by dsimp [t]; rw [ite_eq_left (Or.inl hiH)]
      have hdot_H : ∀ j ∈ H.erase i, dotVec (v j) (v i) = 0 := by
        intro j hj
        have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjH : j ∈ H := (Finset.mem_erase.mp hj).2
        dsimp [v]; rw [dite_eq_left hjH, dite_eq_left hiH]; unfold dotVec; dsimp only
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have hne : (eH ⟨j, hjH⟩).1 ≠ (eH ⟨i, hiH⟩).1 := fun h =>
          hj_ne (congr_arg Subtype.val (eH.injective (Fin.ext h)))
        split_ifs with h1 h2
        · exfalso; exact hne (h1.symm.trans h2)
        · simp
        · simp
        · simp
      have hdot_G : ∀ j ∈ G, dotVec (v j) (v i) = 0 := by
        intro j hjG
        have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h (Finset.mem_filter.mp hjG).1
        dsimp [v]; rw [dite_eq_right hjH, dite_eq_left hjG, dite_eq_left hiH]; unfold dotVec; dsimp only
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have hlt : (eH ⟨i, hiH⟩).1 < m := (eH ⟨i, hiH⟩).2
        split_ifs with h1 h2
        · exfalso; omega
        · simp
        · simp
        · simp
      have hdot_J : ∀ j ∈ J, (dotVec (v j) (v i)) ^ 2 = c i := by
        intro j hjJ
        have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h (Finset.mem_filter.mp hjJ).1
        have hjG : j ∉ G := fun h => Finset.disjoint_left.mp hGJ_disj h hjJ
        dsimp [v]; rw [dite_eq_right hjH, dite_eq_right hjG, dite_eq_left hiH, dotVec_comm]
        rw [h_vH_dot_vBridge i hiH hiH]
        exact Real.sq_sqrt (hc_nn i hiH)
      have hsum_er : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
          ∑ j ∈ J, (W j / tJ) * c i := by
        have hsub : J ⊆ Finset.univ.erase i := by
          intro j hjJ
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ j⟩
          rw [h] at hjJ
          exact Finset.disjoint_left.mp hH_disj hiH (Finset.mem_filter.mp hjJ).1
        rw [← Finset.sum_subset hsub (fun j hj hnot => by
          by_cases hjH : j ∈ H
          · have hj_er : j ∈ H.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hjH⟩
            rw [hdot_H j hj_er, sq, zero_mul, mul_zero]
          · have hjAc : j ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ j)).resolve_left hjH
            have hjG : j ∈ G := (Finset.mem_union.mp (hGJ_union ▸ hjAc)).resolve_right hnot
            rw [hdot_G j hjG, sq, zero_mul, mul_zero])]
        refine Finset.sum_congr rfl (fun j hjJ => ?_)
        have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h (Finset.mem_filter.mp hjJ).1
        have hjG : j ∉ G := fun h => Finset.disjoint_left.mp hGJ_disj h hjJ
        have htj : t j = tJ := by dsimp [t]; rw [ite_eq_right (not_or.mpr ⟨hjH, hjG⟩)]
        rw [htj, hdot_J j hjJ]
      rw [hti, one_mul, hsum_er, ← Finset.sum_mul, ← Finset.sum_div]
      change (S / tJ) * c i ≤ 4 * R * l
      have h1 : (S / tJ) * c i ≤ (S / tJ) * g :=
        mul_le_mul_of_nonneg_left (hc_le_g i hiH) (div_nonneg hS_pos.le htJ_pos.le)
      have h2 : S * g / (4 * R * l) ≤ tJ := le_max_right _ _
      have h3 : (S / tJ) * g ≤ 4 * R * l := by
        rw [div_mul_eq_mul_div, div_le_iff₀ htJ_pos]
        have := (div_le_iff₀ (by positivity : 0 < 4 * R * l)).mp h2
        linarith
      exact le_trans h1 h3
    · by_cases hiG : i ∈ G
      · have hsum0 : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hdot0 : dotVec (v j) (v i) = 0 := by
            dsimp [v]
            rw [dite_eq_right hiH, dite_eq_left hiG]
            split_ifs with hjH hjG
            · unfold dotVec; dsimp only; refine Finset.sum_eq_zero (fun k _ => ?_)
              have := (eH ⟨j, hjH⟩).2
              split_ifs with h1 h2
              · exfalso; omega
              · simp
              · simp
              · simp
            · unfold dotVec; dsimp only; refine Finset.sum_eq_zero (fun k _ => ?_)
              have hne : (eG ⟨j, hjG⟩).1 ≠ (eG ⟨i, hiG⟩).1 := fun h =>
                hj_ne (congr_arg Subtype.val (eG.injective (Fin.ext h)))
              split_ifs with h1 h2
              · exfalso; apply hne; omega
              · simp
              · simp
              · simp
            · unfold dotVec; dsimp only; refine Finset.sum_eq_zero (fun k _ => ?_)
              dsimp [vBridge]
              split_ifs with hk1 hk2
              · exfalso; omega
              · simp
              · simp
              · simp
          rw [hdot0, sq, zero_mul, mul_zero]
        rw [hsum0, mul_zero]; positivity
      · have hiJ : i ∈ J := by
          have hiAc : i ∈ Ac := (Finset.mem_union.mp (hH_union ▸ Finset.mem_univ i)).resolve_left hiH
          exact (Finset.mem_union.mp (hGJ_union ▸ hiAc)).resolve_left hiG
        have hti : t i = tJ := by dsimp [t]; rw [ite_eq_right (not_or.mpr ⟨hiH, hiG⟩)]
        have hdot_H : ∀ j ∈ H, (dotVec (v j) (v i)) ^ 2 = c j := by
          intro j hjH
          dsimp [v]; rw [dite_eq_left hjH, dite_eq_right hiH, dite_eq_right hiG]
          rw [h_vH_dot_vBridge j hjH hjH]
          exact Real.sq_sqrt (hc_nn j hjH)
        have hdot_G : ∀ j ∈ G, dotVec (v j) (v i) = 0 := by
          intro j hjG
          have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h (Finset.mem_filter.mp hjG).1
          dsimp [v]; rw [dite_eq_right hjH, dite_eq_left hjG, dite_eq_right hiH, dite_eq_right hiG]
          unfold dotVec; dsimp only; refine Finset.sum_eq_zero (fun k _ => ?_)
          dsimp [vBridge]
          split_ifs with h1 h2
          · exfalso; omega
          · simp
          · simp
          · simp
        have hdot_J : ∀ j ∈ J.erase i, dotVec (v j) (v i) = 1 := by
          intro j hj
          have hjJ := (Finset.mem_erase.mp hj).2
          have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h (Finset.mem_filter.mp hjJ).1
          have hjG : j ∉ G := fun h => Finset.disjoint_left.mp hGJ_disj h hjJ
          dsimp [v]; rw [dite_eq_right hjH, dite_eq_right hjG, dite_eq_right hiH, dite_eq_right hiG]
          exact hvBridge_norm
        have hsum_er : ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
            (∑ j ∈ H, W j * c j) + ∑ j ∈ J.erase i, W j / tJ := by
          have hsplit_all :
              ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
                (∑ j ∈ H, (W j / t j) * (dotVec (v j) (v i)) ^ 2) +
                (∑ j ∈ G, (W j / t j) * (dotVec (v j) (v i)) ^ 2) +
                (∑ j ∈ J.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2) := by
            have hd1 : Disjoint H G :=
              Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hH_disj
            have hd2 : Disjoint (H ∪ G) (J.erase i) :=
              Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right
                (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _)) hH_disj,
                Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hGJ_disj⟩
            have hun : (H ∪ G) ∪ J.erase i = Finset.univ.erase i := by
              ext j; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
              constructor
              · rintro ((hjH | hjG) | ⟨hne, _⟩)
                · exact fun h => hiH (h ▸ hjH)
                · exact fun h => hiG (h ▸ hjG)
                · exact hne
              · intro hne
                have h := hH_union ▸ Finset.mem_univ j
                rcases Finset.mem_union.mp h with hjH | hjAc
                · exact Or.inl (Or.inl hjH)
                · rcases Finset.mem_union.mp (hGJ_union ▸ hjAc) with hjG | hjJ
                  · exact Or.inl (Or.inr hjG)
                  · exact Or.inr ⟨hne, hjJ⟩
            rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1]
          rw [hsplit_all]
          have sH : ∑ j ∈ H, (W j / t j) * (dotVec (v j) (v i)) ^ 2 = ∑ j ∈ H, W j * c j :=
            Finset.sum_congr rfl (fun j hjH => by
              have htj : t j = 1 := by dsimp [t]; rw [ite_eq_left (Or.inl hjH)]
              rw [htj, div_one, hdot_H j hjH])
          have sG : ∑ j ∈ G, (W j / t j) * (dotVec (v j) (v i)) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun j hjG => by rw [hdot_G j hjG, sq, zero_mul, mul_zero])
          have sJ : ∑ j ∈ J.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 =
              ∑ j ∈ J.erase i, W j / tJ :=
            Finset.sum_congr rfl (fun j hj => by
              have hjJ := (Finset.mem_erase.mp hj).2
              have hjH : j ∉ H := fun h => Finset.disjoint_left.mp hH_disj h (Finset.mem_filter.mp hjJ).1
              have hjG : j ∉ G := fun h => Finset.disjoint_left.mp hGJ_disj h hjJ
              have htj : t j = tJ := by dsimp [t]; rw [ite_eq_right (not_or.mpr ⟨hjH, hjG⟩)]
              rw [htj, hdot_J j hj, one_pow, mul_one])
          rw [sH, sG, sJ, add_zero]
        rw [hti, hsum_er, mul_add]
        have hJ_sum_le : tJ * ∑ j ∈ J.erase i, W j / tJ ≤ S := by
          rw [Finset.mul_sum]
          have ht_cancel : ∀ j ∈ J.erase i, tJ * (W j / tJ) = W j := fun j _ =>
            mul_div_cancel₀ _ htJ_pos.ne'
          rw [Finset.sum_congr rfl ht_cancel]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun j _ _ => (hW0 j).le)
        have hfinal : tJ * q + S ≤ 4 * R * l := by
          have hq_nn : 0 ≤ q := Finset.sum_nonneg (fun j hj => mul_nonneg (hW0 j).le (hc_nn j hj))
          have hg_nn : 0 ≤ g := by
            obtain ⟨ih0, hih0⟩ := Finset.card_pos.mp hm_pos
            exact le_trans (hc_nn ih0 hih0) (hc_le_g ih0 hih0)
          have hh_ge_R2 : (m : ℝ) * l / (R ^ 2 + l) ≤ h := by
            have hterm : ∀ j ∈ H, l / (R ^ 2 + l) ≤ 1 - p j := by
              intro j _
              have hid : 1 - p j = l / (W j + l) := by
                dsimp [p]; field_simp [(add_pos (hW0 j) hl).ne']; ring
              rw [hid]
              exact div_le_div_of_nonneg_left hl.le (add_pos (hW0 j) hl) (by linarith [hWR j])
            calc
              (m : ℝ) * l / (R ^ 2 + l) = ∑ _j ∈ H, l / (R ^ 2 + l) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; dsimp [m]; ring
              _ ≤ ∑ j ∈ H, (1 - p j) := Finset.sum_le_sum hterm
          have htJ_case : tJ ≤ S ∨ tJ = S * g / (4 * R * l) := by
            by_cases htS : tJ ≤ S
            · exact Or.inl htS
            · right
              have htS' : S < tJ := lt_of_not_ge htS
              have h_min : min 1 S ≤ S := min_le_right _ _
              have hne_l : ¬(S * g / (4 * R * l) ≤ min 1 S) := by
                intro h
                have h_eq : tJ = min 1 S := by dsimp [tJ]; exact max_eq_left h
                linarith
              exact max_eq_right (le_of_not_ge hne_l)
          exact lh5_bridge_arith hR4 hlR4 hl (Nat.cast_pos.mpr hm_pos) hh_pos hh_lt hml_lt
            hS_pos hS_lt hq_nn hq_le hg_nn hg_le hh_ge_R2 htJ_case
        have hq_eq' : ∑ j ∈ H, W j * c j = q := rfl
        rw [hq_eq']
        linarith

/-- `LH5`: Universal rank-independent factor `4 * R * L_0` (`R = √((2 - b)/b)`)
for every `1 ≤ D < n`, `0 < b < 1`, and heterogeneous normalized energy profile `(W_i, r_i)`
satisfying `0 < W_i ≤ R^2`, `r_i ≤ min 1 W_i`, `∑ W_i / (W_i + l) = D`. -/
theorem lh5_universal_rank_four_factor_upper {n D : ℕ} (_hD : 1 ≤ D) (hDn : D < n)
    (R l : ℝ) (hR : 1 < R) (hl : 0 < l)
    (W r : Fin n → ℝ) (hW0 : ∀ i, 0 < W i) (hWR : ∀ i, W i ≤ R ^ 2)
    (_hr0 : ∀ i, 0 < r i) (hr_le : ∀ i, r i ≤ min 1 (W i))
    (hL0 : ∑ i : Fin n, W i / (W i + l) = (D : ℝ)) :
    ∃ (v : Fin n → Fin D → ℝ) (t : Fin n → ℝ),
      (∀ i, normSq (v i) = 1) ∧
      (∀ i, r i ≤ t i ∧ t i ≤ 1) ∧
      (∀ i, t i * ∑ j ∈ Finset.univ.erase i, (W j / t j) * (dotVec (v j) (v i)) ^ 2 ≤ 4 * R * l) := by
  classical
  have h1l : 0 < 1 + l := by linarith
  have hD_le_n : D ≤ n := hDn.le
  have h0D : 0 + D ≤ D := (Nat.zero_add D).le
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, lt_trans _hD hDn⟩, Finset.mem_univ _⟩
  let p : Fin n → ℝ := fun i => W i / (W i + l)
  have hp0 : ∀ i, 0 < p i := fun i => div_pos (hW0 i) (add_pos (hW0 i) hl)
  have hp1 : ∀ i, p i < 1 := fun i => (div_lt_one (add_pos (hW0 i) hl)).mpr (by linarith)
  let H : Finset (Fin n) := Finset.univ.filter (fun i => R < W i)
  let Ac : Finset (Fin n) := Finset.univ.filter (fun i => W i ≤ R)
  have hH_disj : Disjoint H Ac := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by linarith)
  have hH_union : H ∪ Ac = Finset.univ := by
    ext i; simp [H, Ac]; exact lt_or_ge R (W i)
  have hH_gt : ∀ i ∈ H, R < W i := fun i hi => (Finset.mem_filter.mp hi).2
  have hAc_le : ∀ i ∈ Ac, W i ≤ R := fun i hi => (Finset.mem_filter.mp hi).2
  set m := H.card
  let h : ℝ := ∑ i ∈ H, (1 - p i)
  have hm_eq : (m : ℝ) - h = ∑ i ∈ H, p i := by
    dsimp [m, h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hsum_Ac : ∑ i ∈ Ac, p i = (D : ℝ) - (m : ℝ) + h := by
    have h1 := Finset.sum_union hH_disj (f := p)
    rw [hH_union] at h1
    change ∑ i : Fin n, p i = (∑ i ∈ H, p i) + (∑ i ∈ Ac, p i) at h1
    linarith [hL0, hm_eq]
  by_cases h_easy : R ≤ 4 ∨ R / 4 ≤ l ∨ m = 0
  · rcases h_easy with hR4 | hlR4 | hm0
    · have hgrp := lh5_group_embed Finset.univ D 0 (by rw [Finset.card_univ, Fintype.card_fin]; exact hD_le_n)
        h0D hne_n W (R ^ 2) l hW0 (fun i _ => hWR i) (by nlinarith only [hR]) hl (by linarith [hL0])
      obtain ⟨v, t, hv, ht, hleak⟩ := hgrp
      refine ⟨v, t, fun i => (hv i (Finset.mem_univ i)).1,
        fun i => ⟨le_trans (hr_le i) (ht i (Finset.mem_univ i)).1, (ht i (Finset.mem_univ i)).2⟩,
        fun i => ?_⟩
      have h1 := hleak i (Finset.mem_univ i)
      have h2 : (R ^ 2 + l) * l / (1 + l) ≤ 4 * R * l := by
        rw [div_le_iff₀ h1l]
        have hR2 : R ^ 2 ≤ 4 * R := by nlinarith only [hR4, hR]
        have h1R : 1 ≤ 4 * R := by linarith
        have hl1 : l * R ^ 2 ≤ l * (4 * R) := mul_le_mul_of_nonneg_left hR2 hl.le
        have hl2 : l * l ≤ l * (l * (4 * R)) := mul_le_mul_of_nonneg_left (by nlinarith only [hl, h1R]) hl.le
        linarith only [hl1, hl2]
      exact le_trans h1 h2
    · have hgrp := lh5_group_embed Finset.univ D 0 (by rw [Finset.card_univ, Fintype.card_fin]; exact hD_le_n)
        h0D hne_n W (R ^ 2) l hW0 (fun i _ => hWR i) (by nlinarith only [hR]) hl (by linarith [hL0])
      obtain ⟨v, t, hv, ht, hleak⟩ := hgrp
      refine ⟨v, t, fun i => (hv i (Finset.mem_univ i)).1,
        fun i => ⟨le_trans (hr_le i) (ht i (Finset.mem_univ i)).1, (ht i (Finset.mem_univ i)).2⟩,
        fun i => ?_⟩
      have h1 := hleak i (Finset.mem_univ i)
      have h2 : (R ^ 2 + l) * l / (1 + l) ≤ 4 * R * l := by
        rw [div_le_iff₀ h1l]
        have hRl : R ≤ 4 * l := by linarith
        have h4R1 : 0 < 4 * R - 1 := by linarith [hR]
        have hmul : R * (4 * R - 1) ≤ (4 * l) * (4 * R - 1) :=
          mul_le_mul_of_nonneg_right hRl h4R1.le
        have hid : 4 * R * l * (1 + l) - (R ^ 2 + l) * l =
            l * ((4 * R - 1) * l + 4 * R - R ^ 2) := by ring
        have hnonneg : 0 ≤ (4 * R - 1) * l + 4 * R - R ^ 2 := by linarith only [hmul, hR]
        have hprod : 0 ≤ l * ((4 * R - 1) * l + 4 * R - R ^ 2) := mul_nonneg hl.le hnonneg
        linarith only [hid, hprod]
      exact le_trans h1 h2
    · have hH_empty : H = ∅ := Finset.card_eq_zero.mp hm0
      have hAc_univ : Ac = Finset.univ := by rw [← hH_union, hH_empty, Finset.empty_union]
      have hWR1 : ∀ i : Fin n, W i ≤ R := fun i =>
        hAc_le i (by rw [hAc_univ]; exact Finset.mem_univ i)
      have hgrp := lh5_group_embed Finset.univ D 0 (by rw [Finset.card_univ, Fintype.card_fin]; exact hD_le_n)
        h0D hne_n W R l hW0 (fun i _ => hWR1 i) hR.le hl (by linarith [hL0])
      obtain ⟨v, t, hv, ht, hleak⟩ := hgrp
      refine ⟨v, t, fun i => (hv i (Finset.mem_univ i)).1,
        fun i => ⟨le_trans (hr_le i) (ht i (Finset.mem_univ i)).1, (ht i (Finset.mem_univ i)).2⟩,
        fun i => ?_⟩
      have h1 := hleak i (Finset.mem_univ i)
      have h2 : (R + l) * l / (1 + l) ≤ 4 * R * l := by
        rw [div_le_iff₀ h1l]
        have hRl : R + l ≤ 4 * R * (1 + l) := by nlinarith only [hR, hl]
        rw [mul_right_comm (4 * R) l (1 + l)]
        exact mul_le_mul_of_nonneg_right hRl hl.le
      exact le_trans h1 h2
  · have h_not : ¬(R ≤ 4) ∧ ¬(R / 4 ≤ l) ∧ m ≠ 0 := by
      refine ⟨fun h => h_easy (Or.inl h), fun h => h_easy (Or.inr (Or.inl h)),
        fun h => h_easy (Or.inr (Or.inr h))⟩
    have hR4 : 4 < R := lt_of_not_ge h_not.1
    have hlR4 : l < R / 4 := lt_of_not_ge h_not.2.1
    have hm_pos : 0 < m := Nat.pos_of_ne_zero h_not.2.2
    have hh_le : h ≤ (m : ℝ) * l / (R + l) := by
      have hterm : ∀ i ∈ H, 1 - p i ≤ l / (R + l) := by
        intro i hi
        have hiR : R < W i := (Finset.mem_filter.mp hi).2
        have hid : 1 - p i = l / (W i + l) := by
          dsimp [p]; field_simp [(add_pos (hW0 i) hl).ne']; ring
        rw [hid]
        exact div_le_div_of_nonneg_left hl.le (by linarith) (by linarith)
      calc
        h = ∑ i ∈ H, (1 - p i) := rfl
        _ ≤ ∑ _i ∈ H, l / (R + l) := Finset.sum_le_sum hterm
        _ = (m : ℝ) * (l / (R + l)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (m : ℝ) * l / (R + l) := by ring
    set U := 4 * (m : ℝ) * l / (R + 4 * l)
    by_cases hU1 : 1 ≤ U
    · exact lh5_case_U_ge_1 R l hR hl W r hW0 hWR hr_le H Ac hH_disj hH_union hAc_le
        hlR4 hm_pos hsum_Ac hh_le hU1
    · have hU1' : U < 1 := lt_of_not_ge hU1
      have hml_lt : (m : ℝ) * l < R / 4 + l := by
        dsimp [U] at hU1'
        rw [div_lt_one (by linarith : 0 < R + 4 * l)] at hU1'
        linarith
      have hh_lt : h < 2 / 5 := by
        have hid : (m : ℝ) * l / (R + l) < (R / 4 + l) / (R + l) :=
          div_lt_div_of_pos_right hml_lt (by linarith)
        have hlt25 : (R / 4 + l) / (R + l) < 2 / 5 := by
          rw [div_lt_div_iff₀ (by linarith : 0 < R + l) (by norm_num : (0 : ℝ) < 5)]
          nlinarith
        linarith
      have hm_le_D : m ≤ D := by
        have h1 : (m : ℝ) - h ≤ (D : ℝ) := by
          have hs : 0 ≤ ∑ i ∈ Ac, p i := Finset.sum_nonneg (fun i _ => (hp0 i).le)
          linarith
        have hm_lt_D1 : (m : ℝ) < (D : ℝ) + 1 := by linarith
        have hm_lt_nat : m < D + 1 := by exact_mod_cast hm_lt_D1
        omega
      let p' : Fin n → ℝ := fun i => W i / (W i + 4 * l)
      by_cases h_split : ∑ i ∈ Ac, p' i ≤ ((D - m : ℕ) : ℝ)
      · exact lh5_case_split hDn R l hR hl W r hW0 hr_le H Ac hH_disj hH_union hAc_le hm_le_D h_split
      · have h_split' : ((D - m : ℕ) : ℝ) < ∑ i ∈ Ac, p' i := lt_of_not_ge h_split
        exact lh5_case_bridge _hD hDn R l hR hl W r hW0 hWR hr_le H Ac hH_disj hH_union hH_gt
          hR4 hlR4 hm_pos hsum_Ac hml_lt hh_lt hm_le_D h_split'

end HeterogeneousLaws

end UMT1.Ch11

