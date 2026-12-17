import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-! Actual number-field covering, weighted norm gap and principal quotient
cardinality. The complete coding/probability assembly is recorded separately. -/
open scoped NumberField
open NumberField Finset Module Classical
namespace AlgebraicCache
noncomputable section

/-- Floor rounding in a genuine real basis gives a fixed covering radius. -/
theorem basis_cover_bound {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Basis ι ℝ E) (x : E) :
    ‖x-∑ i, (⌊b.repr x i⌋:ℝ) • b i‖ ≤ ∑ i, ‖b i‖ := by
  have hid : x-∑ i, (⌊b.repr x i⌋:ℝ) • b i =
      ∑ i, (b.repr x i-(⌊b.repr x i⌋:ℝ)) • b i := by
    calc
      _ = (∑ i, b.repr x i • b i)-∑ i, (⌊b.repr x i⌋:ℝ) • b i :=
        congrArg (fun y : E => y-∑ i, (⌊b.repr x i⌋:ℝ) • b i) (b.sum_repr x).symm
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [sub_smul]
  rw [hid]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [norm_smul,Real.norm_eq_abs]
  have hlo := Int.floor_le (b.repr x i)
  have hhi := Int.lt_floor_add_one (b.repr x i)
  have hb : |b.repr x i-(⌊b.repr x i⌋:ℝ)|≤1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [norm_nonneg (b i)]

/-- The covering point is an ACTUAL algebraic integer, not an assumed vector. -/
theorem integer_cover (K : Type*) [Field K] [NumberField K]
    (x : mixedEmbedding.mixedSpace K) :
    ∃ a : 𝓞 K, ‖x-mixedEmbedding K (a:K)‖ ≤
      ∑ i, ‖mixedEmbedding.latticeBasis K i‖ := by
  classical
  let b := mixedEmbedding.latticeBasis K
  let y : mixedEmbedding.mixedSpace K := ∑ i, (⌊b.repr x i⌋:ℝ) • b i
  have hm : y ∈ mixedEmbedding.integerLattice K := by
    apply Submodule.sum_mem
    intro i _
    have hi : b i ∈ mixedEmbedding.integerLattice K := by
      rw [← mixedEmbedding.span_latticeBasis]
      exact Submodule.subset_span (Set.mem_range_self i)
    simpa only [Int.cast_smul_eq_zsmul] using
      (mixedEmbedding.integerLattice K).smul_mem (⌊b.repr x i⌋:ℤ) hi
  obtain ⟨a,ha⟩ := hm
  change mixedEmbedding K (a:K)=y at ha
  refine ⟨a,?_⟩
  rw [ha]
  exact basis_cover_bound b x

/-- The quotient cardinality is the absolute integer norm, not its square. -/
theorem principal_quotient_card (K : Type*) [Field K] [NumberField K] (β : 𝓞 K) :
    Nat.card ((𝓞 K) ⧸ Ideal.span ({β}:Set (𝓞 K))) = (Algebra.norm ℤ β).natAbs := by
  exact Ideal.absNorm_span_singleton β

theorem principal_quotient_finite (K : Type*) [Field K] [NumberField K]
    (β : 𝓞 K) (hβ : β≠0) : Finite ((𝓞 K) ⧸ Ideal.span ({β}:Set (𝓞 K))) := by
  apply (Ideal.absNorm_ne_zero_iff _).mp
  rw [Ideal.absNorm_span_singleton]
  exact Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hβ)

/-- Includes multiplicity two at every complex place. -/
theorem integer_norm_floor (K : Type*) [Field K] [NumberField K]
    (a : 𝓞 K) (ha : a≠0) :
    (1:ℝ) ≤ ∏ w : InfinitePlace K, w (a:K) ^ InfinitePlace.mult w := by
  rw [InfinitePlace.prod_eq_abs_norm,← Algebra.coe_norm_int,
    ← Int.cast_one,← Int.cast_abs,Rat.cast_intCast,Int.cast_le]
  exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)

theorem real_place_gap (K : Type*) [Field K] [NumberField K]
    (w₀ : InfinitePlace K) (hw : InfinitePlace.IsReal w₀)
    (a : 𝓞 K) (ha : a≠0) (C : InfinitePlace K → ℝ)
    (hC : ∀ w, 0<C w) (hb : ∀ w, w≠w₀ → w (a:K)≤C w) :
    1/(∏ w ∈ Finset.univ.erase w₀, C w ^ InfinitePlace.mult w) ≤ w₀ (a:K) := by
  classical
  have hn:=integer_norm_floor K a ha
  have hm : InfinitePlace.mult w₀=1 := by simp [InfinitePlace.mult,hw]
  have he : (∏ w : InfinitePlace K, w (a:K)^InfinitePlace.mult w) =
      w₀ (a:K)*(∏ w ∈ Finset.univ.erase w₀, w (a:K)^InfinitePlace.mult w) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀),hm,pow_one]
  rw [he] at hn
  have hp : (∏ w ∈ Finset.univ.erase w₀, w (a:K)^InfinitePlace.mult w) ≤
      ∏ w ∈ Finset.univ.erase w₀, C w^InfinitePlace.mult w := by
    apply Finset.prod_le_prod
    · intro w _
      exact pow_nonneg (apply_nonneg _ _) _
    · intro w hmem
      exact pow_le_pow_left₀ (apply_nonneg _ _) (hb w (Finset.ne_of_mem_erase hmem)) _
  have hpos : 0 < ∏ w ∈ Finset.univ.erase w₀, C w^InfinitePlace.mult w := by
    exact Finset.prod_pos (fun w _ => pow_pos (hC w) _)
  apply (div_le_iff₀ hpos).mpr
  exact hn.trans (mul_le_mul_of_nonneg_left hp (apply_nonneg _ _))

/-- A finite set with all complex embeddings bounded: actual Mathlib finiteness. -/
theorem finite_embedding_window (K : Type*) [Field K] [NumberField K] (R : ℝ) :
    Set.Finite {a : K | IsIntegral ℤ a ∧ ∀ φ : K →+* ℂ, ‖φ a‖≤R} := by
  exact Embeddings.finite_of_norm_le K ℂ R

/-- Keeping nonprimary centers away from zero controls denominators uniformly. -/
theorem complex_center (z : ℂ) (ρ : ℝ) (hρ : 0≤ρ)
    (hz : ‖z-(3*ρ:ℂ)‖≤ρ) : 2*ρ≤‖z‖ ∧ ‖z‖≤4*ρ := by
  have h:=abs_norm_sub_norm_le z (3*ρ:ℂ)
  have hc : ‖(3*ρ:ℂ)‖=3*ρ := by norm_cast; rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hc] at h
  have hb:=abs_le.mp (h.trans hz)
  constructor <;> linarith

theorem principal_center (β ρ H r : ℝ) (hr : 0<r) (hρ : 0≤ρ) (hH : r≤H)
    (hb : |β-16*ρ*H/r|≤ρ) : 15*ρ*H≤β*r ∧ β*r≤17*ρ*H := by
  have hx:=abs_le.mp hb
  have h1:=mul_le_mul_of_nonneg_right hx.1 hr.le
  have h2:=mul_le_mul_of_nonneg_right hx.2 hr.le
  have hc : (16*ρ*H/r)*r=16*ρ*H := by field_simp
  have hh:=mul_le_mul_of_nonneg_left hH hρ
  constructor <;> nlinarith

theorem external_scale_error (x a β H ρ r : ℝ) (hH : 0<H) (hβ : 0<β)
    (hρ : 0≤ρ) (hr : 0<r) (hs : 8*ρ*H≤β*r)
    (ha : |a-β*x/H|≤ρ) : |H*a/β-x|≤r/8 := by
  have hid : H*a/β-x=(H/β)*(a-β*x/H) := by field_simp
  rw [hid,abs_mul,abs_of_pos (div_pos hH hβ)]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
  have he:=mul_le_mul_of_nonneg_left ha (show 0≤H/β by positivity)
  have hs' : H/β*ρ≤r/8 := by apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr; field_simp; nlinarith
  linarith

theorem weighted_product_bound {ι : Type*} [Fintype ι] (x B : ι → ℝ) (w : ι → ℕ)
    (hx : ∀ i, 0≤x i) (hb : ∀ i, x i≤B i) :
    (∏ i, x i^w i)≤∏ i, B i^w i := by
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (hx i) _) (fun i _ => pow_le_pow_left₀ (hx i) (hb i) _)

theorem asymmetric_integrality {K : Type*} [CommRing K]
    (az az' af af' β D t c e : K)
    (hz : az'-az=β*c) (hf : af'-af=D*β*e) :
    (az'-t*af')-(az-t*af)=β*(c-(D*t)*e) := by
  linear_combination hz-t*hf

theorem universal_guard (σ r U G H : ℝ) (hσ : 0<σ) (hr : 0<r)
    (hU : 1≤U) (hG : 0<G) (hH : H=16*G*(σ+r+3*σ*U)) :
    2*(σ+3*σ*U+r/4)<H/G := by
  rw [hH]
  field_simp
  nlinarith [mul_pos hσ (show 0<U by linarith)]

theorem critical_rate (lr logU logG C : ℝ) :
    -(3/2:ℝ)*(lr/2)+2*(lr/2+logU+logG-lr)+C =
      (7/8:ℝ)*(-2*lr)+2*logU+2*logG+C := by ring
end
end AlgebraicCache
#print axioms AlgebraicCache.basis_cover_bound
#print axioms AlgebraicCache.integer_cover
#print axioms AlgebraicCache.principal_quotient_card
#print axioms AlgebraicCache.principal_quotient_finite
#print axioms AlgebraicCache.integer_norm_floor
#print axioms AlgebraicCache.real_place_gap
#print axioms AlgebraicCache.finite_embedding_window
#print axioms AlgebraicCache.complex_center
#print axioms AlgebraicCache.principal_center
#print axioms AlgebraicCache.external_scale_error
#print axioms AlgebraicCache.weighted_product_bound
#print axioms AlgebraicCache.asymmetric_integrality
#print axioms AlgebraicCache.universal_guard
#print axioms AlgebraicCache.critical_rate
