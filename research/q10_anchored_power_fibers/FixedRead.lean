import Flip
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Q10Power
open Complex

/-- Any real linear contrast on a complex scalar has a unit vector in its kernel. -/
theorem real_axis_has_unit_kernel (L : ℂ →ₗ[ℝ] ℝ) :
    ∃ u : ℂ, normSq u=1 ∧ L u=0 := by
  let v : ℂ := L Complex.I • (1:ℂ) - L 1 • Complex.I
  have hv : L v=0 := by
    unfold v
    rw [map_sub,L.map_smul,L.map_smul]
    change L Complex.I * L 1 - L 1 * L Complex.I=0
    ring
  by_cases hz : v=0
  · have H := congrArg Complex.im hz
    simp [v,Complex.sub_im] at H
    exact ⟨1,by simp,H⟩
  · let s := Real.sqrt (normSq v)
    have hs : 0<s := Real.sqrt_pos.2 (Complex.normSq_pos.mpr hz)
    have he : s*s=normSq v := Real.mul_self_sqrt (Complex.normSq_nonneg _)
    refine ⟨(1/s:ℝ) • v,?_,?_⟩
    · rw [Complex.real_smul,normSq_mul,normSq_ofReal,← he]
      field_simp [ne_of_gt hs]
    · rw [L.map_smul,hv,smul_zero]

abbrev Mid := ℂ × ℂ × ℂ

noncomputable def mid (x : Five) : Mid := (x.x1,x.x2,x.x3)

noncomputable def direction : ℂ →ₗ[ℝ] Mid where
  toFun u := (u,2*bar u-u,-2*bar u)
  map_add' x y := by
    change (x+y,2*bar (x+y)-(x+y),-2*bar (x+y))=
      (x+y,(2*bar x-x)+(2*bar y-y),-2*bar x + -2*bar y)
    simp only [Prod.mk.injEq,bar,map_add,true_and]
    constructor <;> ring
  map_smul' c u := by
    simp only [RingHom.id_apply,Complex.real_smul]
    change (↑c*u,2*bar (↑c*u)-↑c*u,-2*bar (↑c*u))=
      (↑c*u,↑c*(2*bar u-u),↑c*(-2*bar u))
    simp only [Prod.mk.injEq,bar,map_mul,conj_ofReal,true_and]
    constructor <;> ring

theorem family_mid_difference (u : ℂ) (hu : normSq u=1) :
    mid (plusBlock u)-mid (minusBlock u)=(2:ℝ) • direction u := by
  obtain ⟨b,c,d⟩ := family_diff_middle u hu
  change ((plusBlock u).x1-(minusBlock u).x1,(plusBlock u).x2-(minusBlock u).x2,
    (plusBlock u).x3-(minusBlock u).x3)=(2:ℝ) • (u,2*bar u-u,-2*bar u)
  simp only [b,c,d,Prod.smul_mk,Complex.real_smul,Complex.ofReal_ofNat]

theorem fixed_real_probe_has_collisions (L : Mid →ₗ[ℝ] ℝ) :
    ∃ x y : Five, x.x0=1 ∧ y.x0=1 ∧ x.x4=2 ∧ y.x4=2 ∧
      evalFive x 1=0 ∧ evalFive y 1=0 ∧
      (∀ z, normSq z=1 → normSq (evalFive x z)=normSq (evalFive y z)) ∧
      L (mid x)=L (mid y) ∧ normSq (x.x1-y.x1)=4 := by
  obtain ⟨u,hu,hL⟩ := real_axis_has_unit_kernel (L.comp direction)
  have hf := family_mid_difference u hu
  obtain ⟨a,b,c,d,e,f⟩ := family_anchors u hu
  refine ⟨plusBlock u,minusBlock u,a,b,c,d,e,f,(fun z hz => family_same_all_power u z hu hz),?_,?_⟩
  · apply sub_eq_zero.mp
    rw [←map_sub,hf,LinearMap.map_smul]
    change (2:ℝ) • ((L.comp direction) u)=0
    rw [hL,smul_zero]
  · rw [(family_diff_middle u hu).1,normSq_mul,hu,mul_one]
    norm_num [normSq_apply]

/-- If the candidate set is known and finite, some re-plus-t-im quadrature
separates it. This is exact and says nothing uniform about a noise margin. -/
theorem adaptive_exact_quadrature {J : Type*} [Fintype J] (v : J→ℂ)
    (hv : Function.Injective v) :
    ∃ t : ℝ, Function.Injective (fun j => (v j).re+t*(v j).im) := by
  classical
  let bad : Finset ℝ := Finset.univ.image (fun x : J×J =>
    ((v x.2).re-(v x.1).re)/((v x.1).im-(v x.2).im))
  obtain ⟨t,ht⟩ := Finset.exists_notMem bad
  refine ⟨t,?_⟩
  intro i j h
  by_cases hi : (v i).im=(v j).im
  · apply hv
    apply Complex.ext
    · linear_combination h-t*hi
    · exact hi
  · have h0 := sub_ne_zero.mpr hi
    have hrt : t=((v j).re-(v i).re)/((v i).im-(v j).im) := (eq_div_iff h0).mpr (by linear_combination h)
    exact False.elim (ht (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,hrt.symm⟩))

#print axioms real_axis_has_unit_kernel
#print axioms family_mid_difference
#print axioms fixed_real_probe_has_collisions
#print axioms adaptive_exact_quadrature
end Q10Power
