import Score

namespace Q8RareAudit
open Finset
noncomputable section

variable {I E : Type*} [Fintype I]
variable [AddCommGroup E] [Module ℝ E]

theorem orthogonal_row_projection_floor
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, B x y=B y x) (hp : ∀ x, 0≤B x x)
    (f : E) (r : I → E)
    (hproj : ∀ i, B f (r i)=B (r i) (r i))
    (hcross : ∀ i j, i≠j → B (r i) (r j)=0) :
    ∑ i, B (r i) (r i) ≤ B f f := by
  classical
  let g : E := ∑ i, r i
  have fg : B f g = ∑ i, B (r i) (r i) := by
    unfold g
    rw [map_sum]
    simp only [hproj]
  have gg : B g g = ∑ i, B (r i) (r i) := by
    unfold g
    rw [map_sum]
    simp only [LinearMap.sum_apply,map_sum]
    apply sum_congr rfl
    intro i _
    refine sum_eq_single i ?_ (by simp)
    intro j _ ji
    exact hcross j i ji
  have H := hp (f-g)
  simp only [map_sub,LinearMap.sub_apply] at H
  rw [hs g f,fg,gg] at H
  linarith

theorem pooled_hard_prior_floor
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, B x y=B y x) (hp : ∀ x, 0≤B x x)
    (f : E) (r : I → E) (p w : I → ℝ) (scores : I → RowScore)
    (p0 : ∀ i, 0<p i) (p1 : ∀ i, p i<1) (hu : ∀ i, unbiased (p i) (w i) (scores i))
    (hproj : ∀ i, B f (r i)=B (r i) (r i))
    (hcross : ∀ i j, i≠j → B (r i) (r j)=0)
    (hrow : ∀ i, B (r i) (r i) =
        (variance (p i) (scores i) false false + variance (p i) (scores i) true true)/2) :
    ∑ i, halfWidthRisk (p i) (w i) ≤ B f f := by
  refine le_trans (sum_le_sum ?_) (orthogonal_row_projection_floor B hs hp f r hproj hcross)
  intro i _
  rw [hrow i]
  exact hard_tie_prior_floor _ _ _ (p0 i) (p1 i) (hu i)

theorem reciprocal_split (p : ℝ) (h0 : 0<p) (h1 : p<1) :
    1/(p*(1-p)) = 1/p+1/(1-p) := by
  field_simp [h0.ne',show 1-p≠0 by linarith]
  ring

theorem reciprocal_allocation_bound (m : ℕ) (hm : 0<m)
    (p : Fin m → ℝ) (h0 : ∀ i, 0<p i) (h1 : ∀ i, p i<1) :
    let r := (∑ i, p i)/(m:ℝ)
    (m:ℝ)/(r*(1-r)) ≤ ∑ i, 1/(p i*(1-p i)) := by
  dsimp only
  have hM : 0<(m:ℝ) := by exact_mod_cast hm
  let T := ∑ i, p i
  let r := T/(m:ℝ)
  have hN : (univ : Finset (Fin m)).Nonempty := by
    exact ⟨⟨0,hm⟩,mem_univ _⟩
  have hT : 0<T := sum_pos (fun i _ => h0 i) hN
  have hU' : 0 < (∑ i : Fin m, (1-p i)) := sum_pos (fun i _ => sub_pos.mpr (h1 i)) hN
  have e : (∑ i : Fin m, (1-p i))=(m:ℝ)-T := by
    rw [sum_sub_distrib]
    simp [T]
  have hU : 0<(m:ℝ)-T := e ▸ hU'
  have r0 : 0<r := div_pos hT hM
  have r1 : r<1 := (div_lt_one₀ hM).2 (by linarith)
  have A := sq_sum_div_le_sum_sq_div (univ : Finset (Fin m)) (fun _ => (1:ℝ))
    (g := p) (fun i _ => h0 i)
  have B := sq_sum_div_le_sum_sq_div (univ : Finset (Fin m)) (fun _ => (1:ℝ))
    (g := fun i => 1-p i) (fun i _ => by linarith [h1 i])
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_pow] at A B
  rw [e] at B
  change (m:ℝ)/(r*(1-r)) ≤ _
  have I : (m:ℝ)/(r*(1-r)) = (m:ℝ)^2/T+(m:ℝ)^2/((m:ℝ)-T) := by
    rw [show (m:ℝ)/(r*(1-r))=(m:ℝ)*(1/(r*(1-r))) by ring,
      reciprocal_split r r0 r1]
    unfold r
    field_simp [hM.ne',hT.ne',hU.ne']
  rw [I]
  have H : (∑ i, 1/(p i*(1-p i))) = (∑ i, 1/p i)+(∑ i, 1/(1-p i)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact reciprocal_split (p i) (h0 i) (h1 i)
  rw [H]
  exact add_le_add A B

theorem equal_small_override_budget_optimal (m : ℕ) (hm : 0<m)
    (p : Fin m → ℝ) (h0 : ∀ i, 0<p i) (h1 : ∀ i, p i<1)
    (q : ℝ) (hq : 0<q) (hqh : q≤1/2) (hu : (∑ i, p i)≤(m:ℝ)*q) :
    (m:ℝ)/(q*(1-q)) ≤ ∑ i, 1/(p i*(1-p i)) := by
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  let r := (∑ i, p i)/(m:ℝ)
  have r0 : 0<r := div_pos (sum_pos (fun i _ => h0 i) ⟨⟨0,hm⟩,mem_univ _⟩) hM
  have rle : r≤q := (div_le_iff₀ hM).mpr (by simpa [mul_comm] using hu)
  have E : r*(1-r)≤q*(1-q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr rle) (show 0≤1-r-q by linarith)]
  have D : 0<r*(1-r) := mul_pos r0 (by linarith)
  exact (div_le_div_of_nonneg_left hM.le D E).trans (reciprocal_allocation_bound m hm p h0 h1)

theorem fair_override_unconstrained_bound (p : ℝ) (h0 : 0<p) (h1 : p<1) :
    4≤1/(p*(1-p)) := by
  apply (le_div_iff₀ (mul_pos h0 (by linarith))).mpr
  nlinarith [sq_nonneg (p-1/2)]

theorem uniform_risk_attains_certificate (m : ℕ) (q : ℝ) :
    (∑ _ : Fin m, 1/(q*(1-q))) = (m:ℝ)/(q*(1-q)) := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]

#print axioms orthogonal_row_projection_floor
#print axioms pooled_hard_prior_floor
#print axioms reciprocal_split
#print axioms reciprocal_allocation_bound
#print axioms equal_small_override_budget_optimal
#print axioms fair_override_unconstrained_bound
#print axioms uniform_risk_attains_certificate
end
end Q8RareAudit
