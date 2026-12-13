import Directions

noncomputable section
namespace Rare

variable {O : Type} [Fintype O] [DecidableEq O]
variable (B : Frame O)

theorem contact (i : Option O) : radius B.R i B.f = B.a^2 := by
  have h (o : O) : (B.f o-B.R.μ i o)^2=B.a^2 := by
    rw [B.displace]
    rcases ray_sign i o with e|e <;> rw [e] <;>ring
  simp only [radius,h,← Finset.sum_mul,B.R.total,one_mul]

theorem expansion (i : Option O) (y : O → ℝ) (t : ℝ) :
    radius B.R i (fun o => B.f o+t*y o) =
    B.a^2 - 2*B.a*t*dot B i y + t^2*∑ o, B.R.q i o*(y o)^2 := by
  rw [← contact B i]
  simp only [radius,dot,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  rw [B.displace]
  ring

theorem true_radius {ε : ℝ} : feasible B.R Finset.univ ε ↔ B.a^2 ≤ ε := by
  constructor
  · rintro ⟨f,p⟩
    by_contra! h
    let y (o : O) := f o-B.f o
    apply no_strict_direction B y
    intro i
    have q : radius B.R i (fun o => B.f o+1*y o) < B.a^2 := by
      simp only [y,one_mul,add_sub_cancel]
      exact (p i (Finset.mem_univ i)).trans_lt h
    rw [expansion] at q
    have g := Finset.sum_nonneg (s:=Finset.univ) (fun o _ =>
      mul_nonneg (B.R.prob i o) (sq_nonneg (y o)))
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos B.pos.le e]
  intro h
  exact ⟨B.f,fun i _ => (contact B i).trans_le h⟩

def stride := B.a*B.u/(2*(Fintype.card O:ℝ)^2)
def cheaper := B.a^2 - B.a*B.u*stride B/2

theorem stride_good : 0 < stride B ∧ 2*(Fintype.card O:ℝ)^2*stride B = B.a*B.u := by
  have p : 0 < 2*(Fintype.card O:ℝ)^2 :=
    mul_pos (by norm_num) (pow_pos (by linarith [B.k]) _)
  exact ⟨div_pos (mul_pos B.pos B.up) p,mul_div_cancel₀ _ p.ne'⟩

theorem reduction : cheaper B < B.a^2 := by
  exact sub_lt_self _ (half_pos (mul_pos (mul_pos B.pos B.up) (stride_good B).1))

theorem improve {i j : Option O} (u : i≠j) :
    radius B.R i (fun o => B.f o + stride B*route j o) ≤ cheaper B := by
  rw [expansion,cheaper]
  have h : ∑ o, B.R.q i o*(route j o)^2 ≤ (Fintype.card O:ℝ)^2 := by
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun o _ =>
      mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((route_cap B.k j o).trans (le_abs_self _)))
        (B.R.prob i o))
    rw [← Finset.sum_mul,B.R.total,one_mul] at z
    exact z
  have e := mul_le_mul_of_nonneg_left (positive_direction B u) (mul_pos B.pos (stride_good B).1).le
  have t := congrArg (fun x => x*stride B) (stride_good B).2
  linarith only [t,e,mul_le_mul_of_nonneg_left h (sq_nonneg (stride B))]

theorem every_deletion (j : Option O) :
    feasible B.R (Finset.univ.erase j) (cheaper B) :=
  ⟨fun o => B.f o+stride B*route j o, fun _ a => improve B (Finset.mem_erase.mp a).1⟩

theorem strict_certificate :
    0 ≤ cheaper B ∧ (∀ T : Finset (Option O), T.card ≤ Fintype.card O → pure B.R T (cheaper B)) ∧
    ¬ random B.R Finset.univ (cheaper B) := by
  have h : 0 < Fintype.card O := by
    exact_mod_cast (show 0 < (Fintype.card O:ℝ) by linarith [B.k])
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp h
  refine ⟨(radius_nonneg B.R (some o) _).trans (improve B (i:=some o) (j:=none) (by simp)),?_,?_⟩
  · intro T c
    have e : ∃ j, j ∉ T := by
      by_contra! a
      have u : T=Finset.univ := Finset.eq_univ_of_forall a
      rw [u,Finset.card_univ,Fintype.card_option] at c
      omega
    obtain ⟨j,u⟩ := e
    rw [pure_iff]
    apply restrictCell B.R _ (every_deletion B j)
    intro i m
    exact Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem m u, Finset.mem_univ i⟩
  rw [random_iff,true_radius]
  exact (reduction B).not_ge

end Rare
end

#print axioms Rare.contact
#print axioms Rare.expansion
#print axioms Rare.true_radius
#print axioms Rare.stride_good
#print axioms Rare.reduction
#print axioms Rare.improve
#print axioms Rare.every_deletion
#print axioms Rare.strict_certificate
