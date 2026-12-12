import CarryForced

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M J : Type} [Fintype I] [Fintype M] [Fintype J]

theorem same_prefix (q : Law I) (C : Pair J) : fixed (⟨q,q⟩ : Pair I) C = tv C := by
  have h (i : I) : tail C (q.p i) (q.p i) = q.p i * tv C := by
    simpa only [mul_one,tv] using tail_scale C (q.nn i) 1 1
  simp only [fixed,h,← sum_mul,q.total,one_mul]

def InWindow (x : ℝ) (C : Pair Bool) :=
  ∃ (y : ℝ) (a : 0 ≤ y) (b : y < 1/3), y ≤ x ∧ C = shifted y a b

variable {n r : ℕ} [NeZero n] {x d : ℝ} {menu : Pair Bool → Prop}

theorem break_range (small : x*(2:ℝ)^(2*r-2) ≤ 2/3) :
    breakCost n r x ≤ firstMass n := by
  have h : 1/3+x*(2:ℝ)^(2*r-2) ≤ 1 := by linarith
  exact mul_le_of_le_one_left (mass_pos n).le h

theorem break_mono (n : ℕ) [NeZero n] (r : ℕ) : Monotone (breakCost n r) := by
  intro i j h
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right h (by positivity)) _) (mass_pos n).le

theorem break_lower (a : 1 ≤ r) (v : 2*r ≤ n) (l : 0 ≤ x) (h : x < 1/3)
    (small : x*(2:ℝ)^(2*r-2) ≤ 2/3)
    (size : Fintype.card M ≤ n-r) (incl : menu (shifted x l h))
    (w : ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) M) :
    breakCost n r x ≤ d := by
  rw [report_equivalent geometric_pos fare_strict] at w
  obtain ⟨F,G,g,k⟩ := w
  let p := outputLaw (geometricRow n) F G
  obtain ⟨j,u⟩ := names_needed (q := geometricRow n) (p := p) fare_mono g (fun _ => le_rfl)
  refine (omission_forced a v l h (break_range small) size u).trans ?_
  rw [premium,shift_tv]
  exact sub_le_iff_le_add'.mpr (k _ incl (shift_shared l h))

/-- The same law works for an individual task kernel, any finite
subset of this interval containing its right endpoint, or the full
interval. One absolute regret budget applies to all hidden scores. -/
theorem exact_omission (a : 1 ≤ r) (v : 2*r ≤ n) (l : 0 ≤ x) (h : x < 1/3)
    (small : x*(2:ℝ)^(2*r-2) ≤ 2/3)
    (incl : menu (shifted x l h)) (inside : ∀ C, menu C → InWindow x C) (d : ℝ) :
    ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) (Fin (n-r)) ↔
      breakCost n r x ≤ d := by
  refine ⟨break_lower a v l h small (by rw [Fintype.card_fin]) incl,?_⟩
  intro g
  rw [report_equivalent geometric_pos fare_strict]
  obtain ⟨F,G,k,y⟩ := omit_attain n r v
  refine ⟨F,G,k,fun C m _ => ?_⟩
  obtain ⟨z,t,b,u,rfl⟩ := inside C m
  have w := (y z t b).trans ((break_mono n r u).trans g)
  rw [premium,shift_tv] at w
  linarith only [w]

theorem exact_record (n : ℕ) [NeZero n] (d : ℝ) (nd : 0 ≤ d) (x : ℝ)
    (inside : ∀ C, menu C → InWindow x C) :
    ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+d) (Fin n) := by
  rw [report_equivalent geometric_pos fare_strict]
  refine ⟨pureLaw,pureLaw,?_,?_⟩
  · intro i m j a b
    have u := (pure_pos _ _).mp a
    have v := (pure_pos _ _).mp b
    rw [u,v,add_zero]
  intro C m _
  have k : outputLaw (geometricRow n) pureLaw pureLaw = geometricRow n := by
    rw [outputLaw,← mix_assoc,mix_pure,mix_pure]
  rw [k,same_prefix]
  obtain ⟨z,t,b,_,rfl⟩ := inside C m
  rw [shift_tv]
  linarith

theorem need_all (v : 2 ≤ n) (l : 0 < x) (h : x < 1/3)
    (incl : menu (shifted x l.le h))
    (w : ReportBudget (geometricRow n) fare 0 menu (fun _ => 1/3+tightFee n) M) :
    n ≤ Fintype.card M := by
  by_contra! z
  have k := break_lower (r := 1) le_rfl v l.le h (by norm_num;linarith) (by omega) incl w
  simp only [breakCost,omitPrice,tightFee,Nat.reduceSub,pow_zero,mul_one] at k
  linarith only [k,mul_pos l (mass_pos n)]

end Carry

#print axioms Carry.same_prefix
#print axioms Carry.break_range
#print axioms Carry.break_mono
#print axioms Carry.break_lower
#print axioms Carry.exact_omission
#print axioms Carry.exact_record
#print axioms Carry.need_all
