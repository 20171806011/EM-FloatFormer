import Legal
import Regret
import Shallow
import Plateau
import Twin
noncomputable section
namespace Tri

variable {u : ℝ}

theorem forecast_F1_F2 :
    Shared (1/2) 9 cobalt ∧ prob (1/2) 1 0 cobalt=4/9 ∧
    prob (1/2) 0 1 cobalt=5/9 ∧ prob (1/2) 3 0 cobalt=47/72 ∧
    prob (1/2) 3 0 cobalt<2/3 := by
  have p : (0:ℝ) < 1/2 := by norm_num
  have q : (1:ℝ)/2 ≤ 1 := by norm_num
  refine ⟨cobalt_all p q (by norm_num),?_⟩
  rw [(first_price p.le cobalt).1,(first_price p.le cobalt).2,cobalt_counts.1,
    cobalt_counts.2.1,cobalt_counts.2.2,prob,full p.le _ _ _ (by omega),
    cobalt_free p.le q,(main_polys _).2.2.2.2]
  norm_num

theorem forecast_F3 : ¬∃ A : Event 4,
    Both (1/2) 27 A ∧ Hardest (1/2) 4 0 27 A := by
  rintro ⟨A,h,_⟩
  exact four_conflict (by norm_num : (0:ℝ)<1/2) ⟨A,h⟩

theorem forecast_F4_refuted : ¬∃ A : Event 4,
    ∀ r s : ℕ, r ≤ 4 → s ≤ 4 → Hardest 1 r s 27 A := by
  rintro ⟨A,h⟩
  exact four_conflict (by norm_num : (0:ℝ)<1)
    ⟨A,h 1 0 (by omega) (by omega),h 0 1 (by omega) (by omega)⟩

theorem marginal_prices (p : 0 ≤ u) :
    prob u 1 0 leftTree=1/3+15*u/81 ∧ prob u 0 1 rightTree=1/3+33*u/81 := by
  rw [(first_price p leftTree).1,(first_price p rightTree).2,left_counts.1,
    left_counts.2.1,right_counts.1,right_counts.2.2]
  norm_num
  constructor <;> ring

theorem forecast_F5 (p : 0 < u) :
    (prob u 0 1 rightTree-1/3)/(prob u 1 0 leftTree-1/3)=11/5 ∧
    (prob u 0 1 rightTree-1/3)≠2*(prob u 1 0 leftTree-1/3) := by
  rw [(marginal_prices p.le).1,(marginal_prices p.le).2]
  constructor
  · rw [add_sub_cancel_left,add_sub_cancel_left]
    field_simp
    ring
  linarith

theorem equal_not_equivalent :
    prob (1/2) 2 0 leftTree = prob (1/2) 0 1 rightTree ∧
    (¬∃ A : Event 4, Hardest (1/2) 2 0 27 A ∧ Hardest (1/2) 0 1 27 A) ∧
    prob (1/2) 2 0 twin < prob (1/2) 0 1 twin ∧
    prob (1/2) 0 1 rightTree < prob (1/2) 2 0 rightTree := by
  have p : (0:ℝ)<1/2 := by norm_num
  have q : (1:ℝ)/2 ≤ 1 := by norm_num
  exact ⟨sub_eq_zero.mp ((marginal_cross p.le q).trans (by norm_num)),
    double_conflict p q,task_switch p q⟩

end Tri
end

#print axioms Tri.forecast_F1_F2
#print axioms Tri.forecast_F3
#print axioms Tri.forecast_F4_refuted
#print axioms Tri.marginal_prices
#print axioms Tri.forecast_F5
#print axioms Tri.equal_not_equivalent
