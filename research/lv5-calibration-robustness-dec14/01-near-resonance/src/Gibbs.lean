import Binary

noncomputable section
namespace Near
open Real QueryFrontier

def norm (u v : ℝ) := (exp (-(u+v)) + exp (-v) + 2) / 4
def optA (u v : ℝ) := exp (-(u+v)) / 4 / norm u v
def optB (u v : ℝ) := optA u v + exp (-v) / 4 / norm u v
def optCost (u v w : ℝ) := w - log (norm u v)
def loss (a b : ℝ) :=
  massTerm a (1/4) + massTerm (b-a) (1/4) + massTerm (1-b) (1/2)
def plane (u v w a b : ℝ) := u*a+v*b+w

theorem norm_pos (u v : ℝ) : 0 < norm u v := by unfold norm; positivity

theorem opt_ABC (u v : ℝ) :
    0 < optA u v ∧ optA u v < optB u v ∧ optB u v < 1 ∧
    1-optB u v = 1/2 / norm u v := by
  have hn := norm_pos u v
  have h₁ : 0 < optA u v := by unfold optA; positivity
  have h₂ : optA u v < optB u v :=
    lt_add_of_pos_right _ (by positivity)
  have h₃ : 1-optB u v = 1/2 / norm u v := by
    rw [optB,optA]
    field_simp
    unfold norm
    ring
  exact ⟨h₁,h₂,sub_pos.mp (h₃ ▸ (by positivity : 0 < 1/2 / norm u v)),h₃⟩

theorem tilt_loss (a b u v w : ℝ) :
    loss a b + plane u v w a b - optCost u v w =
      massTerm a (optA u v) + massTerm (b-a) (optB u v - optA u v)
      + massTerm (1-b) (1-optB u v) := by
  have hn := norm_pos u v
  have h₁ : optB u v - optA u v = exp (-v) / 4 / norm u v := by unfold optB; ring
  rw [h₁, (opt_ABC u v).2.2.2, optA, loss, plane, optCost]
  simp only [massTerm, log_div (by positivity : 0 < exp (-(u+v)) / 4).ne' hn.ne',
    log_div (by positivity : 0 < exp (-v) / 4).ne' hn.ne',
    log_div (by norm_num : (1:ℝ)/2 ≠ 0) hn.ne',
    log_div (exp_pos _).ne' (by norm_num : (4:ℝ) ≠ 0), log_exp,
    log_div one_ne_zero (by norm_num : (4:ℝ) ≠ 0),log_one]
  ring

theorem gibbs_lower {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) (u v w : ℝ) :
    optCost u v w ≤ loss a b + plane u v w a b := by
  have ⟨hp,hq,hr,_⟩ := opt_ABC u v
  rw [← sub_nonneg,tilt_loss]
  have h₁ := mass_ge ha hp.le (fun _ => hp)
  have h₂ := mass_ge (sub_nonneg.mpr hb) (sub_nonneg.mpr hq.le) (fun _ => sub_pos.mpr hq)
  have h₃ := mass_ge (sub_nonneg.mpr hc) (sub_nonneg.mpr hr.le) (fun _ => sub_pos.mpr hr)
  linarith only [h₁,h₂,h₃]

theorem gibbs_match (u v w : ℝ) :
    loss (optA u v) (optB u v) + plane u v w (optA u v) (optB u v) = optCost u v w := by
  rw [← sub_eq_zero,tilt_loss]
  simp only [massTerm, sub_self, mul_zero, add_zero]

theorem gibbs_strict {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) (u v w : ℝ)
    (hne : a ≠ optA u v ∨ b ≠ optB u v) :
    optCost u v w < loss a b + plane u v w a b := by
  have ⟨hp,hq,hr,_⟩ := opt_ABC u v
  rw [← sub_pos,tilt_loss]
  have h₂ := mass_ge (sub_nonneg.mpr hb) (sub_nonneg.mpr hq.le) (fun _ => sub_pos.mpr hq)
  rcases hne with h|h
  · have h₁ := mass_strict ha hp.le (fun _ => hp) h
    have h₃ := mass_ge (sub_nonneg.mpr hc) (sub_nonneg.mpr hr.le) (fun _ => sub_pos.mpr hr)
    linarith only [h₁,h₂,h₃]
  · have h₁ := mass_ge ha hp.le (fun _ => hp)
    have h₃ := mass_strict (sub_nonneg.mpr hc) (sub_nonneg.mpr hr.le) (fun _ => sub_pos.mpr hr)
      (fun he => h (by linarith only [he]))
    linarith only [h₁,h₂,h₃]

theorem exp_box {a : ℝ} (h₁ : -(1/5000) ≤ a) (h₂ : a ≤ 1/5000) :
    9997/10000 ≤ exp a ∧ exp a ≤ 10003/10000 := by
  have lo := add_one_le_exp a
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (exp_pos a).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hi
  constructor
  · linarith only [lo,h₁]
  · nlinarith only [hi,mul_le_mul_of_nonneg_right h₂ (exp_pos a).le]

theorem opt_box {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/10000)
    (hv : -(2/30000) ≤ v) (hv' : v ≤ 2/30000) :
    249/1000 ≤ optA u v ∧ optA u v ≤ 251/1000 ∧
    499/1000 ≤ optB u v ∧ optB u v ≤ 501/1000 := by
  have h₁ := exp_box (a := -(u+v)) (by linarith) (by linarith)
  have h₂ := exp_box (a := -v) (by linarith) (by linarith)
  have hn := norm_pos u v
  have h : optB u v = (exp (-(u+v)) / 4 + exp (-v) / 4) / norm u v := by
    rw [optB,optA,add_div]
  rw [h,optA]
  simp only [le_div_iff₀ hn,div_le_iff₀ hn]
  unfold norm
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem loss_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) :
    0 ≤ loss a b := by
  have h := gibbs_lower ha hb hc 0 0 0
  norm_num [optCost, norm, plane] at h
  exact h

theorem loss_balanced : loss (1/4) (1/2) = 0 := by norm_num [loss, massTerm]

theorem tilt_not_balanced {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) :
    1/4 ≠ optA u v ∨ 1/2 ≠ optB u v := by
  by_contra! hn
  have hp := norm_pos u v
  have h₁ := (opt_ABC u v).2.2.2
  rw [← hn.2] at h₁
  have hN : norm u v = 1 := by
    rw [eq_div_iff hp.ne'] at h₁
    linarith only [h₁]
  have hB := hn.2
  rw [optB,← hn.1,hN,div_one] at hB
  have hv := (exp_eq_one_iff _).mp (show exp (-v) = 1 by linarith only [hB])
  have hA := hn.1
  rw [optA,hN,div_one] at hA
  have hu := (exp_eq_one_iff _).mp (show exp (-(u+v)) = 1 by linarith only [hA])
  rcases h with h|h <;> exact h (by linarith)

end Near

