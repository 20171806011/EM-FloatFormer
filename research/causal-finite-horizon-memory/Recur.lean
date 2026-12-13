import Private
noncomputable section
namespace Marginal.Horizon

abbrev Pay := ℕ → ℝ
def Cut (U : ℕ) (f : Pay) := ∀ t, U < t → f t = 0
def Safe (f : Pay) := ∀ t, 0 ≤ f t ∧ f t ≤ 1
def Far (W : ℕ) (f : Pay) := ∀ t v, t+W < v → f t + f v ≤ 1

theorem back {U : ℕ} {P : ℕ → Prop} (top : ∀ t, U < t → P t)
    (go : ∀ t, t ≤ U → (∀ j, t < j → P j) → P t) (t : ℕ) : P t := by
  suffices b : ∀ n t : ℕ, U < t+n → P t from b (U+1) t (by omega)
  intro n
  induction n with
  | zero => exact fun i h => top i h
  | succ n ih =>
    intro i h
    rcases le_or_gt i U with z|z
    · exact go i z (fun j v => ih j (by omega))
    exact top i z

def mean (U : ℕ) (b f : Pay) := ∑ k ∈ Finset.range (U+1), b k * f k
def mass (U : ℕ) (b : Pay) := ∑ k ∈ Finset.range (U+1), b k
variable {U : ℕ} {b f g : Pay} {a : ℝ}

theorem mean_mono (hb : ∀ k, 0 ≤ b k) (h : ∀ k, f k ≤ g k) :
    mean U b f ≤ mean U b g :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hb k)
theorem mean_const (U : ℕ) (b : Pay) (x : ℝ) :
    mean U b (fun _ => x) = mass U b * x := by rw [mean,mass,Finset.sum_mul]
theorem mean_plus (U : ℕ) (b f g : Pay) :
    mean U b (fun k => f k+g k) = mean U b f+mean U b g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]
theorem mean_minus (U : ℕ) (b f g : Pay) :
    mean U b (fun k => f k-g k) = mean U b f-mean U b g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]
theorem mean_scal (U : ℕ) (b f : Pay) (c : ℝ) :
    mean U b (fun k => c*f k) = c*mean U b f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem mean_le (hb : ∀ k, 0 ≤ b k) (h : ∀ k, f k ≤ a) :
    mean U b f ≤ mass U b * a := (mean_mono hb h).trans_eq (mean_const _ _ _)

theorem mean_ge (hb : ∀ k, 0 ≤ b k) (h : ∀ k, a ≤ f k) :
    mass U b * a ≤ mean U b f := (mean_const U b a).symm.trans_le (mean_mono hb h)

theorem mean_zero (U : ℕ) (b : Pay) (h : ∀ k, f k = 0) :
    mean U b f = 0 := by rw [funext h,mean_const,mul_zero]

def solve (U : ℕ) (b f : Pay) (t : ℕ) : ℝ :=
  if _ht : t ≤ U then f t + mean U b (fun k => solve U b f (t+1+k)) else 0
termination_by U+1-t
decreasing_by omega

theorem solve_cut (U : ℕ) (b f : Pay) : Cut U (solve U b f) := by
  intro t ht
  rw [solve, dite_eq_right (by omega)]

theorem solve_step (b : Pay) (hf : Cut U f) (t : ℕ) :
    solve U b f t = f t + mean U b (fun k => solve U b f (t+1+k)) := by
  rcases le_or_gt t U with z|z
  · rw [solve,dite_eq_left z]
  rw [solve_cut _ _ _ _ z,hf t z,mean_zero U b (fun k => solve_cut U b f (t+1+k) (by omega)),zero_add]

theorem solve_safe (hb : ∀ k, 0 ≤ b k) (ha : 0 ≤ a) (ha1 : a+mass U b ≤ 1) (hf : Safe f) :
    Safe (solve U b (fun t => a*f t)) := by
  unfold Safe
  refine back (U:=U) ?_ ?_
  · intro t h
    rw [solve_cut _ _ _ t h]; simp
  intro t ht ih
  rw [solve,dite_eq_left ht]
  have lo := mean_ge (U:=U) hb (f:=fun k => solve U b (fun i => a*f i) (t+1+k))
    (fun k => (ih (t+1+k) (by omega)).1)
  have hi := mean_le (U:=U) hb (f:=fun k => solve U b (fun i => a*f i) (t+1+k))
    (fun k => (ih (t+1+k) (by omega)).2)
  obtain ⟨e,j⟩ := hf t
  constructor
  · linarith [mul_nonneg ha e]
  linarith [mul_le_mul_of_nonneg_left j ha]

end Marginal.Horizon
#print axioms Marginal.Horizon.back
#print axioms Marginal.Horizon.mean_mono
#print axioms Marginal.Horizon.mean_const
#print axioms Marginal.Horizon.mean_plus
#print axioms Marginal.Horizon.mean_minus
#print axioms Marginal.Horizon.mean_scal
#print axioms Marginal.Horizon.mean_le
#print axioms Marginal.Horizon.mean_ge
#print axioms Marginal.Horizon.mean_zero
#print axioms Marginal.Horizon.solve_cut
#print axioms Marginal.Horizon.solve_step
#print axioms Marginal.Horizon.solve_safe
