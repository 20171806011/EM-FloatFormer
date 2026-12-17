import Mathlib.Analysis.MeanInequalities

namespace ThreeInterfaces
noncomputable section

abbrev Reader := Bool→Bool→Bool→ℝ

def sign (u : Bool) : ℝ := if u then 1 else -1

def two (f : Bool→ℝ) : ℝ := (f false+f true)/2

def four (f : Bool→Bool→ℝ) : ℝ := two (fun x=>two (f x))

def eight (f : Reader) : ℝ := two (fun x=>four (f x))

def physical (a b t u x y z : ℝ) : ℝ := a*x*y + b*z + z*(t*x+u*y)

def goal (a b t u : ℝ) : Reader :=
  fun x y z=>physical a b t u (sign x) (sign y) (sign z)

def meanRisk (T p : Reader) : ℝ := eight (fun x y z=>(T x y z-p x y z)^2)

def affine (c d e f : ℝ) : Reader :=
  fun x y z=>c+d*sign x+e*sign y+f*sign z

theorem score_nonnegative (T p : Reader) : 0≤meanRisk T p := by
  unfold meanRisk eight four two
  positivity

theorem loss_without_new_symbol (a b t u : ℝ) (p : Bool→Bool→ℝ) :
    meanRisk (goal a b t u) (fun x y _=>p x y) =
      b^2+t^2+u^2+four (fun x y=>(a*sign x*sign y-p x y)^2) := by
  norm_num [meanRisk,goal,physical,eight,four,two,sign]
  ring

theorem loss_without_old_y (a b t u : ℝ) (p : Bool→Bool→ℝ) :
    meanRisk (goal a b t u) (fun x _ z=>p x z) =
      a^2+u^2+four (fun x z=>(b*sign z+t*sign x*sign z-p x z)^2) := by
  norm_num [meanRisk,goal,physical,eight,four,two,sign]
  ring

theorem affine_reader_exact_risk (a b t u c d e f : ℝ) :
    meanRisk (goal a b t u) (affine c d e f) =
      a^2+t^2+u^2+c^2+d^2+e^2+(b-f)^2 := by
  norm_num [meanRisk,goal,physical,eight,four,two,sign,affine]
  ring

theorem polynomial_reader_exact_risk (a b t u p q : ℝ) :
    meanRisk (goal a b t u) (goal a b p q) = (t-p)^2+(u-q)^2 := by
  norm_num [meanRisk,goal,physical,eight,four,two,sign]
  ring

theorem opposite_couplings_same_feedback_bound (a b t u : ℝ) (p : Reader) :
    (meanRisk (goal a b t u) p+meanRisk (goal a b (-t) (-u)) p)/2 =
      meanRisk (goal a b 0 0) p + t^2+u^2 := by
  norm_num [meanRisk,goal,physical,eight,four,two,sign]
  ring

theorem opposite_couplings_worst (a b t u : ℝ) (p : Reader) :
    t^2+u^2≤max (meanRisk (goal a b t u) p) (meanRisk (goal a b (-t) (-u)) p) := by
  have H := opposite_couplings_same_feedback_bound a b t u p
  linarith [score_nonnegative (goal a b 0 0) p,
    le_max_left (meanRisk (goal a b t u) p) (meanRisk (goal a b (-t) (-u)) p),
    le_max_right (meanRisk (goal a b t u) p) (meanRisk (goal a b (-t) (-u)) p)]

theorem zero_new_mode_write_preserves (a b t u p q x y : ℝ) :
    physical a b t u x y 0=physical a b p q x y 0 := by
  simp [physical]

theorem baseline_gain_only_coupling (a b t u p q : ℝ) :
    meanRisk (goal a b t u) (goal a b 0 0)-meanRisk (goal a b t u) (goal a b p q)
      =2*(t*p+u*q)-(p^2+q^2) := by
  rw [polynomial_reader_exact_risk,polynomial_reader_exact_risk]
  ring

theorem new_innovation_floor_is_exact (a b t u : ℝ) :
    (∀ p : Bool→Bool→ℝ, b^2+t^2+u^2≤meanRisk (goal a b t u) (fun x y _=>p x y)) ∧
    meanRisk (goal a b t u) (fun x y _=>a*sign x*sign y)=b^2+t^2+u^2 := by
  constructor
  · intro p
    rw [loss_without_new_symbol]
    have E : 0≤four (fun x y=>(a*sign x*sign y-p x y)^2) := by
      unfold four two
      positivity
    linarith
  · rw [loss_without_new_symbol]
    simp [four,two]

theorem dropped_old_y_floor_is_exact (a b t u : ℝ) :
    (∀ p : Bool→Bool→ℝ, a^2+u^2≤meanRisk (goal a b t u) (fun x _ z=>p x z)) ∧
    meanRisk (goal a b t u) (fun x _ z=>b*sign z+t*sign x*sign z)=a^2+u^2 := by
  constructor
  · intro p
    rw [loss_without_old_y]
    have E : 0≤four (fun x z=>(b*sign z+t*sign x*sign z-p x z)^2) := by
      unfold four two
      positivity
    linarith
  · rw [loss_without_old_y]
    simp [four,two]

theorem affine_floor_is_exact (a b t u : ℝ) :
    (∀ c d e f, a^2+t^2+u^2≤meanRisk (goal a b t u) (affine c d e f)) ∧
    meanRisk (goal a b t u) (affine 0 0 0 b)=a^2+t^2+u^2 := by
  constructor
  · intro c d e f
    rw [affine_reader_exact_risk]
    linarith [sq_nonneg c,sq_nonneg d,sq_nonneg e,sq_nonneg (b-f)]
  · rw [affine_reader_exact_risk]
    ring

#print axioms score_nonnegative
#print axioms loss_without_new_symbol
#print axioms loss_without_old_y
#print axioms affine_reader_exact_risk
#print axioms polynomial_reader_exact_risk
#print axioms opposite_couplings_same_feedback_bound
#print axioms opposite_couplings_worst
#print axioms zero_new_mode_write_preserves
#print axioms baseline_gain_only_coupling
#print axioms new_innovation_floor_is_exact
#print axioms dropped_old_y_floor_is_exact
#print axioms affine_floor_is_exact
end
end ThreeInterfaces
