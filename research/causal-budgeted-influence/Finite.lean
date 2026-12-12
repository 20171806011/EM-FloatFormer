import Shift
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace Tilt

def time (n : ℕ) := Real.sqrt ((n:ℝ)+9)
def par (u : ℝ) : Profile := fun n w x => curve u (w:ℝ) (time n) x

variable {u x y : ℝ} {n w : ℕ}

theorem time_big (n : ℕ) : 3 ≤ time n := by
  unfold time
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem step_clock (n : ℕ) : Clock (time (n+1)) (time n) := by
  refine ⟨time_big _,by linarith [time_big n],?_,?_⟩
  · apply Real.sqrt_le_sqrt
    simp
  unfold time
  rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem par_large (a : 0 ≤ u) (b : u ≤ 1) (z : 0 < w)
    (h : onUnit x) (g : onUnit y) (e : y ≤ x)
    (large : bend (avg x y) ≤ ((x-y)/2)^2 *
        ((time (n+1)+time n)*((w:ℝ)+time (n+1)))) :
    Node u (par u) n w x y := by
  have c := step_clock n
  have d : 0 ≤ (w:ℝ) := by positivity
  have m := room_bound a b d (by linarith [c.big] : 0 < time (n+1)) h g e
  have z₁ : 1 ≤ (w:ℝ) := by exact_mod_cast z
  obtain ⟨p,q⟩ := charged_pair a c (by norm_num) z₁ (by norm_num) h g e large
  rw [one_mul] at p q
  have sub : ((w-1:ℕ):ℝ)=(w:ℝ)-1 := by rw [Nat.cast_sub z,Nat.cast_one]
  right
  constructor
  · unfold par
    rw [sub]
    have k := aim_mono (p:=(1+u)/2) (by linarith) (by linarith) p q
    unfold aim at *
    linarith only [k,m]
  intro two
  have z₂ : 2 ≤ (w:ℝ) := by exact_mod_cast two
  obtain ⟨v,t⟩ := charged_pair a c (by norm_num) z₂ (by norm_num) h g e large
  have retain := curve_time a d c.pos c.ordered h
  have sub₂ : ((w-2:ℕ):ℝ)=(w:ℝ)-2 := by rw [Nat.cast_sub two];norm_num
  unfold par
  rw [sub₂]
  exact (trial_cost a b m retain p q v t).2

theorem finite_certificate (a : 0 ≤ u) (b : u ≤ 1) : Certificate u (par u) := by
  constructor
  · intro n x _
    simp [par,curve,frac]
  · intro n w
    exact curve_stable a b (Nat.cast_nonneg w) (by linarith [time_big n])
  intro n w x y z _ h g e
  rcases le_total (((x-y)/2)^2 * ((time (n+1)+time n)*((w:ℝ)+time (n+1)))) (bend (avg x y))
    with f|f
  · left
    exact waiter a (step_clock n) (Nat.cast_nonneg _) f
  exact par_large a b z h g e f

theorem finite_all (a : 0 ≤ u) (b : u ≤ 1) (A : Event n) (r s : ℕ) :
    mass A + u * (((r:ℝ)+2*s)/((r:ℝ)+2*s+Real.sqrt ((n:ℝ)+9))) *
      (mass A*(1-mass A)) ≤ value u r s A := by
  have h := lower_from_certificate a b (finite_certificate a b) A r s
  simpa only [par,curve,frac,time,bend,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h

theorem finite_half (a : 0 ≤ u) (b : u ≤ 1) (A : Event n) (r s : ℕ) (h : mass A=1/2) :
    (u/4) * (((r:ℝ)+2*s)/((r:ℝ)+2*s+Real.sqrt ((n:ℝ)+9))) ≤ value u r s A-1/2 := by
  have z := finite_all a b A r s
  rw [h] at z
  linarith only [z]

end Tilt
end

#print axioms Tilt.time_big
#print axioms Tilt.step_clock
#print axioms Tilt.par_large
#print axioms Tilt.finite_certificate
#print axioms Tilt.finite_all
#print axioms Tilt.finite_half
