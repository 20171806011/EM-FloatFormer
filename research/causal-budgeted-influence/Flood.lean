import Rules
noncomputable section
namespace Tilt

variable {u x y : ℝ} {n r s : ℕ}

def onUnit (x : ℝ) := 0 ≤ x ∧ x ≤ 1

def Stable (u : ℝ) (F : ℝ → ℝ) :=
  F 0 ≤ 0 ∧ F 1 ≤ 1 ∧ ∀ x y, onUnit x → onUnit y → y ≤ x →
    F (avg x y) ≤ aim ((1+u)/2) (F x) (F y)

theorem post_same (u x y : ℝ) : avg x (aim u x y)=aim ((1+u)/2) x y := by
  unfold aim avg
  ring

theorem avg_flip (x y : ℝ) : avg y x=avg x y := by rw [avg,avg,add_comm]

theorem filled (a : 0 ≤ u) (b : u ≤ 1) (F : ℝ → ℝ) (g : Stable u F) (A : Event n)
    (r s : ℕ) (h : n ≤ r+s) : F (mass A) ≤ value u r s A := by
  induction A generalizing r s with
  | leaf x =>
    cases x
    · exact g.1
    exact g.2.1
  | @split t L R l j =>
    rw [mass]
    have i := mass_unit L
    have m := mass_unit R
    have pr : 0 ≤ (1+u)/2 := by linarith
    have qr : (1+u)/2 ≤ 1 := by linarith
    by_cases z : 0<r
    · have w := pre_bound u r s L R z
      have p := l (r-1) s (by omega)
      have q := j (r-1) s (by omega)
      rcases le_total (mass R) (mass L) with e|e
      · exact (g.2.2 _ _ i m e).trans ((aim_mono pr qr p q).trans ((le_max_left _ _).trans w))
      rw [avg_flip]
      exact (g.2.2 _ _ m i e).trans ((aim_mono pr qr q p).trans ((le_max_right _ _).trans w))
    have w := post_bound u r s L R (by omega)
    have p := l r (s-1) (by omega)
    have q := j r (s-1) (by omega)
    rcases le_total (mass R) (mass L) with e|e
    · have v := avg_mono (l r s (by omega)) (aim_mono a b p q)
      rw [post_same] at v
      exact (g.2.2 _ _ i m e).trans (v.trans w.1)
    have v := avg_mono (aim_mono a b q p) (j r s (by omega))
    rw [avg_flip,post_same] at v
    rw [avg_flip]
    exact (g.2.2 _ _ m i e).trans (v.trans w.2)

def tent (x : ℝ) := min x (1-x)

def angle (u x : ℝ) := x+u*tent x

theorem tent_slope (h : y ≤ x) :
    tent (avg x y) ≤ tent x + (x-y)/2 ∧ tent (avg x y) ≤ tent y+(x-y)/2 := by
  unfold tent avg
  cases le_total x (1-x) <;> cases le_total y (1-y) <;>
    cases le_total ((x+y)/2) (1-(x+y)/2) <;>
    simp_all only [min_eq_left,min_eq_right] <;> constructor <;> linarith

theorem angle_stable (a : 0 ≤ u) (b : u ≤ 1) : Stable u (angle u) := by
  refine ⟨by norm_num [angle,tent],by norm_num [angle,tent],?_⟩
  intro x y _ _ h
  obtain ⟨p,q⟩ := tent_slope h
  have e := aim_mono (p:=(1+u)/2) (by linarith) (by linarith) p q
  rw [aim_id] at e
  have g := mul_le_mul_of_nonneg_left e a
  unfold angle
  unfold aim avg at *
  linarith only [g]

def constant : (n : ℕ) → Bool → Event n
  | 0,b => .leaf b
  | t+1,b => .split (constant t b) (constant t b)

theorem plain_mass (n : ℕ) (b : Bool) : mass (constant n b)=if b then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [constant,mass,ih,avg_id]

theorem plain_value (u : ℝ) (n : ℕ) (b : Bool) (r s : ℕ) :
    value u r s (constant n b)=if b then 1 else 0 := by
  induction n generalizing r s with
  | zero => rfl
  | succ n ih =>
    simp [constant,value,ih,choosePre,after,aim_id,avg_id]

def coordinate (n : ℕ) : Event (n+1) := .split (constant n false) (constant n true)

theorem coordinate_mass (n : ℕ) : mass (coordinate n)=1/2 := by
  norm_num [coordinate,mass,plain_mass,avg]

theorem coordinate_value (a : 0 ≤ u) (n r s : ℕ) (h : 0<r+s) :
    value u r s (coordinate n)=(1+u)/2 := by
  simp only [coordinate,value,plain_value,Bool.false_eq_true,ite_false,ite_true,
    choosePre,after,aim,avg,mul_zero,mul_one,add_zero,zero_add,max_def]
  split_ifs <;> first | omega | linarith

theorem filled_exact (a : 0 ≤ u) (b : u ≤ 1) (r s n : ℕ) (g : n+1 ≤ r+s) :
    (∀ A : Event (n+1), mass A=1/2 → (1+u)/2 ≤ value u r s A) ∧
      ∃ A : Event (n+1), mass A=1/2 ∧ value u r s A=(1+u)/2 := by
  constructor
  · intro A h
    have v := filled a b _ (angle_stable a b) A r s g
    rw [h] at v
    norm_num [angle,tent] at v
    linarith
  exact ⟨coordinate n,coordinate_mass n,coordinate_value a n r s (by omega)⟩

end Tilt
end

#print axioms Tilt.post_same
#print axioms Tilt.avg_flip
#print axioms Tilt.filled
#print axioms Tilt.tent_slope
#print axioms Tilt.angle_stable
#print axioms Tilt.plain_mass
#print axioms Tilt.plain_value
#print axioms Tilt.coordinate_mass
#print axioms Tilt.coordinate_value
#print axioms Tilt.filled_exact
