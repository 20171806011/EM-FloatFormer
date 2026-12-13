import Saturation
noncomputable section
namespace Tilt

-- Every conditional fair chance is either terminal or exactly half.
def tri (x : ℝ) := x=0 ∨ x=1/2 ∨ x=1
def Tidy : {n : ℕ} → Event n → Prop
  | 0,.leaf _ => True
  | _+1,.split L R => tri (avg (mass L) (mass R)) ∧ Tidy L ∧ Tidy R

variable {u x y l r : ℝ} {n : ℕ}

theorem tidy_root (A : Event n) (h : Tidy A) : tri (mass A) := by
  cases A with
  | leaf b => cases b <;> simp [tri,mass]
  | split L R => exact h.1

theorem free_floor (a : 0 ≤ u) (b : u ≤ 1) (A : Event n) :
    angle u (mass A) ≤ free u A := by
  rw [← saturated a A n 0 (by omega)]
  exact filled a b _ (angle_stable a b) A _ _ (by omega)

theorem tight_children (a : 0 < u) (b : u < 1) (h : onUnit x) (g : onUnit y) (t : y ≤ x)
    (lx : angle u x ≤ l) (ry : angle u y ≤ r)
    (v : aim ((1+u)/2) l r ≤ angle u (avg x y)) :
    l = angle u x ∧ r = angle u y := by
  have q := (angle_stable a.le b.le).2.2 x y h g t
  have e : 0 < (1+u)/2 := by linarith
  have z : 0 < 1-(1+u)/2 := by linarith
  unfold aim at q v
  constructor
  · by_contra! s
    have g₁ := mul_lt_mul_of_pos_left (lt_of_le_of_ne lx (Ne.symm s)) e
    have g₂ := mul_le_mul_of_nonneg_left ry z.le
    linarith only [q,v,g₁,g₂]
  by_contra! s
  have g₁ := mul_lt_mul_of_pos_left (lt_of_le_of_ne ry (Ne.symm s)) z
  have g₂ := mul_le_mul_of_nonneg_left lx e.le
  linarith only [q,v,g₁,g₂]

theorem no_quarters (a : 0 < u) (b : u < 1) (h : tri x) (g : tri y) (t : y ≤ x)
    (v : aim ((1+u)/2) (angle u x) (angle u y) ≤ angle u (avg x y)) :
    tri (avg x y) := by
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
    norm_num [tri,angle,avg,tent,aim,min_def] at t <;> norm_num [tri,angle,avg,tent,aim,min_def] at v <;> norm_num [avg,tri] <;>
    nlinarith only [a,b,v]

theorem sorted_tight (a : 0 < u) (b : u < 1) (L R : Event n) (t : mass R ≤ mass L)
    (f : free u L = angle u (mass L) → Tidy L)
    (g : free u R = angle u (mass R) → Tidy R)
    (v : aim ((1+u)/2) (free u L) (free u R) ≤ angle u (avg (mass L) (mass R))) :
    Tidy (.split L R) := by
  obtain ⟨p,q⟩ := tight_children a b (mass_unit L) (mass_unit R) t
    (free_floor a.le b.le L) (free_floor a.le b.le R) v
  rw [p,q] at v
  exact ⟨no_quarters a b (tidy_root L (f p)) (tidy_root R (g q)) t v,f p,g q⟩

theorem free_tidy (a : 0 < u) (b : u < 1) (A : Event n)
    (e : free u A = angle u (mass A)) : Tidy A := by
  induction A with
  | leaf z => trivial
  | split L R f g =>
    rw [free,mass] at e
    rcases le_total (mass R) (mass L) with t|t
    · exact sorted_tight a b L R t f g ((le_max_left _ _).trans_eq e)
    rw [avg_flip] at e
    have p := sorted_tight a b R L t g f ((le_max_right _ _).trans_eq e)
    rw [Tidy] at p ⊢
    rw [avg_flip]
    exact ⟨p.1,p.2.2,p.2.1⟩

theorem deterministic (A : Event n) (b : Bool) (e : mass A=if b then 1 else 0) :
    A=constant n b := by
  induction A with
  | leaf a =>
    cases a <;> cases b <;> simp [mass,constant] at *
  | split L R l r =>
    have z := mass_unit L
    have h := mass_unit R
    rw [mass,avg] at e
    rw [constant,l (by cases b <;> simp at e ⊢ <;> linarith),
      r (by cases b <;> simp at e ⊢ <;> linarith)]

theorem deterministic_tidy (n : ℕ) (b : Bool) : Tidy (constant n b) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [constant,Tidy,plain_mass,avg_id]
    exact ⟨by cases b <;> simp [tri],ih,ih⟩

theorem shape (h : tri x) (g : tri y) (t : avg x y=1/2) :
    x=0 ∧ y=1 ∨ x=1 ∧ y=0 ∨ x=1/2 ∧ y=1/2 := by
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> norm_num [avg] at t <;> norm_num [avg]

end Tilt
end

#print axioms Tilt.tidy_root
#print axioms Tilt.free_floor
#print axioms Tilt.tight_children
#print axioms Tilt.no_quarters
#print axioms Tilt.sorted_tight
#print axioms Tilt.free_tidy
#print axioms Tilt.deterministic
#print axioms Tilt.deterministic_tidy
#print axioms Tilt.shape
