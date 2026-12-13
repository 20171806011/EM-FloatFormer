import Actuator
noncomputable section
namespace Spectral

/-- Integer form of the two Pareto tables.
    Physical representative = (A/D,B/D) and X = 64 times the Cantor state. -/
structure Row (n : ℕ) where
  lo : ℤ
  hi : ℤ
  A : ℤ
  B : ℤ
  D : ℤ
  high : Bool
  left : Fin n
  right : Fin n

def seven : Fin 7 → Row 7
  | 0 => ⟨0,0,4123*32,-27,131360,false,4,1⟩
  | 1 => ⟨48,48,4083*32,16381,131104,false,5,3⟩
  | 2 => ⟨32,40,32,3,32,false,5,3⟩
  | 3 => ⟨56,64,32,5,32,true,5,3⟩
  | 4 => ⟨-48,-48,4083*32,-16381,131104,false,6,2⟩
  | 5 => ⟨-40,-32,32,-3,32,false,6,2⟩
  | _ => ⟨-64,-56,32,-5,32,true,6,2⟩

def nine : Fin 9 → Row 9
  | 0 => ⟨0,0,4123*32,-27,131360,false,5,1⟩
  | 1 => ⟨48,48,4083*32,16381,131104,false,6,3⟩
  | 2 => ⟨32,40,32,3,32,false,6,3⟩
  | 3 => ⟨56,60,146543*32,712341,4722464,false,6,4⟩
  | 4 => ⟨62,64,65023*32,343821,2099744,false,6,4⟩
  | 5 => ⟨-48,-48,4083*32,-16381,131104,false,7,2⟩
  | 6 => ⟨-40,-32,32,-3,32,false,7,2⟩
  | 7 => ⟨-60,-56,146543*32,-712341,4722464,false,8,2⟩
  | _ => ⟨-64,-62,65023*32,-343821,2099744,false,8,2⟩

variable {n : ℕ}

def checkEnd (r : Row n) (z : ℤ) :=
  (384*(r.A-r.D))^2 + (384*r.B-z*r.D)^2 ≤ 16*r.D^2

def checkRow (T : Fin n → Row n) (r : Row n) :=
  0 < r.D ∧
  1024 * (r.A^2+r.B^2) = (if r.high then 1049 else 1033) * r.D^2 ∧
  4*(T r.left).lo ≤ r.lo-192 ∧ r.hi-192 ≤ 4*(T r.left).hi ∧
  4*(T r.right).lo ≤ r.lo+192 ∧ r.hi+192 ≤ 4*(T r.right).hi ∧
  checkEnd r r.lo ∧ checkEnd r r.hi

instance (T : Fin n → Row n) (r : Row n) : Decidable (checkRow T r) := by
  unfold checkRow checkEnd
  infer_instance

theorem seven_checked : ∀ i, checkRow seven (seven i) := by decide
theorem nine_checked : ∀ i, checkRow nine (nine i) ∧ (nine i).high = false := by decide

def jump (T : Fin n → Row n) (i : Fin n) (o : Bool) :=
  if o then (T i).right else (T i).left

def contains (r : Row n) (x : ℝ) := (r.lo : ℝ) ≤ 64*x ∧ 64*x ≤ r.hi

theorem invariant_step (T : Fin n → Row n) (i : Fin n) (o : Bool) (x : ℝ)
    (hc : checkRow T (T i)) (h : contains (T i) x) :
    contains (T (jump T i o)) (prependDigit x o) := by
  obtain ⟨_,_,hl,hl',hr,hr',_,_⟩ := hc
  have h₁ : (4:ℝ)*(T (T i).left).lo ≤ (T i).lo-192 := by exact_mod_cast hl
  have h₂ : ((T i).hi:ℝ)-192 ≤ 4*(T (T i).left).hi := by exact_mod_cast hl'
  have h₃ : (4:ℝ)*(T (T i).right).lo ≤ (T i).lo+192 := by exact_mod_cast hr
  have h₄ : ((T i).hi:ℝ)+192 ≤ 4*(T (T i).right).hi := by exact_mod_cast hr'
  unfold contains at *
  cases o
  · simp only [jump,prependDigit,digit,Bool.false_eq_true,ite_false]
    constructor <;> linarith
  · simp only [jump,prependDigit,digit,ite_true]
    constructor <;> linarith

theorem invariant_all (T : Fin n → Row n) (i : Fin n) (x : ℝ)
    (hc : ∀ j, checkRow T (T j)) (h : contains (T i) x) (w : List Bool) :
    contains (T (w.foldl (jump T) i)) (w.foldl prependDigit x) := by
  induction w generalizing i x with
  | nil => exact h
  | cons o _ ih => exact ih _ _ (invariant_step T i o x (hc i) h)

def tableLoss (r : Row n) (x : ℝ) : ℝ :=
  (((r.A:ℝ)/r.D-1)^2 + ((r.B:ℝ)/r.D-x/6)^2)/32

theorem interval_bound (T : Fin n → Row n) (r : Row n) (x : ℝ)
    (hc : checkRow T r) (h : contains r x) : tableLoss r x ≤ 1/294912 := by
  obtain ⟨hD,_,_,_,_,_,hl,hr⟩ := hc
  unfold checkEnd at hl hr
  have hd : 0 < (r.D:ℝ) := by exact_mod_cast hD
  have hh : (384*((r.A:ℝ)-r.D))^2 + (384*r.B-64*x*r.D)^2 ≤ 16*r.D^2 := by
    by_cases hz : 0 ≤ 384*(r.B:ℝ) - 64*x*r.D
    · have h1 := mul_le_mul_of_nonneg_right h.1 hd.le
      have h2 : (384*(r.B:ℝ)-64*x*r.D)^2 ≤ (384*r.B-(r.lo:ℝ)*r.D)^2 :=
        pow_le_pow_left₀ hz (by linarith) 2
      apply le_trans (add_le_add (le_refl _) h2)
      exact_mod_cast hl
    · have h1 := mul_le_mul_of_nonneg_right h.2 hd.le
      have h2 : (384*(r.B:ℝ)-64*x*r.D)^2 ≤ (384*r.B-(r.hi:ℝ)*r.D)^2 := by
        rw [← neg_sq, ← neg_sq (384*(r.B:ℝ)-(r.hi:ℝ)*r.D)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      apply le_trans (add_le_add (le_refl _) h2)
      exact_mod_cast hr
  unfold tableLoss
  field_simp
  linarith

theorem uniform_seven (w : List Bool) :
    tableLoss (seven (w.foldl (jump seven) 0)) (w.foldl prependDigit 0) ≤ 1/294912 := by
  apply interval_bound seven _ _ (seven_checked _)
  exact invariant_all seven 0 0 seven_checked (by norm_num [contains,seven]) w

theorem uniform_nine (w : List Bool) :
    tableLoss (nine (w.foldl (jump nine) 0)) (w.foldl prependDigit 0) ≤ 1/294912 := by
  apply interval_bound nine _ _ (nine_checked _).1
  exact invariant_all nine 0 0 (fun i => (nine_checked i).1) (by norm_num [contains,nine]) w

end Spectral

#print axioms Spectral.seven_checked
#print axioms Spectral.nine_checked
#print axioms Spectral.invariant_step
#print axioms Spectral.invariant_all
#print axioms Spectral.interval_bound
#print axioms Spectral.uniform_seven
#print axioms Spectral.uniform_nine
