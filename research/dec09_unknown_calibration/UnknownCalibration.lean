import Std
namespace UnknownCalibration

/-- Under a controlled policy, equal one-read laws for every action imply
equal products on every path, including choices that depend on past reports. -/
def pathWeight {W A Z : Type} (law : W → A → Z → Nat)
    (policy : List Z → A) (world : W) (past : List Z) : List Z → Nat
  | [] => 1
  | z::zs => law world (policy past) z *
      pathWeight law policy world (z::past) zs

theorem controlled_alias {W A Z : Type} (law : W → A → Z → Nat)
    (policy : List Z → A) (a b : W) (eq : ∀ p z, law a p z = law b p z)
    (past reports : List Z) :
    pathWeight law policy a past reports = pathWeight law policy b past reports := by
  induction reports generalizing past with
  | nil => rfl
  | cons z zs ih => simp only [pathWeight, eq, ih]

theorem right_residue (m a b : Int) : (a%m+b)%m = (a+b)%m := by
  rw [Int.add_emod (a%m) b, Int.emod_emod, ← Int.add_emod a b]

/-- Radius one on six ticks accepts exactly the complement of an antipodal answer. -/
theorem antipodal_complement (t : Int) :
    t%6 < 3 ↔ ¬ ((t+3)%6 < 3) := by
  let r := t%6
  have r0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have r6 : r < 6 := Int.emod_lt_of_pos _ (by omega)
  rw [← right_residue 6 t 3]
  change r<3 ↔ ¬ ((r+3)%6<3)
  by_cases ht : r<3
  · rw [Int.emod_eq_of_lt (by omega : 0≤r+3) (by omega : r+3<6)]
    omega
  · have h := Int.add_emod (r-3) 6 6
    rw [show r-3+6=r+3 by omega, Int.emod_self, Int.add_zero, Int.emod_emod,
      Int.emod_eq_of_lt (by omega : 0≤r-3) (by omega : r-3<6)] at h
    rw [h]
    omega

/-- Bayesian failure when the calibration mode with more weight is chosen:
the error on the other mode is the complement, not a second unrelated loss. -/
theorem posterior_failure (p q s e : Nat) (hp : q ≤ p) (he : e ≤ s) :
    p*e+q*(s-e) = q*s+(p-q)*e := by
  have h : p = (p-q)+q := by omega
  calc
    p*e+q*(s-e) = ((p-q)+q)*e+q*(s-e) := by rw [← h]
    _ = (p-q)*e+q*s := by rw [Nat.add_mul, Nat.add_assoc, ← Nat.mul_add, show e+(s-e)=s by omega]
    _ = q*s+(p-q)*e := Nat.add_comm _ _

theorem posterior_monotone (p q s e e' : Nat) (hp : q ≤ p)
    (he : e ≤ e') (he' : e' ≤ s) :
    p*e+q*(s-e) ≤ p*e'+q*(s-e') := by
  rw [posterior_failure _ _ _ _ hp (by omega), posterior_failure _ _ _ _ hp he']
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (p-q) he) (q*s)

def calWeight (theta z : Bool) : Nat := if theta==z then 3 else 1
def calTape (theta : Bool) : List Bool → Nat
  | [] => 1
  | z::zs => calWeight theta z * calTape theta zs

theorem bsc_single_domination (a b z : Bool) : calWeight a z ≤ 3 * calWeight b z := by
  cases a <;> cases b <;> cases z <;> decide

theorem bsc_tape_domination (a b : Bool) (zs : List Bool) :
    calTape a zs ≤ 3^zs.length * calTape b zs := by
  induction zs with
  | nil => simp [calTape]
  | cons z zs ih =>
    simp only [calTape,List.length_cons,Nat.pow_succ]
    have hh := Nat.mul_le_mul (bsc_single_domination a b z) ih
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh

theorem active_allocation_bound (m n e : Int) (em : e≤m) (en : e≤n) :
    2*e≤m+n := by omega

theorem fixed_allocation_bound (m n e₂ : Int) (em : e₂≤2*m) (en : e₂≤n) :
    3*e₂≤2*(m+n) := by omega

def worldV (t y : Nat) := (y+3*t)%6

theorem world_alias (y : Nat) : worldV 0 y = worldV 1 ((y+3)%6) := by
  have h : ((y+3)%6+3)%6=(y+3+3)%6 := by
    rw [Nat.add_mod ((y+3)%6) 3 6, Nat.mod_mod, ← Nat.add_mod (y+3) 3 6]
  simp only [worldV,Nat.mul_zero,Nat.add_zero,Nat.mul_one,h,show y+3+3=y+6 by omega]
  exact (Nat.add_mod_right y 6).symm

/-- Powered integer certificates for the two strict logarithmic comparisons
in the early/late calibration allocation. -/
theorem fast_wrong_bound : 15^16 * 5^24 * 2^66 < 8^16 * 12^24 * 3^33 := by decide

theorem slow_penalty_bound : 5^20 * 2^6 < 4^12 * 8^8 * 3^3 := by decide

#print axioms fast_wrong_bound
#print axioms slow_penalty_bound
#print axioms controlled_alias
#print axioms right_residue
#print axioms antipodal_complement
#print axioms posterior_failure
#print axioms posterior_monotone
#print axioms bsc_single_domination
#print axioms bsc_tape_domination
#print axioms active_allocation_bound
#print axioms fixed_allocation_bound
#print axioms world_alias
end UnknownCalibration
