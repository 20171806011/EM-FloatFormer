import Std
namespace GroupAudit

def face {G : Nat} (cap s : Fin G → Nat) (g : Fin G) : Fin G → Nat :=
  fun j => if j=g then s j else cap j

theorem below_each_top_face {G : Nat} (s cap : Fin G → Nat)
    (h : ∀ j, s j≤cap j) (g : Fin G) :
    ∀ j, s j≤face cap s g j := by
  intro j
  by_cases hj : j=g
  · simp [face,hj]
  · simpa [face,hj] using h j

theorem no_joint_accept_under_a_failed_face {G : Nat}
    (a : (Fin G → Nat) → Bool) (cap s : Fin G → Nat)
    (mono : ∀ x y, (∀ j, x j≤y j) → a x=true → a y=true)
    (h : ∀ j, s j≤cap j)
    (failed : ∃ g, a (face cap s g)=false) : a s=false := by
  obtain ⟨g,hg⟩ := failed
  cases hs : a s with
  | false => rfl
  | true => have hf := mono s (face cap s g) (below_each_top_face s cap h g) hs
            simp [hg] at hf

/-- For n parent indicators, if at least one rejects the AND is false.
The probabilistic bound applies by event containment. -/
theorem release_subset_each_approval (s : List Bool) (h : s.all id=true) :
    ∀ b∈s, b=true := by
  intro b hb
  exact List.all_eq_true.mp h b hb

-- A point count at each parent is k/4, l/4. Coin probabilities are
-- x/4,y/4,z/4 according to seeing 0,1,2 positive audit labels.
def num (k l x y z : Nat) : Nat :=
  (4-k)*(4-l)*x + (k*(4-l)+(4-k)*l)*y + k*l*z

theorem shared_safe_size : ∀ (k l : Fin 5),
    k.val≤2 ∨ l.val≤2 → num k.val l.val 0 0 2≤16 := by decide
theorem shared_worst_safe_power :
    (∀ (k l : Fin 5), 3≤k.val → 3≤l.val → 18≤num k.val l.val 0 0 2) ∧
    num 3 3 0 0 2=18 := by decide
theorem independent_alpha_level_power : num 3 3 0 0 1=9 := by decide

theorem unrestricted_safe_size : ∀ (k l : Fin 5),
    k.val≤2 ∨ l.val≤2 → num k.val l.val 1 0 2≤16 := by decide
theorem unrestricted_worst_safe_power :
    (∀ (k l : Fin 5), 3≤k.val → 3≤l.val → 19≤num k.val l.val 1 0 2) ∧
    num 3 3 1 0 2=19 := by decide

/-- Power upper bounds after averaging the two parent labels.
Variables x,y,z may be scaled integer representations of arbitrary
rational release probabilities, with common denominator d. -/
theorem monotone_optimum_arithmetic (x y z d : Int)
    (hmon : x≤y) (hy : 0≤y) (hn : 2*(y+z)≤d) :
    2*(x+6*y+9*z)≤9*d := by omega

theorem unrestricted_optimum_arithmetic (x y z d : Int)
    (h0 : 4*x≤d) (hy : 0≤y) (hn : 2*(y+z)≤d) :
    4*(x+6*y+9*z)≤19*d := by omega

/-- Scaling the evidence requirement at the maximally favorable count:
a deterministic monotone gate cannot accept if even its top face
is above size. -/
theorem no_nonempty_deterministic_gate (z : Bool) (alpha : Nat)
    (alpha_lt : alpha<2) (size : (if z then 2 else 0)≤alpha) :
    z=false := by
  cases z <;> simp_all <;> omega

/-- Expand the two selection risk-ratio inequalities without
dividing by a mass that might be zero. -/
theorem selection_ratio_interval (p a b d gamma : Int) :
    (a*(d-p)≤gamma*b*p ∧ b*p≤gamma*a*(d-p)) ↔
    (a*d≤(a+gamma*b)*p ∧ (gamma*a+b)*p≤gamma*a*d) := by
  simp only [Int.mul_sub,Int.add_mul]
  omega

theorem one_delivered_sign (p d plus minus G : Nat)
    (hp : p≤d) (ha : 0<p*plus) (hr : plus≤G*minus)
    (hb : (d-p)*minus=0) : p=d := by
  by_cases he : p=d
  · exact he
  · have hpd : 0<d-p := by omega
    have hm : 0<minus := by
      cases minus with
      | zero => simp at hr
                simp [hr] at ha
      | succ i => omega
    have hd := Nat.mul_pos hpd hm
    rw [hb] at hd
    omega

def frame : List (Fin 12) := List.finRange 12
def low (i : Fin 12) : Bool := i.val<3 || i.val==6
def high (i : Fin 12) : Bool := i.val<3 || (i.val≥6 && i.val<11)
def returned (truth : Fin 12 → Bool) (i : Fin 12) : Option Bool :=
  if i.val<6 then some (truth i) else none

theorem censor_worlds_same_ids :
    (∀ i : Fin 12, returned low i=returned high i) ∧
    ((frame.filter low).length=4 ∧ (frame.filter high).length=8) := by decide

theorem finite_censor_risk_ratio :
    (∀ (truth : Fin 12 → Bool), truth=low ∨ truth=high →
      ((frame.filter fun i => returned truth i == some true).length=3 ∧
       (frame.filter fun i => returned truth i == some false).length=3)) := by
  intro f h
  rcases h with he|he <;> subst f <;> decide

/-- These two faces directly bound all asymmetric randomized gates. -/
theorem asymmetric_gate_bound (x y z w d : Int)
    (hy : 0≤y) (_hz : 0≤z)
    (h0 : 4*x≤d) (h1 : 2*(y+w)≤d) (h2 : 2*(z+w)≤d) :
    4*(x+3*y+3*z+9*w)≤19*d := by omega

theorem asymmetric_monotone_bound (x y z w d : Int)
    (hy : 0≤y) (_hz : 0≤z)
    (_hxy : x≤y) (hxz : x≤z) (h1 : 2*(y+w)≤d) (h2 : 2*(z+w)≤d) :
    2*(x+3*y+3*z+9*w)≤9*d := by omega

theorem censor_exact_finite_interval : ∀ p : Fin 13,
    (3≤p.val ∧ 3≤12-p.val ∧ 3*(12-p.val)≤6*p.val
      ∧ 3*p.val≤6*(12-p.val)) ↔ (4≤p.val ∧ p.val≤8) := by decide

#print axioms below_each_top_face
#print axioms no_joint_accept_under_a_failed_face
#print axioms release_subset_each_approval
#print axioms shared_safe_size
#print axioms shared_worst_safe_power
#print axioms independent_alpha_level_power
#print axioms unrestricted_safe_size
#print axioms unrestricted_worst_safe_power
#print axioms monotone_optimum_arithmetic
#print axioms unrestricted_optimum_arithmetic
#print axioms no_nonempty_deterministic_gate
#print axioms selection_ratio_interval
#print axioms one_delivered_sign
#print axioms censor_worlds_same_ids
#print axioms finite_censor_risk_ratio
#print axioms asymmetric_gate_bound
#print axioms asymmetric_monotone_bound
#print axioms censor_exact_finite_interval
end GroupAudit
