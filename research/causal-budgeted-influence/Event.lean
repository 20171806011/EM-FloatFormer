import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Tilt

inductive Event : ℕ → Type
  | leaf (b : Bool) : Event 0
  | split {n : ℕ} (L R : Event n) : Event (n+1)

-- Left is bit zero, right is bit one. Expenditure is incurred before
-- observing this bit, with no information about a latent fair draw.
inductive Plan : ℕ → Type
  | done : Plan 0
  | wait {n : ℕ} (L R : Plan n) : Plan (n+1)
  | spend {n : ℕ} (right : Bool) (L R : Plan n) : Plan (n+1)

def cost : {n : ℕ} → Plan n → ℕ
  | 0,.done => 0
  | _+1,.wait L R => max (cost L) (cost R)
  | _+1,.spend _ L R => max (cost L) (cost R) + 1

def avg (x y : ℝ) := (x+y)/2
def aim (p x y : ℝ) := p*x+(1-p)*y

def mass : {n : ℕ} → Event n → ℝ
  | 0,.leaf b => if b then 1 else 0
  | _+1,.split L R => avg (mass L) (mass R)

def score (p : ℝ) : {n : ℕ} → Event n → Plan n → ℝ
  | 0,.leaf b,.done => if b then 1 else 0
  | _+1,.split L R,.wait P Q => avg (score p L P) (score p R Q)
  | _+1,.split L R,.spend true P Q => aim p (score p R Q) (score p L P)
  | _+1,.split L R,.spend false P Q => aim p (score p L P) (score p R Q)

def best (p : ℝ) : {n : ℕ} → ℕ → Event n → ℝ
  | 0,_,.leaf b => if b then 1 else 0
  | _+1,0,.split L R => avg (best p 0 L) (best p 0 R)
  | _+1,k+1,.split L R =>
    max (avg (best p (k+1) L) (best p (k+1) R))
      (max (aim p (best p k L) (best p k R)) (aim p (best p k R) (best p k L)))

variable {n : ℕ} {x y u v : ℝ} {p : ℝ}

theorem avg_mono (l : x ≤ u) (r : y ≤ v) : avg x y ≤ avg u v := by
  unfold avg; linarith

theorem aim_mono (q : 0 ≤ p) (b : p ≤ 1) (l : x ≤ u) (r : y ≤ v) :
    aim p x y ≤ aim p u v :=
  add_le_add (mul_le_mul_of_nonneg_left l q) (mul_le_mul_of_nonneg_left r (by linarith))

theorem avg_id (x : ℝ) : avg x x=x := by unfold avg; ring

theorem aim_id (p x : ℝ) : aim p x x=x := by unfold aim; ring

theorem aim_sort (h : 1/2 ≤ p) (r : y ≤ x) : aim p y x ≤ aim p x y := by
  unfold aim
  nlinarith

theorem mass_unit (A : Event n) : 0 ≤ mass A ∧ mass A ≤ 1 := by
  induction A with
  | leaf b => cases b <;> simp [mass]
  | split L R i j => rw [mass]; unfold avg; constructor <;> linarith

theorem best_zero (p : ℝ) (A : Event n) : best p 0 A=mass A := by
  induction A with
  | leaf b => rfl
  | split L R i j => rw [best,mass,i,j]

theorem wait_le (p : ℝ) (L R : Event n) (k : ℕ) :
    avg (best p k L) (best p k R) ≤ best p k (.split L R) := by
  cases k
  · exact le_rfl
  rw [best]
  exact le_max_left _ _

theorem left_le (p : ℝ) (L R : Event n) (k : ℕ) :
    aim p (best p k L) (best p k R) ≤ best p (k+1) (.split L R) := by
  rw [best]
  exact le_max_of_le_right (le_max_left _ _)

theorem right_le (p : ℝ) (L R : Event n) (k : ℕ) :
    aim p (best p k R) (best p k L) ≤ best p (k+1) (.split L R) := by
  rw [best]
  exact le_max_of_le_right (le_max_right _ _)

theorem upper (q : 0 ≤ p) (b : p ≤ 1) (A : Event n) (P : Plan n)
    (k : ℕ) (h : cost P ≤ k) : score p A P ≤ best p k A := by
  induction P generalizing k with
  | done => cases A; exact le_rfl
  | wait P Q ih jh =>
    cases A with
    | split L R =>
      rw [cost,max_le_iff] at h
      rw [score]
      exact (avg_mono (ih L k h.1) (jh R k h.2)).trans (wait_le p L R k)
  | spend z P Q ih jh =>
    rw [cost] at h
    cases k with
    | zero => omega
    | succ k =>
      cases A with
      | split L R =>
        cases z
        · rw [score]
          exact (aim_mono q b (ih L k (by omega)) (jh R k (by omega))).trans (left_le p L R k)
        rw [score]
        exact (aim_mono q b (jh R k (by omega)) (ih L k (by omega))).trans (right_le p L R k)

theorem realize (p : ℝ) (A : Event n) (k : ℕ) :
    ∃ P : Plan n, cost P ≤ k ∧ score p A P=best p k A := by
  induction A generalizing k with
  | leaf b => exact ⟨.done,Nat.zero_le _,rfl⟩
  | split L R ih jh =>
    obtain ⟨P,u,e⟩ := ih k
    obtain ⟨Q,v,h⟩ := jh k
    cases k with
    | zero =>
      exact ⟨.wait P Q,max_le u v,by rw [score,e,h,best]⟩
    | succ k =>
      obtain ⟨S,g,w⟩ := ih k
      obtain ⟨T,r,a⟩ := jh k
      rw [best]
      rcases le_total (max (aim p (best p k L) (best p k R))
         (aim p (best p k R) (best p k L))) (avg (best p (k+1) L) (best p (k+1) R)) with b|b
      · exact ⟨.wait P Q,max_le u v,by rw [score,e,h,max_eq_left b]⟩
      rw [max_eq_right b]
      rcases le_total (aim p (best p k L) (best p k R)) (aim p (best p k R) (best p k L)) with l|l
      · exact ⟨.spend true S T,Nat.succ_le_succ (max_le g r),by rw [score,w,a,max_eq_right l]⟩
      exact ⟨.spend false S T,Nat.succ_le_succ (max_le g r),by rw [score,w,a,max_eq_left l]⟩

theorem exact_value (q : 0 ≤ p) (b : p ≤ 1) (A : Event n) (k : ℕ) (x : ℝ) :
    x ≤ best p k A ↔ ∃ P : Plan n, cost P ≤ k ∧ x ≤ score p A P := by
  constructor
  · intro h
    obtain ⟨P,u,v⟩ := realize p A k
    exact ⟨P,u,h.trans_eq v.symm⟩
  rintro ⟨P,u,v⟩
  exact v.trans (upper q b A P k u)

end Tilt
end

#print axioms Tilt.avg_mono
#print axioms Tilt.aim_mono
#print axioms Tilt.avg_id
#print axioms Tilt.aim_id
#print axioms Tilt.aim_sort
#print axioms Tilt.mass_unit
#print axioms Tilt.best_zero
#print axioms Tilt.wait_le
#print axioms Tilt.left_le
#print axioms Tilt.right_le
#print axioms Tilt.upper
#print axioms Tilt.realize
#print axioms Tilt.exact_value
