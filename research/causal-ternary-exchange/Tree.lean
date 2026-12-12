import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
noncomputable section
namespace Tri

inductive Letter where
  | a | b | c
  deriving DecidableEq

open Letter

def three {α : Type} (x y z : α) : Letter → α
  | a => x
  | b => y
  | c => z

def total {α : Type} [Add α] (v : Letter → α) := v a + v b + v c
def top {α : Type} [Max α] (v : Letter → α) := max (v a) (max (v b) (v c))

inductive Event : ℕ → Type
  | leaf (x : Bool) : Event 0
  | fork {n : ℕ} (kids : Letter → Event n) : Event (n+1)

def branch {n : ℕ} (X Y Z : Event n) := Event.fork (three X Y Z)
def size : {n : ℕ} → Event n → ℕ
  | 0,.leaf x => if x then 1 else 0
  | _+1,.fork kids => total fun i => size (kids i)

variable {n : ℕ} {α : Type}

theorem size_limit (A : Event n) : size A ≤ 3^n := by
  induction A with
  | leaf x => cases x <;> simp [size]
  | @fork t K ih =>
    rw [size,total,pow_succ]
    have p := ih a
    have q := ih b
    have r := ih c
    omega

theorem top_mem [LinearOrder α] (v : Letter → α) : ∃ i, v i = top v := by
  unfold top
  rcases le_total (max (v b) (v c)) (v a) with h|h
  · exact ⟨a,(max_eq_left h).symm⟩
  rw [max_eq_right h]
  rcases le_total (v c) (v b) with q|q
  · exact ⟨b,(max_eq_left q).symm⟩
  exact ⟨c,(max_eq_right q).symm⟩

theorem le_top [LinearOrder α] (v : Letter → α) (i : Letter) : v i ≤ top v := by
  cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem top_mono [LinearOrder α] {v w : Letter → α} (h : ∀ i, v i ≤ w i) :
    top v ≤ top w := max_le_max (h a) (max_le_max (h b) (h c))

theorem total_mono {v w : Letter → ℝ} (h : ∀ i, v i ≤ w i) :
    total v ≤ total w := add_le_add (add_le_add (h a) (h b)) (h c)

theorem total_eq {v w : Letter → ℝ} (h : ∀ i, v i=w i) :
    total v = total w := by rw [funext h]

theorem total_nat (v : Letter → ℕ) :
    total (fun i => (v i:ℝ)) = ((total v:ℕ):ℝ) := by simp [total]

theorem top_nat (v : Letter → ℕ) :
    top (fun i => (v i:ℝ)) = ((top v:ℕ):ℝ) := by simp [top]

-- All expectations here are unnormalised totals. Divide by 3^n at the root.
def trial (u stay change : ℝ) := (1-u)*stay + u*change

def direct (u : ℝ) (v : Letter → ℝ) := trial u (total v) (3 * top v)

def seen (u : ℝ) (s : ℕ) (keep pay : Letter → ℝ) (i : Letter) :=
  if 0 < s then max (keep i) (trial u (pay i) (top pay)) else keep i

def act (u : ℝ) (r : ℕ) (w : ℝ) (v : Letter → ℝ) :=
  if 0 < r then max w (direct u v) else w

def value (u : ℝ) : {n : ℕ} → ℕ → ℕ → Event n → ℝ
  | 0,_,_,.leaf z => if z then 1 else 0
  | _+1,r,s,.fork K =>
    act u r (total (seen u s (fun i => value u r s (K i))
       (fun i => value u r (s-1) (K i)))) (fun i => value u (r-1) s (K i))

def prob (u : ℝ) (r s : ℕ) (A : Event n) := value u r s A / 3^n

variable {u x y z v : ℝ}

theorem trial_mono (p : 0 ≤ u) (q : u ≤ 1) (l : x ≤ y) (g : z ≤ v) :
    trial u x z ≤ trial u y v :=
  add_le_add (mul_le_mul_of_nonneg_left l (by linarith)) (mul_le_mul_of_nonneg_left g p)

theorem direct_mono (p : 0 ≤ u) (q : u ≤ 1) {v w : Letter → ℝ} (h : ∀ i, v i ≤ w i) :
    direct u v ≤ direct u w :=
  trial_mono p q (total_mono h) (mul_le_mul_of_nonneg_left (top_mono h) (by norm_num))

theorem idle (u : ℝ) (A : Event n) : value u 0 0 A=(size A:ℝ) := by
  induction A with
  | leaf z => cases z <;> simp [size,value]
  | fork K ih => simp [size,value,seen,act,total,ih]

theorem pre_le (u : ℝ) (r s : ℕ) (K : Letter → Event n) :
    direct u (fun i => value u r s (K i)) ≤ value u (r+1) s (.fork K) := by
  rw [value,act,ite_eq_left (by omega : 0<r+1)]
  exact le_max_right _ _

theorem see_le (u : ℝ) (r s : ℕ) (K : Letter → Event n) :
    total (seen u s (fun i => value u r s (K i)) (fun i => value u r (s-1) (K i))) ≤
      value u r s (.fork K) := by
  rw [value,act]
  split
  · exact le_max_left _ _
  exact le_rfl

end Tri
end

#print axioms Tri.size_limit
#print axioms Tri.top_mem
#print axioms Tri.le_top
#print axioms Tri.top_mono
#print axioms Tri.total_mono
#print axioms Tri.total_eq
#print axioms Tri.total_nat
#print axioms Tri.top_nat
#print axioms Tri.trial_mono
#print axioms Tri.direct_mono
#print axioms Tri.idle
#print axioms Tri.pre_le
#print axioms Tri.see_le
