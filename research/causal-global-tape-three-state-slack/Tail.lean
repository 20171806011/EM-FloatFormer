import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Slack
noncomputable section
open Finset

abbrev S := Fin 3
abbrev Word := List Bool
abbrev Target := Word → Bool
abbrev Row := S → Bool → S
abbrev Out := S → Bool

structure Model (D : Type) [Fintype D] where
  p : D → ℝ
  nn : ∀ u, 0≤p u
  norm : ∑ u, p u = 1
  view : D → Row

def run (s : S) : List Row → Word → S
  | t::ts,b::bs => run (t s b) ts bs
  | _,_ => s

def test (s : S) (o : Out) (f : Target) (ds : List Row) :=
  ∀ x, x.length=ds.length → o (run s ds x) = f x

def bit (h : Prop) : ℝ := by classical exact if h then 1 else 0

variable {D : Type} [Fintype D] {μ : Model D}
def avg (μ : Model D) : ℕ → (List D → ℝ) → ℝ
  | 0,f => f []
  | k+1,f => ∑ u, μ.p u * avg μ k (fun xs => f (u::xs))

/-- Failure probability in thousandths, for one starting name, simultaneously
    over all remaining words. The common scale avoids decimal rounding. -/
def err (μ : Model D) (o : Out) (n : ℕ) (f : Target) (s : S) :=
  1000 * avg μ n (fun xs => bit (¬test s o f (xs.map μ.view)))

def marginal (μ : Model D) (s : S) (x : Bool) (z : S) :=
  ∑ u, μ.p u * bit (μ.view u s x=z)

def modal (μ : Model D) (d : Row) :=
  ∀ s x z, marginal μ s x z ≤ marginal μ s x (d s x)

variable {n : ℕ} {g h : List D → ℝ} {o : Out} {s : S} {f k : Target}

theorem monotone (e : ∀ ds, ds.length=n → g ds ≤ h ds) : avg μ n g ≤ avg μ n h := by
  induction n generalizing g h with
  | zero => exact e [] rfl
  | succ n ih =>
    rw [avg,avg]
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      (ih fun v lv => e (u::v) (by simp [lv])) (μ.nn u)

theorem const (μ : Model D) (n : ℕ) (c : ℝ) : avg μ n (fun _ => c)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [avg,ih,←sum_mul,μ.norm,one_mul]

theorem plus (μ : Model D) (n : ℕ) (g h : List D → ℝ) :
    avg μ n (fun ds => g ds+h ds)=avg μ n g+avg μ n h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg,avg,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [←mul_add,ih (fun v => g (u::v)) (fun v => h (u::v))]

theorem range (μ : Model D) (o : Out) (n : ℕ) (f : Target) (s : S) :
    0 ≤ err μ o n f s ∧ err μ o n f s ≤ 1000 := by
  unfold err
  set H := fun xs : List D => bit (¬ test s o f (xs.map μ.view))
  have lo : 0≤avg μ n H := by
    rw [←const μ n 0]; apply monotone; intro _ _; unfold H bit; split <;> simp
  have hi : avg μ n H ≤ 1 := by
    rw [←const μ n 1]; apply monotone; intro _ _; unfold H bit; split <;> simp
  constructor <;> linarith

def disagree (n : ℕ) (f k : Target) :=
  ∃ x : Word, x.length=n ∧ f x≠k x

theorem incompatible (μ : Model D) (o : Out) (s : S) (e : disagree n f k) :
    1000 ≤ err μ o n f s + err μ o n k s := by
  obtain ⟨x,lx,ne⟩ := e
  unfold err
  rw [←mul_add,←plus]
  apply le_trans (b:=(1000:ℝ)*avg μ n (fun _ => 1)) (by rw [const,mul_one])
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply monotone
  intro v lv
  have bad (a : test s o f (v.map μ.view)) (b : test s o k (v.map μ.view)) : False :=
    ne ((a x (by simp [lv,lx])).symm.trans (b x (by simp [lv,lx])))
  by_cases a : test s o f (v.map μ.view)
  · have h : ¬ test s o k (v.map μ.view) := bad a; simp [bit,a,h]
  · by_cases b : test s o k (v.map μ.view) <;> norm_num [bit,a,b]

theorem nonnegative (μ : Model D) (s : S) (x : Bool) (z : S) :
    0≤marginal μ s x z :=
  sum_nonneg fun _ _ => mul_nonneg (μ.nn _) (by unfold bit; split <;> simp)

theorem expand (μ : Model D) (s : S) (x : Bool) (w : S → ℝ) :
    ∑ z, marginal μ s x z*w z = ∑ u, μ.p u*w (μ.view u s x) := by
  unfold marginal
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp [bit]

theorem total (μ : Model D) (s : S) (x : Bool) : ∑ z, marginal μ s x z=1 := by
  simpa [μ.norm] using expand μ s x (fun _ => 1)

theorem choose_table (μ : Model D) : ∃ d, modal μ d := by
  have h (s : S) (x : Bool) : ∃ z, ∀ y, marginal μ s x y ≤ marginal μ s x z := by
    obtain ⟨z,_,g⟩ := Finset.exists_max_image Finset.univ (marginal μ s x)
      (by exact ⟨0,mem_univ _⟩)
    exact ⟨z,fun y => g y (mem_univ _)⟩
  choose d good using h
  exact ⟨d,good⟩

def child (f : Target) (x : Bool) : Target := fun y => f (x::y)

theorem one_step (μ : Model D) (o : Out) (n : ℕ) (f : Target) (s : S) (x : Bool) :
    ∑ z, marginal μ s x z * err μ o n (child f x) z ≤ err μ o (n+1) f s := by
  rw [expand]
  unfold err
  rw [avg,mul_sum]
  apply sum_le_sum
  intro d _
  rw [mul_left_comm (μ.p d)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (μ.nn d)
  apply monotone
  intro ds _
  have imp (g : test s o f ((d::ds).map μ.view)) :
      test (μ.view d s x) o (child f x) (ds.map μ.view) := by
    intro y l
    exact g (x::y) (by simp [l])
  by_cases h : test s o f ((d::ds).map μ.view)
  · simp only [bit,ite_eq_right (not_not_intro h),ite_eq_right (not_not_intro (imp h)), le_refl]
  · simp only [bit,ite_eq_left h]; split <;> simp

theorem obtain_child (h : err μ o (n+1) f s ≤ 11) (x : Bool) :
    ∃ z, err μ o n (child f x) z ≤ 11 := by
  obtain ⟨z,_,least⟩ := Finset.exists_min_image Finset.univ (err μ o n (child f x))
    (by exact ⟨0,mem_univ _⟩)
  refine ⟨z,le_trans ?_ ((one_step μ o n f s x).trans h)⟩
  have b := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_left
    (least y (mem_univ _)) (nonnegative μ s x y)
  rwa [←sum_mul,total,one_mul] at b

theorem residual (u : Word) (h : err μ o (u.length+n) f s ≤ 11) :
    ∃ z, err μ o n (fun y => f (u++y)) z ≤ 11 := by
  induction u generalizing f s with
  | nil => exact ⟨s,by simpa using h⟩
  | cons x u ih =>
    rw [List.length_cons,Nat.succ_add] at h
    obtain ⟨z,g⟩ := obtain_child h x
    exact ih (f:=child f x) (s:=z) g

#print axioms monotone
#print axioms const
#print axioms plus
#print axioms range
#print axioms incompatible
#print axioms nonnegative
#print axioms expand
#print axioms total
#print axioms choose_table
#print axioms one_step
#print axioms obtain_child
#print axioms residual
end
end Slack
