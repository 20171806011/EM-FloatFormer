import Construct
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharedTape
noncomputable section
open Finset

structure Law (D : Type) [Fintype D] where
  p : D → ℝ
  ok : ∀ a, 0 ≤ p a
  norm : ∑ a, p a = 1

def bit (x : Prop) : ℝ := by classical exact if x then 1 else 0

variable {D : Type} [Fintype D]
def mass (μ : Law D) : ℕ → (List D → Prop) → ℝ
  | 0, G => bit (G [])
  | k+1, G => ∑ d, μ.p d * mass μ k (fun ds => G (d::ds))

variable {G H : List D → Prop} {t n m : ℕ} {μ : Law D} {view : D → Row}

theorem increases (imp : ∀ ds, ds.length=t → G ds → H ds) :
    mass μ t G ≤ mass μ t H := by
  induction t generalizing G H with
  | zero =>
    specialize imp [] rfl
    unfold mass bit
    split <;> split <;> first | solve_by_elim | norm_num
  | succ t ih =>
    rw [mass,mass]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
      (ih fun ds len => imp (d::ds) (by simp [len])) (μ.ok _)

theorem diff (imp : ∀ ds, ds.length=t → H ds → G ds) :
    mass μ t (fun ds => G ds ∧ ¬ H ds) = mass μ t G - mass μ t H := by
  induction t generalizing G H with
  | zero =>
    specialize imp [] rfl
    by_cases h : H []
    · simp [mass,bit,h,imp h]
    · by_cases g : G [] <;> simp [mass,bit,h,g]
  | succ t ih =>
    rw [mass,mass,mass,← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    rw [← mul_sub]
    exact congrArg (μ.p d * ·) (ih (G:=fun ds => G (d::ds)) (H:=fun ds => H (d::ds))
      fun ds len => imp (d::ds) (by simp [len]))

def rate (μ : Law D) (view : D → Row) := ∑ d, μ.p d * bit (safe (view d))

theorem bounds (μ : Law D) (view : D → Row) :
    0 ≤ rate μ view ∧ rate μ view ≤ 1 := by
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg (μ.ok _) (by unfold bit; split <;> simp)
  · unfold rate
    rw [← μ.norm]
    exact sum_le_sum fun d _ => mul_le_of_le_one_right (μ.ok _) (by unfold bit; split <;> simp)

theorem clean_chance (μ : Law D) (view : D → Row) (n : ℕ) :
    mass μ n (fun ds => clean (ds.map view)) = rate μ view ^ n := by
  induction n with
  | zero => simp [mass,bit,clean]
  | succ n ih =>
    rw [mass,pow_succ',← ih]
    unfold rate
    rw [sum_mul]
    apply sum_congr rfl
    intro d _
    rw [mul_assoc]
    apply congrArg (μ.p d * ·)
    by_cases good : safe (view d)
    · simp [clean_cons,good,bit]
    · have z (k : ℕ) : mass μ k (fun _ => False) = 0 := by
        induction k with
        | zero => simp [mass,bit]
        | succ k h => simp [mass,h]
      simp [clean_cons,good,bit,z]

theorem clear_chance (μ : Law D) (view : D → Row) (hn : n ≤ t) :
    mass μ t (fun ds => clear n (ds.map view)) = rate μ view ^ n := by
  induction t,hn using Nat.le_induction with
  | base =>
    have eq (ds : List D) (hl : ds.length=n) : clear n (ds.map view) ↔ clean (ds.map view) := by
      simp [clear,hl]
    rw [← clean_chance μ view n]
    exact le_antisymm (increases fun ds h => (eq ds h).mp)
      (increases fun ds h => (eq ds h).mpr)
  | succ t hn ih =>
    have eq (d : D) (ds : List D) (hl : ds.length=t) :
        clear n ((d::ds).map view) ↔ clear n (ds.map view) := by
      simp only [clear,List.map_cons,List.length_cons,List.length_map,hl]
      rw [show t+1-n=t-n+1 by omega,List.drop_succ_cons]
    rw [mass]
    calc
      _ = ∑ d, μ.p d * rate μ view ^ n := by
        apply sum_congr rfl
        intro d _
        rw [← ih]
        exact congrArg (μ.p d * ·) (le_antisymm
          (increases fun ds h => (eq d ds h).mp) (increases fun ds h => (eq d ds h).mpr))
      _ = _ := by rw [← sum_mul,μ.norm,one_mul]

theorem window_chance (μ : Law D) (view : D → Row) (nm : n≤m) (mt : m≤t) :
    mass μ t (fun ds => window n m (ds.map view)) =
    rate μ view ^ n - rate μ view ^ m := by
  rw [← clear_chance μ view (le_trans nm mt),← clear_chance μ view mt]
  exact diff fun _ _ => clear_le nm

def prob (μ : Law D) (view : D → Row) (s : Bool) (o : Bool → Bool) (t n m : ℕ) :=
  mass μ t (fun ds => wins n m s o (ds.map view))

theorem upper (μ : Law D) (view : D → Row) (s : Bool) (o : Bool → Bool)
    (nm : n≤m) (mt : m<t) :
    prob μ view s o t n m ≤ rate μ view ^ n - rate μ view ^ m := by
  rw [← window_chance μ view nm mt.le]
  exact increases fun ds h => necessary nm (by simp [h,mt])

theorem achieved (μ : Law D) (view : D → Row) (nm : n≤m) (mt : m<t) :
    prob μ (normalize ∘ view) true id t n m = rate μ view ^ n - rate μ view ^ m := by
  rw [← window_chance μ view nm mt.le]
  have e (ds : List D) (h : ds.length=t) :
      wins n m true id (ds.map (normalize ∘ view)) ↔ window n m (ds.map view) := by
    rw [← List.map_map]
    exact exact_window nm (by simp [h,mt])
  exact le_antisymm (increases fun ds h => (e ds h).mp) (increases fun ds h => (e ds h).mpr)

def coin (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : Law Bool where
  p b := if b then r else 1-r
  ok b := by cases b <;> simp [hr,hr']
  norm := by simp

theorem bernoulli {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (nm : n≤m) (mt : m<t) :
    prob (coin r hr hr') action true id t n m = r ^ n - r ^ m := by
  have h := achieved (coin r hr hr') action nm mt
  have e : normalize ∘ action = action := by
    funext b
    cases b <;> rfl
  rw [e] at h
  have g : rate (coin r hr hr') action = r := by simp [rate,coin,bit,safe,action]
  rwa [g] at h

#print axioms increases
#print axioms diff
#print axioms bounds
#print axioms clean_chance
#print axioms clear_chance
#print axioms window_chance
#print axioms upper
#print axioms achieved
#print axioms bernoulli
end
end SharedTape
