import CarryGap
import CarryMerge

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J M : Type} [Fintype J] [Fintype M] {B : Pair J}
variable {n k g m i j : ℕ} [NeZero n] {a : ℕ → ℕ} {t e d : ℝ}

def Affordable (n : ℕ) [NeZero n] (B : Pair J) (e : ℝ) (M : Type) [Fintype M] :=
  let q := uniform n
  Feasible q fare 0 (fun p => premium (⟨p,q⟩ : Pair _) B ≤ e) M

def RadiusWalk (n : ℕ) (B : Pair J) (d : ℝ) (a : ℕ → ℕ) (k : ℕ) :=
  Walk n (WaitAt n (nearest B) (nearest (flipPair B)) 1 d) a 0 k

theorem radius_exists (n : ℕ) (B : Pair J) (d : ℝ) : ∃ k a, RadiusWalk n B d a k :=
  wait_walk _ _ _ _ _

theorem radius_width (z : 0 ≤ d) (w : RadiusWalk n B d a k) :
    Feasible (uniform n) fare 0 (TestsMet (pricedTests B 1 d) (uniform n)) M ↔
      k ≤ Fintype.card M :=
  walk_width (near_zero _) z (priced_clean B zero_le_one z) w

theorem radius_zero (w : RadiusWalk n B 0 a k) (u : tieMass B = 0) :
    Affordable n B 0 M ↔ k ≤ Fintype.card M := by
  simpa only [Affordable,Feasible,price_open _ _ _ u] using radius_width (M := M) le_rfl w

theorem radius_lower (B : Pair J) : ∃ u : ℝ, 0 < u ∧
    ∀ (n : ℕ) [NeZero n] (M : Type) [Fintype M] (e : ℝ), 0 ≤ e → Affordable n B e M →
      (∀ k a, RadiusWalk n B (e/u) a k → k ≤ Fintype.card M) ∧
      (0 < tieMass B → ∀ g, Gap n (e/tieMass B) g → n ≤ Fintype.card M*g) := by
  obtain ⟨u,b,y⟩ := priced_necessary B
  refine ⟨u,b,?_⟩
  intro n _ M _ e l f
  obtain ⟨F,G,s,z⟩ := f
  obtain ⟨v,r⟩ := y _ (uniform n) _ e z
  refine ⟨fun _ _ h => (radius_width (div_nonneg l b.le) h).mp ⟨F,G,s,v⟩,?_⟩
  intro x g d
  apply (tv_width (div_nonneg l x.le) d).mp
  exact ⟨F,G,s,(le_div_iff₀ x).mpr ((mul_comm _ _).le.trans r)⟩

theorem radius_upper (w : RadiusWalk n B d a k)
    (y : 0 ≤ d) (v : 0 ≤ t) (g₁ : Gap n t g)
    (b : tieMass B*t+2*d ≤ e) (h : n ≤ m*g)
    (x : m + k ≤ Fintype.card M + 1) : Affordable n B e M := by
  have u := (tv_width (M := Fin m) v g₁).mpr (by simpa using h)
  have z := (radius_width (M := Fin k) y w).mpr (by simp)
  obtain ⟨F,G,s,r,f⟩ := merge_width (H := M) uniform_full fare_mono
    (fun _ _ p a => (p 1 zero_le_one).trans a)
    (fun _ _ p a l i => (p _ ((priced_clean B zero_le_one y) _ i).1).trans (a l i))
    u z (by simpa using x)
  refine ⟨F,G,s,priced_sufficient _ _ B y b ?_⟩
  obtain ⟨_,c,j⟩ := (met_budget _ _ _ _ _ _ (near_zero _) y).mp f
  exact (met_budget _ _ _ _ _ _ (near_zero _) y).mpr ⟨r,c,j⟩

theorem radius_tv (B : Pair J) (y : 0 ≤ e) (s : Gap n e g)
    (h : n ≤ Fintype.card M*g) : Affordable n B e M := by
  obtain ⟨F,G,r,t⟩ := (tv_width (M := M) y s).mpr h
  exact ⟨F,G,r,(premium_tv _ _).trans t⟩

end Carry

#print axioms Carry.radius_exists
#print axioms Carry.radius_width
#print axioms Carry.radius_zero
#print axioms Carry.radius_lower
#print axioms Carry.radius_upper
#print axioms Carry.radius_tv
