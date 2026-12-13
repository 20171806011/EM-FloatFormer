import CarryLower

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n a : ℕ} [NeZero n]

def debt (n a : ℕ) : ℝ := ((a:ℝ)-2)/n
def threeTests (n a : ℕ) : Tests :=
  [(1/2,1/2+debt n a/2),(1,1/3),(2,debt n a)]

theorem triple_clean (n : ℕ) [NeZero n] (g : 3 ≤ a) : Clean (threeTests n a) := by
  have v : (3:ℝ) ≤ a := by exact_mod_cast g
  have d : 0 ≤ debt n a := div_nonneg (by linarith) (n_real _).le
  intro w h
  simp only [threeTests,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp only <;> constructor
  all_goals first | linarith | constructor <;> linarith

theorem n_large (n : ℕ) [NeZero n] : (1:ℝ) ≤ n := by
  exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n) : 1 ≤ n)

theorem peak_line (n : ℕ) [NeZero n] : ExtraLine n (uniform n) := by
  apply extra_max _ (n_large n)
  simp only [uniform,mul_inv_cancel₀ (n_real n).ne',le_refl]

def goalLaw (n : ℕ) [NeZero n] (g : 3 ≤ a) : Law (Fin n) :=
  increments (uniform n) (hull_rising (n_large n) (triple_clean n g))

theorem goal_met (n : ℕ) [NeZero n] (g : 3 ≤ a) :
    TestsMet (threeTests n a) (uniform n) (goalLaw n g) :=
  (test_floor (triple_clean n g) (n_large n) (peak_line n)).meets

theorem goal_cap (h : n = 3*a) (g : 3 ≤ a) {i : Fin n} {j : ℕ}
    (r : rank i < n) (u : rank i ≤ a-2 + 2*j)
    (v : rank i ≤ a+j) (w : 2*rank i ≤ n+(a-2)+j) :
    cdf (goalLaw n g) i ≤ (j:ℝ)/n := by
  have d := n_real n
  have k : (n:ℝ) = 3*a := by exact_mod_cast h
  have g' : (↑(a-2) : ℝ) = a-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have r' : (rank i:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt r)
  have u' : (rank i:ℝ) ≤ (↑(a-2) : ℝ) + 2*j := by exact_mod_cast u
  have v' : (rank i:ℝ) ≤ a + (j:ℝ) := by exact_mod_cast v
  have w' : 2*(rank i:ℝ) ≤ n + (↑(a-2) : ℝ) + j := by exact_mod_cast w
  rw [goalLaw,increments_below,uniform_rank,hull_le]
  refine ⟨div_nonneg (Nat.cast_nonneg _) d.le,?_,?_⟩
  · have t : ramp (n:ℝ) 0 ((rank i:ℝ)/n) = 1-(n-rank i : ℝ) := by
      unfold ramp
      field_simp
      ring
    rw [t]
    exact le_trans (by linarith : (1:ℝ) - (n-rank i : ℝ) ≤ 0)
      (div_nonneg (Nat.cast_nonneg _) d.le)
  · intro z e
    simp only [threeTests,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl <;> simp only [ramp,debt] <;> field_simp <;> linarith

def threeCuts (h : n = 3*a) (g : 3 ≤ a) (i : Fin 3) : Fin n :=
  posIndex (if i.val = 0 then a-1 else if i.val = 1 then 2*a else n)
    (by split_ifs <;> omega) (by split_ifs <;> omega)

theorem goal_hits (h : n = 3*a) (g : 3 ≤ a) :
    Hits (uniform n) (goalLaw n g) fare 0 (threeCuts h g) := by
  intro i v
  have t := rank_cap i
  have b : a-2 < rank i := by
    by_contra! k
    have x := goal_cap h g (i := i) (j := 0) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.cast_zero,zero_div] at x
    exact v.not_ge x
  by_cases u : rank i < 2*a
  · refine ⟨0,?_⟩
    rw [fare_rank,uniform_rank,threeCuts,pos_rank]
    change a-1 ≤ rank i ∧ cdf (goalLaw n g) i ≤ (↑(a-1):ℝ)/n
    exact ⟨by omega,goal_cap h g (by omega) (by omega) (by omega) (by omega)⟩
  by_cases l : rank i < n
  · refine ⟨1,?_⟩
    rw [fare_rank,uniform_rank,threeCuts,pos_rank]
    change 2*a ≤ rank i ∧ cdf (goalLaw n g) i ≤ (↑(2*a):ℝ)/n
    exact ⟨by omega,goal_cap h g l (by omega) (by omega) (by omega)⟩
  · refine ⟨2,?_⟩
    rw [fare_rank,uniform_rank,threeCuts,pos_rank]
    change n ≤ rank i ∧ cdf (goalLaw n g) i ≤ (n:ℝ)/n
    rw [div_self (n_real _).ne']
    exact ⟨by omega,cdf_le _ _⟩

theorem goal_bill (h : n = 3*a) (g : 3 ≤ a) :
    let p := (⟨goalLaw n g,uniform n⟩ : Pair _)
    tv p ≤ 1/3 ∧ fixed p standard ≤ 5/9 - 4/(3*(n:ℝ)) := by
  intro p
  have e := goal_met n g
  have u : tv p ≤ 1/3 :=
    e (1,1/3) (by simp [threeTests])
  refine ⟨u,?_⟩
  have l : profile p (1/2) ≤ 1/2+debt n a/2 :=
    e (1/2,1/2+debt n a/2) (by simp [threeTests])
  have r : profile p 2 ≤ debt n a :=
    e (2,debt n a) (by simp [threeTests])
  have d := n_real n
  have k : (n:ℝ) = 3*a := by exact_mod_cast h
  have f : (2*(1/2+debt n a/2)+debt n a)/3 = 5/9 - 4/(3*(n:ℝ)) := by
    unfold debt
    field_simp
    linarith
  rw [twice,← f]
  linarith

theorem any_three (h : n = 3*a) (g : 3 ≤ a) {F : Channel (Fin n) (Fin 3)}
    {G : Channel (Fin 3) (Fin n)} (s : Safe fare 0 F G) :
    let p := (⟨outputLaw (uniform n) F G,uniform n⟩ : Pair _)
    tv p ≤ 1/3 → 5/9 - 4/(3*(n:ℝ)) ≤ fixed p standard := by
  intro p u
  obtain ⟨w,d⟩ := names_needed (p := p.left) fare_mono s
    (q := uniform n) (fun _ => le_rfl)
  exact low_price d h g u

/-- Exact least two-stage error, including a deterministic writer and
one stochastic decoder attaining it under both hard constraints. -/
theorem three_price (h : n = 3*a) (g : 3 ≤ a) :
    let q := uniform n
    let z := 5/9 - 4/(3*(n:ℝ))
    (∀ (F : Channel (Fin n) (Fin 3)) (G : Channel (Fin 3) (Fin n)),
      Safe fare 0 F G →
      tv (⟨outputLaw q F G,q⟩ : Pair _) ≤ 1/3 →
      z ≤ fixed (⟨outputLaw q F G,q⟩ : Pair _) standard) ∧
    ∃ (f : Fin n → Fin 3) (G : Channel (Fin 3) (Fin n)), Safe fare 0 (pureLaw ∘ f) G ∧
      tv (⟨outputLaw q (pureLaw ∘ f) G,q⟩ : Pair _) ≤ 1/3 ∧
      fixed (⟨outputLaw q (pureLaw ∘ f) G,q⟩ : Pair _) standard = z := by
  intro q z
  refine ⟨fun _ _ s => any_three h g s,?_⟩
  obtain ⟨f,G,s,v⟩ := names_suffice fare_mono uniform_full (goal_hits h g)
  obtain ⟨u,t⟩ := goal_bill h g
  have l := any_three h g s
  dsimp only at l
  rw [v] at l
  refine ⟨f,G,s,?_⟩
  dsimp only [q]
  rw [v]
  exact ⟨u,le_antisymm t (l u)⟩

end Carry

#print axioms Carry.triple_clean
#print axioms Carry.n_large
#print axioms Carry.peak_line
#print axioms Carry.goal_met
#print axioms Carry.goal_cap
#print axioms Carry.goal_hits
#print axioms Carry.goal_bill
#print axioms Carry.any_three
#print axioms Carry.three_price
