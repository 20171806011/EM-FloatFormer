import CarryWalk

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k : ℕ} [NeZero n] {R : ℕ → ℕ → Prop} {a : ℕ → ℕ}
variable {p : Law (Fin n)} {M : Type} [Fintype M]

theorem walk_keys (w : Walk n R a 0 k)
    (caps : ∀ i, cdf p i ≤ cdf (uniform n) i)
    (r : ∀ h i, R h (rank i) ↔ cdf p i ≤ (h:ℝ)/n) :
    Keys (uniform n) p fare 0 (cutAt w) := by
  have t (i : Fin k) : (a i.val:ℝ)/n < cdf p (cutAt w i) :=
    lt_of_not_ge (fun v => w.need _ i.isLt (by
      have z := (r _ _).mpr v
      rw [cut_rank] at z
      exact z))
  have d (i j : Fin k) (e : i < j) (x : Fin n)
      (u : fare x ≤ fare (cutAt w i)+0) (v : cdf p (cutAt w j) ≤ cdf (uniform n) x) :
      False := by
    rw [fare_rank,cut_rank] at u
    rw [uniform_rank] at v
    have l := u.trans (walk_mono w (show i.val+1 ≤ j.val from e) j.isLt.le)
    exact (t j).not_ge (v.trans ((div_le_div_iff_of_pos_right (n_real n)).mpr
      (Nat.cast_le.mpr l)))
  constructor
  · intro i
    exact (div_nonneg (Nat.cast_nonneg _) (n_real _).le).trans_lt (t i)
  · intro x v
    obtain ⟨i,h,g,z⟩ := walk_bracket w (rank_pos x) (rank_cap x)
    rcases eq_or_lt_of_le z with e|e
    · have f : cutAt w ⟨i,h⟩ = x := by
        have l : rank (cutAt w ⟨i,h⟩) = rank x := (cut_rank _ _).trans e.symm
        exact Fin.ext (Nat.succ.inj l)
      refine ⟨⟨i,h⟩,?_⟩
      rw [f,add_zero]
      exact ⟨le_rfl,caps x⟩
    have c := (r _ _).mp (w.skip i h _ g e)
    cases i with
    | zero =>
      rw [w.first,Nat.cast_zero,zero_div] at c
      exact (v.not_ge c).elim
    | succ i =>
      refine ⟨⟨i,by omega⟩,?_⟩
      rw [fare_rank,cut_rank,uniform_rank,cut_rank]
      exact ⟨g.le,c⟩
  · intro i j x u v
    rcases lt_trichotomy i j with h|h|h
    · exact (d i j h x u.1 v.2).elim
    · exact h
    · exact (d j i h x v.1 u.2).elim

def WaitAt (n : ℕ) (l r t d : ℝ) (h i : ℕ) :=
  (i = n → n ≤ h) ∧ (i:ℝ) ≤ h+n*t ∧ l*i ≤ h+n*d ∧ r*(n-(h:ℝ)) ≤ n-(i:ℝ)+n*d

theorem wait_walk (n : ℕ) (l r t d : ℝ) :
    ∃ k a, Walk n (WaitAt n l r t d) a 0 k :=
  walk_exists (fun _ s g => s.not_ge (g.1 rfl)) (Nat.zero_le n)

theorem end_ramp (h : ℕ) (i : Fin n) :
    ramp n 0 ((rank i : ℝ) / n) ≤ (h:ℝ)/n ↔ (rank i = n → n ≤ h) := by
  have g := n_real n
  have z : ramp n 0 ((rank i : ℝ) / n) = 1-(n-rank i : ℝ) := by
    unfold ramp
    field_simp
    ring
  rw [z]
  rcases (rank_cap i).eq_or_lt with e|e
  · rw [e,sub_self,sub_zero,le_div_iff₀ g,one_mul,Nat.cast_le]
    simp
  · have k : (rank i:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt e)
    exact iff_of_true (le_trans (by linarith : 1-(n-rank i:ℝ) ≤ 0)
      (div_nonneg (Nat.cast_nonneg _) g.le)) (fun x => (e.ne x).elim)

theorem wait_rank {l r t d : ℝ} (b : 0 ≤ r) (u : 0 ≤ d)
    (s : Clean (budgetTests l r t d)) (h : ℕ) (i : Fin n) :
    WaitAt n l r t d h (rank i) ↔
    cdf (increments (uniform n) (hull_rising (n_large n) s)) i ≤ (h:ℝ)/n := by
  have g := n_real n
  have e : ramp 1 t ((rank i:ℝ)/n) ≤ (h:ℝ)/n ↔ (rank i:ℝ) ≤ h+n*t := by
    unfold ramp
    field_simp
    constructor <;> intro z <;> linarith
  have f : ramp l (1-l+d) ((rank i:ℝ)/n) ≤ (h:ℝ)/n ↔ l*rank i ≤ h+n*d := by
    unfold ramp
    field_simp
    constructor <;> intro z <;> linarith
  rw [WaitAt,increments_below,uniform_rank,hull_le,end_ramp,
      and_iff_right (div_nonneg (Nat.cast_nonneg _) g.le)]
  rcases eq_or_lt_of_le b with a|a
  · subst r
    have z : 0*(n-(h:ℝ)) ≤ n-(rank i:ℝ)+n*d := by
      linarith [Nat.cast_le (α := ℝ) |>.mpr (rank_cap i),mul_nonneg g.le u]
    rw [zero_mul] at z
    simp [budgetTests,e,f,z]
  · have z : ramp (1/r) (d/r) ((rank i:ℝ)/n) ≤ (h:ℝ)/n ↔
        r*(n-(h:ℝ)) ≤ n-(rank i:ℝ)+n*d := by
      unfold ramp
      field_simp
      constructor <;> intro x <;> linarith
    rw [one_div] at z
    simp [budgetTests,a,e,f,z]

theorem walk_width {l r t d : ℝ} (b : 0 ≤ r) (u : 0 ≤ d)
    (s : Clean (budgetTests l r t d)) (w : Walk n (WaitAt n l r t d) a 0 k) :
    Feasible (uniform n) fare 0 (TestsMet (budgetTests l r t d) (uniform n)) M ↔
    k ≤ Fintype.card M := by
  have z := test_floor s (n_large n) (peak_line n)
  have g := walk_keys w (z.least _ z.kept) (wait_rank b u s)
  simpa only [Fintype.card_fin] using key_count (M := M) fare_mono uniform_full z g

end Carry

#print axioms Carry.walk_keys
#print axioms Carry.wait_walk
#print axioms Carry.end_ramp
#print axioms Carry.wait_rank
#print axioms Carry.walk_width
