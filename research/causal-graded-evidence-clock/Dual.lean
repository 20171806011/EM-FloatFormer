import Kernel

noncomputable section
namespace Grade
open Finset
variable {n : ℕ}

/-- If the second clock is reserved in advance, a stop remains legal. -/
def row (k : Kernel n) (p : ℝ) (t u : Tick) (o : Fin n) :=
  if fits t u then min (charge k p t o none) (charge k p t o (some u))
  else charge k p t o none

def preStart (k : Kernel n) (p : ℝ) (t : Tick) :=
  p*bill t + min (∑ o, row k p t .s o) (∑ o, row k p t .l o)
def flexStart (k : Kernel n) (p : ℝ) (t : Tick) :=
  p*bill t + ∑ o, min (row k p t .s o) (row k p t .l o)
def pre (k : Kernel n) (p : ℝ) := min (1/3) (min (preStart k p .s) (preStart k p .l))
def flex (k : Kernel n) (p : ℝ) := min (1/3) (min (flexStart k p .s) (flexStart k p .l))

theorem row_stop (k : Kernel n) (p : ℝ) (t u : Tick) (o : Fin n) :
    row k p t u o ≤ charge k p t o none := by
  unfold row
  split
  · exact min_le_left _ _
  exact le_rfl

theorem row_read (k : Kernel n) (p : ℝ) (t u : Tick) (o : Fin n) (h : fits t u) :
    row k p t u o ≤ charge k p t o (some u) := by
  simp only [row,h,↓reduceIte]
  exact min_le_right _ _

theorem row_witness (k : Kernel n) (p : ℝ) (t u : Tick) (o : Fin n) :
    ∃ a : Next, (a=none ∨ a=some u) ∧
      (∀ v, a=some v → fits t v) ∧ charge k p t o a = row k p t u o := by
  unfold row
  split
  next h =>
    rcases le_total (charge k p t o none) (charge k p t o (some u)) with hh|hh
    · exact ⟨none,Or.inl rfl,by simp,(min_eq_left hh).symm⟩
    exact ⟨some u,Or.inr rfl,by simpa using h,(min_eq_right hh).symm⟩
  exact ⟨none,Or.inl rfl,by simp,rfl⟩

theorem pre_lower (k : Kernel n) (p : ℝ) (T : Tree n) (hl : legal T) (hf : fixed T) :
    pre k p ≤ value k p T := by
  cases T with
  | stop => simp [value,risk,energy,pre]
  | start t a =>
    obtain ⟨u,hu⟩ := hf
    have h : ∑ o, row k p t u o ≤ ∑ o, charge k p t o (a o) := by
      apply sum_le_sum
      intro i _
      rcases hu i with e|e
      · rw [e]; exact row_stop _ _ _ _ _
      rw [e]; exact row_read _ _ _ _ _ (hl i u e)
    have he : pre k p ≤ preStart k p t := by
      cases t
      · exact (min_le_right _ _).trans (min_le_left _ _)
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [value_start]
    apply he.trans
    apply add_le_add le_rfl
    cases u
    · exact (min_le_left _ _).trans h
    exact (min_le_right _ _).trans h

theorem flex_lower (k : Kernel n) (p : ℝ) (T : Tree n) (hl : legal T) :
    flex k p ≤ value k p T := by
  cases T with
  | stop => simp [value,risk,energy,flex]
  | start t a =>
    have he : flex k p ≤ flexStart k p t := by
      cases t
      · exact (min_le_right _ _).trans (min_le_left _ _)
      exact (min_le_right _ _).trans (min_le_right _ _)
    rw [value_start]
    apply he.trans
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    cases e : a i with
    | none => exact (min_le_left _ _).trans (row_stop _ _ _ _ _)
    | some u =>
      cases u
      · exact (min_le_left _ _).trans (row_read _ _ _ _ _ (hl i _ e))
      exact (min_le_right _ _).trans (row_read _ _ _ _ _ (hl i _ e))

theorem pre_first_attain (k : Kernel n) (p : ℝ) (t : Tick) :
    ∃ T : Tree n, legal T ∧ fixed T ∧ value k p T = preStart k p t := by
  classical
  have h : ∃ u, min (∑ o, row k p t .s o) (∑ o, row k p t .l o) = ∑ o, row k p t u o := by
    rcases le_total (∑ o, row k p t .s o) (∑ o, row k p t .l o) with h|h
    · exact ⟨.s,min_eq_left h⟩
    exact ⟨.l,min_eq_right h⟩
  obtain ⟨u,he⟩ := h
  let a := fun o => Classical.choose (row_witness k p t u o)
  have ha := fun o => Classical.choose_spec (row_witness k p t u o)
  refine ⟨.start t a,fun o => (ha o).2.1,⟨u,fun o => (ha o).1⟩,?_⟩
  rw [value_start,preStart,he]
  exact congrArg (fun x => p*bill t+x) (sum_congr rfl fun i _ => (ha i).2.2)

theorem flex_first_attain (k : Kernel n) (p : ℝ) (t : Tick) :
    ∃ T : Tree n, legal T ∧ value k p T = flexStart k p t := by
  classical
  have h : ∀ o, ∃ u, min (row k p t .s o) (row k p t .l o) = row k p t u o := by
    intro o
    rcases le_total (row k p t .s o) (row k p t .l o) with h|h
    · exact ⟨.s,min_eq_left h⟩
    exact ⟨.l,min_eq_right h⟩
  let u := fun o => Classical.choose (h o)
  let a := fun o => Classical.choose (row_witness k p t (u o) o)
  have ha := fun o => Classical.choose_spec (row_witness k p t (u o) o)
  refine ⟨.start t a,fun o => (ha o).2.1,?_⟩
  rw [value_start,flexStart]
  exact congrArg (fun x => p*bill t+x)
    (sum_congr rfl fun i _ => (ha i).2.2.trans (Classical.choose_spec (h i)).symm)

theorem root_attain (k : Kernel n) (p : ℝ) :
    (∃ T, legal T ∧ fixed T ∧ value k p T = pre k p) ∧
    (∃ T, legal T ∧ value k p T = flex k p) := by
  constructor
  · unfold pre
    rcases le_total ((1:ℝ)/3) (min (preStart k p .s) (preStart k p .l)) with h|h
    · rw [min_eq_left h]
      exact ⟨.stop,trivial,trivial,by simp [value,risk,energy]⟩
    rw [min_eq_right h]
    rcases le_total (preStart k p .s) (preStart k p .l) with g|g
    · rw [min_eq_left g]; exact pre_first_attain k p .s
    rw [min_eq_right g]; exact pre_first_attain k p .l
  · unfold flex
    rcases le_total ((1:ℝ)/3) (min (flexStart k p .s) (flexStart k p .l)) with h|h
    · rw [min_eq_left h]
      exact ⟨.stop,trivial,by simp [value,risk,energy]⟩
    rw [min_eq_right h]
    rcases le_total (flexStart k p .s) (flexStart k p .l) with g|g
    · rw [min_eq_left g]; exact flex_first_attain k p .s
    rw [min_eq_right g]; exact flex_first_attain k p .l

theorem lottery_bound {ι : Type} [Fintype ι] (q : ι → ℝ) (T : ι → Tree n)
    (k : Kernel n) {p v b c : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (hp : 0 < p)
    (hd : ∀ i, v ≤ value k p (T i)) (he : v=b+p*c)
    (hb : ∑ i, q i*risk k (T i) ≤ b) : c ≤ ∑ i, q i*energy k (T i) := by
  have h : v ≤ ∑ i, q i * risk k (T i) + p * ∑ i, q i * energy k (T i) := by
    calc
      v = ∑ i, q i*v := by rw [← sum_mul,hs,one_mul]
      _ ≤ ∑ i, q i*value k p (T i) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hq i)
      _ = _ := by
        simp_rw [value,mul_add,sum_add_distrib]
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => by ring
  apply le_of_mul_le_mul_left _ hp
  linarith

end Grade
#print axioms Grade.row_stop
#print axioms Grade.row_read
#print axioms Grade.row_witness
#print axioms Grade.pre_lower
#print axioms Grade.flex_lower
#print axioms Grade.pre_first_attain
#print axioms Grade.flex_first_attain
#print axioms Grade.root_attain
#print axioms Grade.lottery_bound
