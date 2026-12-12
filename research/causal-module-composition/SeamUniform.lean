import SeamGreedy

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {n m k : ℕ}

def flatMass (hn : 0 < n) : Mass n where
  p _ := 1 / n
  nn _ := by positivity
  total := by
    simp [nsmul_eq_mul]
    have nz : (n : ℝ) ≠ 0 := by positivity
    field_simp

theorem flat_pos (hn : 0 < n) (i : Fin n) : 0 < (flatMass hn).p i := by
  change 0 < 1/(n : ℝ)
  positivity

theorem uniform_below (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    below (flatMass hn) i = i/(n : ℝ) := by
  induction i with
  | zero => simp [below_zero]
  | succ i ih =>
    have h := below_step (flatMass hn) ⟨i,hi⟩
    change below (flatMass hn) (i+1) - below (flatMass hn) i = 1/(n : ℝ) at h
    rw [ih (Nat.le_of_lt hi)] at h
    rw [Nat.cast_add,Nat.cast_one,add_div]
    linarith

theorem uniform_gap (hn : 0 < n) {e : ℝ} (lo : (k : ℝ) ≤ e*n) (hi : e*n < (k : ℝ)+1)
    (a b : Fin n) :
    below (flatMass hn) b.val - below (flatMass hn) a.val ≤ e ↔ b.val ≤ a.val + k := by
  rw [uniform_below hn b.isLt.le,uniform_below hn a.isLt.le,← sub_div,
    div_le_iff₀ (show (0 : ℝ) < n by positivity)]
  constructor
  · intro h
    have lt : (b.val : ℝ) < (a.val : ℝ) + k + 1 := by linarith
    have lt' : b.val < a.val + k + 1 := by exact_mod_cast lt
    omega
  · intro h
    have le : (b.val : ℝ) ≤ a.val + (k : ℝ) := by exact_mod_cast h
    linarith

theorem uniform_budget (hn : 0 < n) (m : ℕ) {e : ℝ}
    (lo : (k : ℝ) ≤ e*n) (hi : e*n < (k : ℝ)+1) :
    (∃ F : Channel (Fin n) (Fin m), TierPrice (flatMass hn) (flat_pos hn) F e) ↔
      n ≤ m * (k+1) := by
  rw [memory_windows]
  constructor
  · rintro ⟨t,h⟩
    unfold Hits at h
    choose f le short using h
    have upper (r : Fin n) := (uniform_gap hn lo hi r (t (f r))).mp (short r)
    let idx := fun r : Fin n => (f r, (⟨(t (f r)).val-r.val,by have := upper r; omega⟩ : Fin (k+1)))
    have inj : Function.Injective idx := by
      intro r s eq
      have same : f r = f s := congrArg Prod.fst eq
      have diff : (t (f r)).val-r.val = (t (f s)).val-s.val :=
        congrArg (fun b => b.2.val) eq
      have hr := le r
      have hs := le s
      rw [same] at diff hr
      omega
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ inj
  intro bound
  let t : Fin m → Fin n := fun i => ⟨min (n-1) (i.val*(k+1)+k),by omega⟩
  refine ⟨t,?_⟩
  intro r
  have pos : 0 < k+1 := Nat.succ_pos _
  let i : Fin m := ⟨r.val / (k+1),(Nat.div_lt_iff_lt_mul pos).mpr (r.isLt.trans_le bound)⟩
  have a : i.val * (k+1) ≤ r.val := (Nat.le_div_iff_mul_le pos).mp le_rfl
  have b : r.val ≤ i.val * (k+1) + (k+1) - 1 := (Nat.div_le_iff_le_mul pos).mp le_rfl
  have v : (t i).val = min (n-1) (i.val*(k+1)+k) := rfl
  exact ⟨i,by omega,(uniform_gap hn lo hi _ _).mpr (by omega)⟩

/-- The minimum tolerated normalized excess at m positive labels. -/
theorem flat_price (hn : 0 < n) (hm : 0 < m) (e : ℝ) :
    (∃ F : Channel (Fin n) (Fin m), TierPrice (flatMass hn) (flat_pos hn) F e) ↔
      (↑((n-1)/m : ℕ) : ℝ) / n ≤ e := by
  let d := (n-1)/m
  have positive : 0 < (n : ℝ) := by positivity
  have bound : d*m ≤ n-1 := (Nat.le_div_iff_mul_le hm).mp le_rfl
  constructor
  · rw [memory_windows]
    rintro ⟨t,h⟩
    unfold Hits at h
    choose f le short using h
    by_contra! low
    let a : Fin (m+1) → Fin n := fun i =>
      ⟨d*i.val, (Nat.le_sub_one_iff_lt hn).mp
        ((Nat.mul_le_mul_left _ (show i.val ≤ m by omega)).trans bound)⟩
    have sep (i j : Fin (m+1)) (lt : i < j) : f (a i) ≠ f (a j) := by
      intro eq
      have hh := le (a j)
      rw [← eq] at hh
      have gap := (sub_le_sub_right (below_mono (flatMass hn) hh)
        (below (flatMass hn) (a i).val)).trans (short (a i))
      rw [uniform_below hn (a j).isLt.le,uniform_below hn (a i).isLt.le,← sub_div] at gap
      apply not_le.mpr low
      apply le_trans _ gap
      apply div_le_div_of_nonneg_right _ positive.le
      rw [le_sub_iff_add_le]
      have g : d + (a i).val ≤ (a j).val := by
        change d + d*i.val ≤ d*j.val
        rw [Nat.add_comm,← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ lt
      exact_mod_cast g
    have inj : Function.Injective (fun i => f (a i)) := by
      intro i j eq
      rcases lt_trichotomy i j with lt|same|gt
      · exact False.elim (sep i j lt eq)
      · exact same
      · exact False.elim (sep j i gt eq.symm)
    have z := Fintype.card_le_of_injective _ inj
    simp at z
  intro h
  have room : n ≤ m*(d+1) := by
    have k : n-1 < (d+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self d)
    rw [Nat.mul_comm]
    omega
  have eq := div_mul_cancel₀ (d : ℝ) positive.ne'
  obtain ⟨F,hF⟩ := (uniform_budget hn m (k := d) (e := (d : ℝ)/n)
    eq.ge (by linarith)).mpr room
  obtain ⟨t,ht⟩ := max_label F ⟨0,hn⟩
  refine ⟨F,(tier_formula _ _ F t ht _).mpr ?_⟩
  exact fun j => ((tier_formula _ _ F t ht _).mp hF j).trans h

end Seam

#print axioms Seam.flat_pos
#print axioms Seam.uniform_below
#print axioms Seam.uniform_gap
#print axioms Seam.uniform_budget
#print axioms Seam.flat_price
