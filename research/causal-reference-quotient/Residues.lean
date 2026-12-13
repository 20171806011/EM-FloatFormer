import Writer
noncomputable section
namespace Reference

variable {w : ℝ} {K M : ℕ}

def whole (w : ℝ) (k : ℕ) := ⌊w*k⌋
def frac (w : ℝ) (k : ℕ) := w*k-whole w k
def cut (w : ℝ) (k l : ℕ) := 1/3-(frac w k-frac w l)
def target (w : ℝ) (k l : ℕ) (r : Bool) :=
  if r then 1-cut w k l else cut w k l
def coordinate (w : ℝ) (r : Bool) (z : XY) := linear w r r z

theorem frac_range (w : ℝ) (k : ℕ) : 0 ≤ frac w k ∧ frac w k < 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le _),sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

theorem digit_bounds (h : Cal w) {k : ℕ} (l : k < K) :
    0 ≤ whole w k ∧ whole w k ≤ k ∧ (k:ℤ) < K := by
  have p : 0 ≤ w := by linarith [h.1]
  have a : (whole w k:ℝ) ≤ k := (Int.floor_le _).trans (mul_le_of_le_one_left (by positivity) h.2)
  exact ⟨Int.floor_nonneg.mpr (by positivity),by exact_mod_cast a,by exact_mod_cast l⟩

theorem thirds (n : ℕ) : ∃ b : ℕ, 4^n=3*b+1 := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨4*b+1,by rw [pow_succ,h]; ring⟩

theorem power_scale (h : 0 < K) :
    ∃ n b : ℕ, 4^n=3*b+1 ∧ K ≤ b ∧ 4^n ≤ 16*K := by
  have ex : ∃ n : ℕ, 4*K ≤ 4^n :=
    ⟨4*K,by have := large_power (4*K); omega⟩
  let n := Nat.find ex
  have lo : 4*K ≤ 4^n := Nat.find_spec ex
  obtain ⟨b,e⟩ := thirds n
  refine ⟨n,b,e,by omega,?_⟩
  have p : 0 < n := by
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t,pow_zero] at lo
    omega
  have x : ¬ 4*K ≤ 4^(n-1) := Nat.find_min ex (show n-1 < n by omega)
  rw [show 4^n = 4^(n-1)*4 by rw [← pow_succ,Nat.sub_add_cancel p]]
  omega

/-- Each residue gives two perpendicular labelled tests. The time of the
    suffix is logarithmic in K; the writer is not told it. -/
theorem realized_cut (h : Cal w) (k l : Fin K) (r : Bool) :
    ∃ v : Word, ∃ D : ℝ, 0 < D ∧ D ≤ 32*K ∧ ∀ z : XY,
      D*(readAt w (drive z v) r-1/3) =
      coordinate w r z - target w k.val l.val r := by
  obtain ⟨n,b,e,q,u⟩ := power_scale (show 0 < K by have := k.isLt; omega)
  obtain ⟨f,j,z⟩ := digit_bounds h k.isLt
  obtain ⟨g,t,p⟩ := digit_bounds h l.isLt
  have er : (4:ℝ)^n = 3*b+1 := by exact_mod_cast e
  have top : (4:ℝ)^n ≤ 16*K := by exact_mod_cast u
  cases r
  · obtain ⟨v,d⟩ := (both_blocks n).1
      ((b:ℤ)+k.val-whole w k.val-l.val+whole w l.val)
      ((b:ℤ)-whole w k.val+whole w l.val)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨v,4^n,by positivity,by linarith [show (0:ℝ) ≤ K by positivity],?_⟩
    intro y
    rw [d]
    simp only [readAt,coordinate,linear,orient,coord,target,cut,frac,Bool.false_eq_true,ite_false]
    push_cast
    field_simp
    linear_combination -er
  obtain ⟨v,d⟩ := (both_blocks n).2
    (2*(b:ℤ)+whole w k.val-whole w l.val)
    (2*(b:ℤ)-k.val+whole w k.val+l.val-whole w l.val)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨v,2*4^n,by positivity,by linarith,?_⟩
  intro y
  rw [d]
  simp only [readAt,coordinate,linear,orient,coord,target,cut,frac,Bool.false_eq_true,ite_false,ite_true]
  push_cast
  field_simp
  linear_combination -2*er

end Reference

#print axioms Reference.frac_range
#print axioms Reference.digit_bounds
#print axioms Reference.thirds
#print axioms Reference.power_scale
#print axioms Reference.realized_cut
