import ReferenceGap
noncomputable section
namespace Reference

def Block (M : ℕ) (s : Bool) :=
  ∀ i j : ℤ, 0 ≤ i → i < M → 0 ≤ j → j < M →
    ∃ a : Word, ∀ z, drive z a = ((z.1+i)/M,(orient s z+j)/M)

def Close (x y : XY) (r : ℝ) := |x.1-y.1| ≤ r ∧ |x.2-y.2| ≤ r

theorem drive_cons (x : XY) (a b : Word) : drive x (a++b) = drive (drive x b) a := by
  induction a with
  | nil => rfl
  | cons o a ih => rw [List.cons_append,drive,drive,ih]

theorem unit_block : Block 1 false := by
  intro i j a b c d
  have f : i=0 := by omega
  have g : j=0 := by omega
  exact ⟨[],fun z => by simp [drive,orient,f,g]⟩

theorem peel {M : ℕ} {i : ℤ} (x : 0 ≤ i) (y : i < ↑(2*M:ℕ)) :
    ∃ b : Bool, ∃ j : ℤ, 0 ≤ j ∧ j < M ∧ (i:ℝ)=j+bit b*M := by
  by_cases q : i < M
  · exact ⟨false,i,x,q,by simp [bit]⟩
  exact ⟨true,i-M,by omega,by omega,by simp [bit]⟩

theorem next_block {M : ℕ} {s : Bool} (h : Block M s) (p : 0 < M) : Block (2*M) (!s) := by
  intro i j a b c d
  obtain ⟨x,k,l,t,e⟩ := peel a b
  obtain ⟨y,n,o,v,g⟩ := peel c d
  obtain ⟨w,z⟩ := h k (M-1-n) l t (by omega) (by omega)
  refine ⟨(x,y)::w,?_⟩
  intro u
  have q : orient (!s) u=1-orient s u := by cases s <;> simp [orient]
  rw [drive,z,step,e,g,q]
  push_cast
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem both_blocks (n : ℕ) : Block (4^n) false ∧ Block (2*4^n) true := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨unit_block,next_block unit_block (by decide)⟩
  | succ n ih =>
    have h : Block (4^(n+1)) false := by
      rw [show (4:ℕ)^(n+1)=2*(2*4^n) by ring]
      exact next_block ih.2 (by positivity)
    exact ⟨h,next_block h (by positivity)⟩

theorem large_power (n : ℕ) : n+1 ≤ 4^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem fine_digit {M : ℕ} (h : 0 < M) {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) :
    ∃ i : ℤ, 0 ≤ i ∧ i < M ∧ |(1/2+(i:ℝ))/M-x| ≤ 1/(M:ℝ) := by
  have m : (0:ℝ) < M := by exact_mod_cast h
  let k := ⌊x*M⌋
  have l : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg a m.le)
  have t : (k:ℝ) ≤ x*M := Int.floor_le _
  have u : x*M < k+1 := Int.lt_floor_add_one _
  have s : x*M ≤ M := by linarith [mul_le_mul_of_nonneg_right b m.le]
  let i := min k ((M:ℤ)-1)
  have ij : 0 ≤ i ∧ i < M := by unfold i; omega
  have r : (i:ℝ) ≤ x*M := (show (i:ℝ) ≤ k by exact_mod_cast min_le_left _ _).trans t
  have p : x*M ≤ i+1 := by
    unfold i; rw [Int.cast_min]; rw [min_def]; split
    · exact u.le
    push_cast; linarith
  refine ⟨i,ij.1,ij.2,?_⟩
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem dense {x y r : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) (hr : 0 < r) :
    ∃ w : Word, Close (state w) (x,y) r := by
  obtain ⟨n,e⟩ := exists_nat_gt (1/r)
  have m : 0 < (4:ℕ)^n := by positivity
  obtain ⟨i,ip,iu,ix⟩ := fine_digit m a b
  obtain ⟨j,jp,ju,jy⟩ := fine_digit m c d
  obtain ⟨w,h⟩ := (both_blocks n).1 i j ip iu jp ju
  have h0 : (0:ℝ) < ↑((4:ℕ)^n) := by positivity
  have r0 : 1/((↑((4:ℕ)^n)):ℝ) ≤ r := by
    have k : (n:ℝ) ≤ ↑((4:ℕ)^n) := by exact_mod_cast (show n ≤ (4:ℕ)^n by have := large_power n; omega)
    rw [div_le_iff₀ h0]
    rw [div_lt_iff₀ hr] at e
    linarith [mul_le_mul_of_nonneg_right k hr.le]
  refine ⟨w,?_⟩
  rw [state,h]
  exact ⟨ix.trans r0,jy.trans r0⟩

end Reference

#print axioms Reference.drive_cons
#print axioms Reference.unit_block
#print axioms Reference.peel
#print axioms Reference.next_block
#print axioms Reference.both_blocks
#print axioms Reference.large_power
#print axioms Reference.fine_digit
#print axioms Reference.dense
