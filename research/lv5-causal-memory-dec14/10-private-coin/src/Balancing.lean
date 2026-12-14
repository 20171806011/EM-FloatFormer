import Ports
import Mathlib.Algebra.Group.Fin.Basic

/-! From a mean-distortion block code to a worst-input, worst-address
code via one charged mask and one charged cyclic rotation. Also a
smaller private seed when a coset table has balanced columns. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {n b : ℕ} {J S : Type}

abbrev Wheel (n : ℕ) := Fin (n+1) × Block n

def shiftMask (v : Block n) (s : Wheel n) : Block n :=
  fun k => v (k-s.1) ^^ s.2 k

def wheel (v : Block n) (i : Fin (n+1)) : Wheel n ≃ Wheel n where
  toFun s := (i+s.1,shiftMask v s)
  invFun s := (s.1-i,fun k => v (k-(s.1-i)) ^^ s.2 k)
  left_inv s := by
    simp only [shiftMask,add_sub_cancel_left]
    ext k
    all_goals simp
  right_inv s := by
    simp only [add_sub_cancel]
    apply Prod.ext
    · simp
    funext k
    simp [shiftMask]

def symCode (enc : Block n → J) (dec : J → Block n) : Code (n+1) (Wheel n) J where
  enc s v := enc (shiftMask v s)
  dec s j i := dec j (i+s.1) ^^ s.2 (i+s.1)

def uniform [Fintype S] (_ : S) : ℝ := 1 / Fintype.card S

theorem uniform_sum [Fintype S] [Nonempty S] :
    ∑ s : S, uniform s = 1 := by
  simp only [uniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α:=S)).ne')

theorem sym_dist (enc : Block n → J) (dec : J → Block n) (v : Block n)
    (i : Fin (n+1)) :
    (∑ s : Wheel n, miss (v i) ((symCode enc dec).dec s ((symCode enc dec).enc s v) i))
      = ∑ w : Block n, dist w (dec (enc w)) := by
  calc
    _ = ∑ s : Wheel n, miss (s.2 s.1) (dec (enc s.2) s.1) := by
      apply Fintype.sum_equiv (wheel v i)
      intro s
      change miss (v i) (dec (enc (shiftMask v s)) (i+s.1) ^^ s.2 (i+s.1))
        = miss (shiftMask v s (i+s.1)) (dec (enc (shiftMask v s)) (i+s.1))
      have h : shiftMask v s (i+s.1) = (v i ^^ s.2 (i+s.1)) := by simp [shiftMask]
      rw [h,miss,miss]
      have aux (a b c : Bool) : a = (b ^^ c) ↔ (a ^^ c) = b := by
        cases a <;> cases b <;> cases c <;> decide
      simp only [aux]
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_comm]; rfl

theorem sym_ok (enc : Block n → J) (dec : J → Block n) (p : ℝ)
    (mean : (∑ w : Block n, dist w (dec (enc w))) ≤ (Fintype.card (Wheel n) : ℝ)*p)
    (v : Block n) (i : Fin (n+1)) :
    (∑ s : Wheel n, uniform s * miss (v i)
      ((symCode enc dec).dec s ((symCode enc dec).enc s v) i)) ≤ p := by
  simp only [uniform, ← Finset.mul_sum, sym_dist]
  have hc : 0 < (Fintype.card (Wheel n) : ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 1/(Fintype.card (Wheel n) : ℝ))).trans
  rw [←mul_assoc,div_mul_cancel₀ _ hc.ne',one_mul]

theorem syndrome_ok [Fintype S] (C : Code b S J) (err : S → Digits b)
    (perm : Digits b → S ≃ S)
    (identity : ∀ v s i, ((C.dec s (C.enc s v) i) ^^ v i) = err (perm v s) i)
    (p : ℝ) (balanced : ∀ i, ∑ s, uniform s * miss false (err s i) ≤ p)
    (v : Digits b) (i : Fin b) :
    (∑ s, uniform s * miss (v i) (C.dec s (C.enc s v) i)) ≤ p := by
  apply le_trans _ (balanced i)
  apply le_of_eq
  apply Fintype.sum_equiv (perm v)
  intro s
  rw [←identity]
  unfold uniform
  cases C.dec s (C.enc s v) i <;> cases v i <;> rfl

theorem explicit_gate {N : ℕ} (hN : 89 ≤ N) (q : ℝ) (hn : (2*q)^N = 2) :
    scale*q*(254/1024) < 3/1024 := by
  have h : ((127:ℝ)/128)^N < 1/2 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 127/128)
       (by norm_num) hN).trans_lt (by norm_num)
  have hlt : (2*q*(127/128))^N < 1 := by
    rw [mul_pow,hn]
    linarith only [h]
  have hh : 2*q*(127/128) < 1 := by
    by_contra! he
    exact hlt.not_ge (one_le_pow₀ he)
  unfold scale
  linarith only [hh]

end Coins
end Twin
