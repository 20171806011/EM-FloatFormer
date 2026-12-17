import Balancing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Binomial volume and elementary finite construction sufficient for
the leading-order theorem. The sharper mean-distortion upper estimate
is given separately as a written argument. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {n m : ℕ}

def picks (n : ℕ) : Block n ≃ Finset (Fin (n+1)) where
  toFun v := Finset.univ.filter (fun i => v i = true)
  invFun s i := decide (i ∈ s)
  left_inv v := by funext i; simp
  right_inv s := by ext; simp

def weight (n : ℕ) (g : ℝ → ℝ) :=
  ∑ j ∈ Finset.range (n+1+1), ((n+1).choose j : ℝ)*g j

theorem shells (v : Block n) (g : ℝ → ℝ) :
    (∑ w, g (dist w v)) = weight n g := by
  calc
    _ = ∑ s : Finset (Fin (n+1)), g s.card := by
      apply Fintype.sum_equiv ((flip v).trans (picks n))
      intro w
      apply congrArg g
      simp only [Equiv.trans_apply,picks,Equiv.coe_fn_mk,Finset.card_filter,
        Nat.cast_sum,dist]
      apply Finset.sum_congr rfl
      intro j _
      change miss (w j) (v j) = ((if (w j ^^ v j) = true then 1 else 0 : ℕ) : ℝ)
      cases w j <;> cases v j <;> norm_num [miss]
    _ = _ := by
      have h := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin (n+1))))
        (fun k => g k)
      simpa [weight] using h

theorem vol_formula (n : ℕ) (a : ℝ) :
    vol n a = ∑ j ∈ Finset.range (n+1+1), ((n+1).choose j : ℝ) * max (a-j) 0 :=
  shells (n:=n) (fun _ => false) (fun y => max (a-y) 0)

def far (r : ℝ) (v w : Block n) : ℝ := if r < dist w v then 1 else 0

def outside (n : ℕ) (r : ℝ) := weight n (fun y => if r < y then 1 else 0)

theorem far_sum (v : Block n) (r : ℝ) : (∑ w, far r v w) = outside n r :=
  shells v (fun y => if r < y then 1 else 0)

theorem uncovered (v : Block n) (m : ℕ) (r : ℝ) :
    (∑ dec : Fin m → Block n, ∏ i, far r v (dec i)) = outside n r ^ m := by
  rw [←far_sum v]
  simpa using (Finset.sum_pow' Finset.univ (far r v) m).symm

theorem dist_comm (v w : Block n) : dist v w = dist w v := by
  apply Finset.sum_congr rfl
  intro i _
  cases v i <;> cases w i <;> rfl

theorem cover (r : ℝ) (h : (2:ℝ)^(n+1)*outside n r ^ m < ((2:ℝ)^(n+1))^m) :
    ∃ (dec : Fin m → Block n) (enc : Block n → Fin m), ∀ v, dist v (dec (enc v)) ≤ r := by
  have hb : ∃ dec : Fin m → Block n, ∀ v, ∃ j, dist (dec j) v ≤ r := by
    by_contra! hn
    have each (dec : Fin m → Block n) :
        1 ≤ ∑ v : Block n, ∏ i, far r v (dec i) := by
      obtain ⟨w,hw⟩ := hn dec
      have one : (∏ i, far r w (dec i)) = 1 := by simp [far,hw]
      apply one.symm.trans_le
      apply Finset.single_le_sum (f:=fun v => ∏ i, far r v (dec i)) _ (Finset.mem_univ w)
      intro _ _
      apply Finset.prod_nonneg
      intro _ _
      unfold far
      split <;> norm_num
    have bad := Finset.sum_le_sum (s:=Finset.univ) (fun dec _ => each dec)
    rw [Finset.sum_comm] at bad
    simp only [uncovered,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      show Fintype.card (Block n) = 2^(n+1) by simp [Block], Nat.cast_ofNat] at bad
    exact h.not_ge bad
  obtain ⟨dec,hdec⟩ := hb
  choose enc he using hdec
  exact ⟨dec,enc,fun v => (dist_comm _ _).trans_le (he v)⟩

theorem static (r p : ℝ) (hr : r ≤ (n+1:ℝ)*p)
    (h : (2:ℝ)^(n+1)*outside n r ^ m < ((2:ℝ)^(n+1))^m) :
    ∃ C : Code (n+1) (Wheel n) (Fin m), ∀ (v : Block n) i,
      (∑ s, uniform s * miss (v i) (C.dec s (C.enc s v) i)) ≤ p := by
  obtain ⟨dec,enc,he⟩ := cover r h
  refine ⟨symCode enc dec,sym_ok enc dec p ?_⟩
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => (he v).trans hr)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  simp only [Wheel,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linarith only [hs]

end Coins
end Twin
