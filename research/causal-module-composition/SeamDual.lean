import SeamLinear

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I X R M D : Type} [Fintype I] [Fintype X] [Fintype R] [Fintype M]

def shadow (A : Kernel I (X × R) D) (F : Channel R M)
    (c : I → X × R → ℝ) (m : M) (s : R) :=
  ∑ i, ∑ x, c i (x,s) * grouped A F i x m

def dualValue (A : Kernel I (X × R) D) (a : M → ℝ) (b : I → X × R → ℝ) :=
  (∑ m, a m) + ∑ i, ∑ z, b i z * A.p i z

def Certificate (A : Kernel I (X × R) D) (F : Channel R M) (a : M → ℝ)
    (b c : I → X × R → ℝ) (w : I → ℝ) : Prop :=
  (∀ m, 0 ≤ a m) ∧ (∀ i z, 0 ≤ b i z ∧ 0 ≤ c i z) ∧ (∀ i, 0 ≤ w i) ∧
  1 ≤ ∑ i, w i ∧ (∀ i z, w i ≤ b i z + c i z) ∧
  ∀ m s, Eligible A F m s → shadow A F c m s ≤ a m

theorem swap_blocks (f : I → X → R → M → ℝ) :
    (∑ i, ∑ x, ∑ s, ∑ m, f i x s m) = ∑ m, ∑ s, ∑ i, ∑ x, f i x s m := by
  have h : (∑ i, ∑ x, ∑ s, ∑ m, f i x s m) =
      ∑ u : I × X, ∑ v : R × M, f u.1 u.2 v.1 v.2 := by
    simp [Fintype.sum_prod_type]
  rw [h,sum_comm,Fintype.sum_prod_type,sum_comm]
  simp [Fintype.sum_prod_type]

theorem delivered_payment (A : Kernel I (X × R) D) (F : Channel R M)
    (c : I → X × R → ℝ) (g : M → R → ℝ) :
    (∑ i, ∑ z, c i z * delivered A F g i z) =
      ∑ m, ∑ s, shadow A F c m s * g m s := by
  simp only [Fintype.sum_prod_type,delivered,shadow,mul_sum,sum_mul,mul_assoc]
  exact swap_blocks fun i x s m => c i (x,s) * (grouped A F i x m * g m s)

theorem weak_dual {A : Kernel I (X × R) D} {F : Channel R M} {hit : ℝ}
    {a : M → ℝ} {b c : I → X × R → ℝ} {w : I → ℝ}
    (left : LP A F hit) (right : Certificate A F a b c w) :
    hit ≤ dualValue A a b := by
  obtain ⟨g,y,hg,hs,hy,hr⟩ := left
  obtain ⟨ha,hbc,hw,hn,hq,hc⟩ := right
  unfold dualValue
  by_cases pos : 0 ≤ hit
  · calc
      hit ≤ ∑ i, w i * hit := by
        rw [← sum_mul]
        simpa using mul_le_mul_of_nonneg_right hn pos
      _ ≤ ∑ i, ∑ z, w i * y i z := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hr i) (hw i)
      _ ≤ ∑ i, ∑ z, (c i z * delivered A F g i z + b i z * A.p i z) := by
        refine sum_le_sum fun i _ => sum_le_sum fun z _ => ?_
        obtain ⟨ny,ya,yd⟩ := hy i z
        apply le_trans (mul_le_mul_of_nonneg_right (hq i z) ny)
        rw [add_mul,add_comm]
        exact add_le_add (mul_le_mul_of_nonneg_left yd (hbc i z).2)
          (mul_le_mul_of_nonneg_left ya (hbc i z).1)
      _ ≤ _ := by
        simp only [sum_add_distrib,delivered_payment]
        refine add_le_add (sum_le_sum fun m _ => ?_) le_rfl
        calc
          _ ≤ ∑ s, a m * g m s := by
            refine sum_le_sum fun s _ => ?_
            rcases (hg m s).1.eq_or_lt with z|p
            · rw [← z,mul_zero,mul_zero]
            · exact mul_le_mul_of_nonneg_right (hc m s ((hg m s).2 p)) p.le
          _ ≤ a m := by
            rw [← mul_sum]
            simpa using mul_le_mul_of_nonneg_left (hs m) (ha m)
  · exact le_trans (le_of_not_ge pos) (add_nonneg (sum_nonneg fun m _ => ha m)
      (sum_nonneg fun i _ => sum_nonneg fun z _ => mul_nonneg (hbc i z).1 (A.nn i z)))

/-- Simultaneous primal and dual witnesses fix the threshold for every continuation.
This direction uses weak duality alone. -/
theorem certified_price {A : Kernel I (X × R) D} {F : Channel R M}
    {a : M → ℝ} {b c : I → X × R → ℝ} {w : I → ℝ} {e : ℝ}
    (ok : ∀ i, A.ok i) (has : Serviceable A F) (left : LP A F (1-e))
    (right : Certificate A F a b c w) (tight : dualValue A a b = 1-e) (t : ℝ) :
    ContextMargin (freeGate X R D) (decoded A F Set.univ) {A} t ↔ e ≤ t := by
  rw [contextual_lp A ok]
  constructor
  · rintro ⟨_,h⟩
    linarith [weak_dual h right]
  · intro h
    obtain ⟨g,y,hg,hs,hy,hr⟩ := left
    exact ⟨has,g,y,hg,hs,hy,fun i => le_trans (sub_le_sub_left h 1) (hr i)⟩

end Seam

#print axioms Seam.swap_blocks
#print axioms Seam.delivered_payment
#print axioms Seam.weak_dual
#print axioms Seam.certified_price
