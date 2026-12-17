import Majority

/-! Even a cost-free clock and an input-independent correlated tape do
not defeat the preview-stopping attack. A fixed tape and r independently
chosen words admit at most m^r all-correct tuples, one per state tuple. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {n r : ℕ} {M S : Type} [Fintype S] [Fintype M]
abbrev Batch (n r : ℕ) := Fin r → Block n

def menu (F : Fin r → M → Block n) : Finset (Batch n r) :=
  Finset.univ.image (fun u : Fin r → M => fun i => F i (u i))

theorem menu_le (F : Fin r → M → Block n) :
    (menu F).card ≤ (Fintype.card M)^r := by
  unfold menu
  apply Finset.card_image_le.trans
  simp

theorem menu_complete (F : Fin r → M → Block n) (v : Batch n r)
    (h : ∀ i, ∃ m, F i m = v i) : v ∈ menu F := by
  choose f hf using h
  exact Finset.mem_image.mpr ⟨f,Finset.mem_univ f,funext hf⟩

theorem select_batch (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (F : S → Fin r → M → Block n) :
    ∃ v : Batch n r, (∑ s, if v ∈ menu (F s) then p s else 0) ≤
      ((Fintype.card M:ℝ)/(2:ℝ)^(n+1))^r := by
  have rows (s : S) :
      (∑ v : Batch n r, if v ∈ menu (F s) then p s else 0) ≤
      (Fintype.card M:ℝ)^r * p s := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hp s)
    exact_mod_cast menu_le (F s)
  by_contra! h
  have ha := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => h v)
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => rows s)
  rw [Finset.sum_comm] at ha
  rw [←Finset.mul_sum,ht,mul_one] at hb
  have hc : (∑ _v : Batch n r, ((Fintype.card M:ℝ)/(2:ℝ)^(n+1))^r) =
      (Fintype.card M:ℝ)^r := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      show Fintype.card (Batch n r) = (2^(n+1))^r by simp [Batch,Block],
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow]
    exact mul_div_cancel₀ _ (by positivity)
  exact ha.not_ge (hb.trans hc.ge)

theorem public_attack (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1)
    (F : S → Fin r → M → Block n) (loss : S → Batch n r → ℝ)
    (h₀ : ∀ s v, 0 ≤ loss s v) {a : ℝ} (ha : 0 ≤ a)
    (good : ∀ s v, loss s v < a → ∀ i, ∃ m, F s i m = v i) :
    ∃ v : Batch n r, a*(1-((Fintype.card M:ℝ)/(2:ℝ)^(n+1))^r) ≤
      ∑ s, p s * loss s v := by
  obtain ⟨v,hv⟩ := select_batch p hp ht F
  refine ⟨v,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hv 1) ha)
  rw [←ht,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg (hp s) (h₀ s v)
  next h =>
    rw [sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (le_of_not_gt (fun e => h (menu_complete _ _ (good s v e)))) (hp s)

end Coins
end Twin
