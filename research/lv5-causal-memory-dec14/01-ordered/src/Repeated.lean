import Metrics

/-! Integer coordination of identical episode frontiers across already
preserved evidence vectors, without expanding their product size. -/
namespace RepeatedModes

def old : List Bool → ℕ
  | [] => 0
  | b :: as => (if b then 3 else 4) + old as

def k0 (choices : List Bool) := 3*choices.length

def k1 : List Bool → ℕ
  | [] => 0
  | b :: as => (if b then 3 else 2) + k1 as

theorem shape (as : List Bool) :
    old as + as.count true = 4*as.length ∧ k1 as = 2*as.length+as.count true := by
  induction as with
  | nil => simp [old,k1]
  | cons b as ih =>
    cases b <;> simp [old,k1] at * <;> omega

theorem possible (B j : ℕ) (h : j≤B) :
    ∃ w : List Bool, w.length=B ∧ w.count true=j := by
  refine ⟨List.replicate j true ++ List.replicate (B-j) false,?_,?_⟩
  · simp; omega
  · simp [List.count_replicate]

theorem exact_portfolio (B M K₀ K₁ : ℕ) :
    (∃ w : List Bool, w.length=B ∧ old w ≤ M ∧ k0 w ≤ K₀ ∧ k1 w ≤ K₁) ↔
      3*B ≤ M ∧ 3*B ≤ K₀ ∧ 2*B ≤ K₁ ∧ 6*B ≤ M+K₁ := by
  constructor
  · rintro ⟨w,hw,hm,h₀,h₁⟩
    have h := shape w
    have hc := List.count_le_length (a:=true) (l:=w)
    simp only [k0,hw] at h₀
    rw [hw] at h hc
    omega
  rintro ⟨hm,h₀,h₁,hm1⟩
  have hj : 4*B-M≤B := by omega
  obtain ⟨w,hw,hc⟩ := possible B (4*B-M) hj
  have hf := shape w
  rw [hw,hc] at hf
  refine ⟨w,hw,by omega,?_,by omega⟩
  simpa only [k0,hw] using h₀

theorem mixed_allocation_example :
    (∃ w : List Bool, w.length=8 ∧ old w ≤ 28 ∧ k0 w ≤ 24 ∧ k1 w ≤ 20) ∧
      ¬ (8*3≤28 ∧ 8*3≤20) ∧ ¬ (8*4≤28 ∧ 8*2≤20) := by
  rw [exact_portfolio]
  decide

end RepeatedModes
