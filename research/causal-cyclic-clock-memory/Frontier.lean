import Ride
noncomputable section
namespace Marginal

def cyclicFactor (p : ℕ) : ℝ := 6+1024*(p:ℝ)^2 + 2*(16*p)^p

variable (K : Kit)

theorem book_size : (Fintype.card (CardCode K):ℝ) ≤
    6 + 2*span K.p K.r + shortCount K + 2*longCount K := by
  have r0 := K.rp
  have ep := K.ep
  have a := bin_size (by unfold longCount; positivity : 0 ≤ longCount K)
  have b := bin_size (by unfold shortCount; positivity : 0 ≤ shortCount K)
  have c := bin_size (by unfold span; positivity : 0 ≤ span K.p K.r)
  simp only [CardCode,LaneBin,Fintype.card_sum,Nat.cast_add,Fintype.card_unit,Nat.cast_one]
  linarith

theorem book_bound : (Fintype.card (CardCode K):ℝ) ≤
    cyclicFactor K.p * cyclicCost K.P K.p K.η K.δ := by
  have r0 := K.rp
  have e := K.ep
  have d0 := K.tol
  have pp := pos_p K
  have P0 := period_pos K
  let A := (6:ℝ)+1024*(K.p:ℝ)^2
  let B := 2*(16*(K.p:ℝ))^K.p
  let h := 1/K.δ
  let k := K.η^(K.p-1)/K.δ^K.p + 1/(K.P*K.δ^K.p)
  have hh : 1 ≤ h := by unfold h; rw [le_div_iff₀ d0]; linarith [K.small]
  have hv : 2*span K.p K.r = 1024*(K.p:ℝ)^2*h := by
    unfold span h
    rw [K.value]
    field_simp
    norm_num
  have k0 : 0 ≤ k := by unfold k; positivity
  have eq : shortCount K + 2*longCount K = B*k := by
    unfold shortCount longCount B k
    rw [K.value,mul_pow (16*(K.p:ℝ)) K.r]
    have z : 0 < (16*(K.p:ℝ))^K.p := by positivity
    field_simp
  have w : 6 + 2*span K.p K.r ≤ A*h := by unfold A; linarith
  have f : cyclicFactor K.p=A+B := rfl
  have g : cyclicCost K.P K.p K.η K.δ=h+k := by unfold h k cyclicCost; ring
  rw [f,g]
  linarith [book_size K,mul_nonneg (show 0 ≤ A by unfold A; positivity) k0,
    mul_nonneg (show 0 ≤ B by unfold B; positivity) (zero_le_one.trans hh)]

/-- End-to-end finite width, all four writes, stop on every word. The
    phase is visible but nothing else is retained outside the names. -/
theorem cyclic_realization {P p : ℕ} {η δ : ℝ} (h : 0 < P) (a : 2 ≤ p)
    (e : 0 ≤ η) (z : η ≤ 1) (hd : 0 < δ) (dd : δ < 1) :
    ∃ M : Type, ∃ inst : Fintype M, ∃ c : RingTest P M p η δ, twoPost c.toRingMachine ∧
      (@Fintype.card M inst:ℝ) ≤ cyclicFactor p * cyclicCost P p η δ := by
  obtain ⟨K,rfl,rfl,rfl,rfl⟩ := kit_exists h a e z hd dd
  obtain ⟨c,v⟩ := realize K
  exact ⟨CardCode K,inferInstance,c,v,book_bound K⟩

end Marginal
#print axioms Marginal.book_size
#print axioms Marginal.book_bound
#print axioms Marginal.cyclic_realization
