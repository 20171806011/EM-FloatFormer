import Matching
noncomputable section
namespace Gate

variable {H : Type} [Fintype H] [DecidableEq H] (S : Finset H)
variable (u : ℝ) (a : 0 < u) (b : u < 1/2)
variable {K : ℕ}

theorem switched_threshold (s : S.Nonempty) (k : 0 < K) :
    ((∃ d, d < u^2 ∧ uniformOK (switched S u a b) K d) ↔ S.card ≤ 2*K) ∧
    ((∃ d, d < u^2 ∧ limited (switched S u a b) K d) ↔ S.card ≤ 2*K) := by
  have : Nonempty (↥S) := ⟨⟨s.choose,s.choose_spec⟩⟩
  have h : Fintype.card (↥S) = S.card := by simp
  rw [← h]
  exact ticket_threshold (switched S u a b) k

theorem bit_price (s : 2 ≤ S.card) (r : ℕ) (m : S.card ≤ 2*2^r) :
    let G := switched S u a b
    let K := 2^r
    (∀ ε, uniformOK G K ε → cost u S.card + u^2*(chunk K)^2/3600 ≤ ε)
    ∧ uniformOK G K (cost u S.card + 16*u^2*(chunk K)^2)
    ∧ ¬uniformOK G K (cost u S.card) := by
  have h : Fintype.card (↥S) = S.card := by simp
  have : Nonempty (↥S) := Fintype.card_pos_iff.mp (by omega)
  have t : 2 ≤ Fintype.card (↥S) := by omega
  have d := uniform_sandwich (switched S u a b) t (K:=2^r) (by omega)
  have f := no_finite_uniform (switched S u a b) (K:=2^r) (by positivity) t
  rw [h,div_pow,one_pow] at d f
  dsimp only [cost]
  rw [show U (switched S u a b)=u^2 from rfl] at d f
  refine ⟨?_,?_,f⟩
  · intro ε p
    linarith only [d.1 ε p]
  convert d.2 using 1
  ring

theorem finite_menu_of_seeds {Ω J : Type} [Fintype Ω] [Fintype J] [DecidableEq Ω]
    (s : 2 ≤ S.card) (w : J → Ω → ℝ)
    (p : ∀ j k, 0 ≤ w j k) (z : ∀ j,∑ k, w j k = 1) :
    ¬ catalog (switched S u a b) w (cost u S.card) := by
  have h : Fintype.card (↥S) = S.card := by simp
  have : Nonempty (↥S) := Fintype.card_pos_iff.mp (by omega)
  have t : 2 ≤ Fintype.card (↥S) := by omega
  obtain ⟨x,y,v⟩ := catalog_gap (switched S u a b) t w p z
  intro e
  have d := v _ e
  rw [h,div_pow,one_pow,show U (switched S u a b)=u^2 from rfl,cost] at d
  linarith only [d,mul_pos (sq_pos_of_pos a) (sq_pos_of_pos y)]

end Gate
end

#print axioms Gate.switched_threshold
#print axioms Gate.bit_price
#print axioms Gate.finite_menu_of_seeds
