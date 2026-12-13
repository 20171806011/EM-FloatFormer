import Tapes
noncomputable section
namespace Marginal

variable {M : Type} [Fintype M] {p : ℕ} {δ : ℝ}

def stationaryAtom (C : Machine M) : Private M where
  root := atom C.init
  step i s := atom (C.next 0 s i)
  stop s := C.stop 0 s

omit [Fintype M] in
theorem state_exact {C : Test M p 0 δ} (hp : 0 < p) (w : Word) :
    C.state w = world p w := by
  have h : 0 < age 0 w := zero_lt_one.trans_le (age_one 0 le_rfl w)
  have e : C.state w^p = world p w^p := by
    apply mul_left_cancel₀ h.ne'
    rw [C.law,world,phi_law hp h]
  exact le_antisymm (le_of_pow_le_pow_left₀ hp.ne' (phi_pos _ _).le e.le)
    (le_of_pow_le_pow_left₀ hp.ne' (C.positive _).le e.ge)

def simultaneous (p : ℕ) (δ : ℝ) (D : Private M) :=
  ∃ f : Word → M, D.root = atom (f []) ∧
    (∀ w i, D.step i (f w) = atom (f (i::w))) ∧
    ∀ w, passes D p δ w (f w)

theorem deterministic_all (C : Test M p 0 δ) (hp : 0 < p) (h : privateClock C.toMachine) :
    simultaneous p δ (stationaryAtom C.toMachine) := by
  refine ⟨label C.toMachine,rfl,?_,?_⟩
  · intro w i
    rw [label,h.1]
    rfl
  intro w
  have z := C.success w
  rw [h.2,state_exact hp] at z
  exact z

theorem simultaneous_blocks {D : Private M} (h : simultaneous p δ D) (H n : ℕ) :
    commonPass D p δ H n=1 := by
  obtain ⟨f,init,next,ok⟩ := h
  have core (F : Word → M → ℝ) (hF : ∀ w, F w (f w)=1) (j : ℕ) (w : Word) :
      stretchPass D p δ F j w (f w)=1 := by
    induction j generalizing w with
    | zero => simp [stretchPass,ok,hF]
    | succ j ih =>
      rw [stretchPass]
      split
      · rw [next,at_atom]; exact ih _
      next bad => exact False.elim (bad (ok w))
  have e (d : ℕ) (w : Word) : repeatPass D p δ H d w (f w)=1 := by
    induction d generalizing w with
    | zero => rfl
    | succ d ih =>
      rw [repeatPass,next,at_atom]
      exact core _ ih _ _
  rw [commonPass,init,at_atom]
  exact e n []

/-- No stochastic writes are needed for the stronger quantifier. -/
theorem simultaneous_realization (hp : 2 ≤ p) (hd : 0 < δ) (u : δ < 1) :
    ∃ M : Type, ∃ inst : Fintype M, ∃ D : @Private M inst,
      sameAnswers D ∧ simultaneous p δ D ∧
      (@Fintype.card M inst:ℝ) ≤ 2*cyclicFactor p*(1/δ^p) := by
  obtain ⟨M,inst,C,f,c⟩ := cyclic_realization (by decide : 0 < (1:ℕ)) hp
    (show (0:ℝ) ≤ 0 from le_rfl) zero_le_one hd u
  let D := chargeCycle C
  let _ : Fintype M := inst
  let Z := stationaryAtom D.toMachine
  refine ⟨Fin 1 × M,inferInstance,Z,?_,?_,?_⟩
  · exact fun j => f j.1 j.2
  · exact deterministic_all D (by omega) ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  rw [Fintype.card_prod,Fintype.card_fin,one_mul]
  have d : 1/δ ≤ 1/δ^p :=
    one_div_le_one_div_of_le (by positivity)
      (by simpa using pow_le_pow_of_le_one hd.le u.le (show 1 ≤ p by omega))
  have a : cyclicCost 1 p 0 δ ≤ 2*(1/δ^p) := by
    unfold cyclicCost
    rw [zero_pow (show p-1 ≠ 0 by omega),zero_div,add_zero,Nat.cast_one,one_mul]
    linarith
  exact c.trans (by linarith [mul_le_mul_of_nonneg_left a (by unfold cyclicFactor; positivity : 0 ≤ cyclicFactor p)])

end Marginal
#print axioms Marginal.state_exact
#print axioms Marginal.deterministic_all
#print axioms Marginal.simultaneous_blocks
#print axioms Marginal.simultaneous_realization
