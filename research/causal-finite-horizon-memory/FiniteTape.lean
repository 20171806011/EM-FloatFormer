import Survival
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] {δ τ : ℝ} {p : ℕ} {K : Tuning}

theorem path_lower (C : Private M) (p : ℕ) (δ : ℝ) (V : Word → M → ℝ)
    (nn : ∀ w i, 0 ≤ V w i) (pos : 0 ≤ τ)
    (safe : ∀ w i, V w i < 1 → passes C p δ w i)
    (move : ∀ w i l, V w i < 1 → avg (C.step l i) (V (l::w)) ≤ V w i+τ)
    (a w : Word) (i : M) :
    1-V w i-a.length*τ ≤ testPath C p δ a w i := by
  have nonneg (z w : Word) (i : M) : 0 ≤ testPath C p δ z w i := by
    induction z generalizing w i with
    | nil => rw [testPath]; split <;> norm_num
    | cons l z ih =>
      rw [testPath]; split
      · exact avg_lower _ (ih _)
      exact le_rfl
  induction a generalizing w i with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,sub_zero,testPath]
    split
    · linarith [nn w i]
    next e => linarith [le_of_not_gt fun z => e (safe w i z)]
  | cons l a ih =>
    rw [List.length_cons,Nat.cast_succ]
    rcases lt_or_ge (V w i) 1 with ok|bad
    · rw [testPath,ite_eq_left (safe w i ok)]
      have g := avg_mono (C.step l i) (ih (l::w))
      rw [avg_sub,avg_sub,avg_const,avg_const] at g
      linarith [move w i l ok]
    linarith [nonneg (l::a) w i, mul_nonneg (by positivity : 0 ≤ (a.length:ℝ)) pos]

theorem local_rows (b : Budget K δ) (l : Input) (i : Register K) :
    ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 → hazard K δ i x < 1 →
      avg μ (fun j => hazard K δ j (system K.p 0 l x)) ≤ hazard K δ i x+tick K δ := by
  have neutral : ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 → hazard K δ i x < 1 →
      avg μ (fun j => hazard K δ j (glide K.p 1 x)) ≤ hazard K δ i x+tick K δ := by
    cases i with
    | inl z =>
      obtain ⟨j,h⟩ := paid_young b z
      exact ⟨atom j,fun x u e ok => (at_atom _ _).trans_le (h x u e ok)⟩
    | inr j =>
      obtain ⟨μ,h⟩ := paid_grid b j
      exact ⟨μ,fun x a d _ => (h x a d).trans (le_add_of_nonneg_right (tick_pos b).le)⟩
  cases l with
  | idle => exact neutral
  | more => simpa only [system,add_zero] using neutral
  | lo => exact paid_reload b le_rfl (by norm_num) i
  | hi => exact paid_reload b (by norm_num) le_rfl i

theorem finite_realization (b : Budget K δ) :
    ∃ C : Private (Register K), sameAnswers C ∧
      (Fintype.card (Register K):ℝ) ≤ (69+512*K.p)*countAt K ∧
      ∀ a : Word, 1-(a.length:ℝ)*tick K δ ≤ survival C K.p δ a := by
  obtain ⟨i,clean⟩ := free_anchor b zero_lt_one le_rfl (by norm_num [invAge])
  choose kernel step using local_rows b
  let C : Private (Register K) := {
    root := atom i
    step := kernel
    stop := fun j => atCenter (report K j) }
  let V := fun (w : Word) (i : Register K) => hazard K δ i (world K.p w)
  have x0 (w : Word) : 0 < world K.p w := phi_pos _ _
  have x1 (w : Word) : world K.p w ≤ 1 := phi_cap (dim_pos K) (age_one 0 le_rfl _)
  have d : 0 < δ := K.pos.trans_le b.better
  have s (w : Word) (j : Register K) (small : V w j < 1) : passes C K.p δ w j := by
    have g := good_report b j (x1 w) small
    have u := pow_le_pow_left₀ (abs_nonneg _) g 2
    rw [sq_abs] at u
    obtain ⟨l,h⟩ := report_bounds K j
    have t : excess (C.stop j) (world K.p w) ≤ δ^2 := by
      change excess (atCenter _) _ ≤ _
      rw [center_risk]
      exact (chord_bounds l h (x0 w).le (x1 w)).2.trans u
    rw [← raw_identity] at t
    unfold passes
    linarith
  have m (w : Word) (j : Register K) (l : Input) (small : V w j < 1) :
      avg (C.step l j) (V (l::w)) ≤ V w j+tick K δ := by
    have e : world K.p (l::w) = system K.p 0 l (world K.p w) :=
      physical_rule (dim_pos K) le_rfl w l
    unfold V
    rw [e]
    exact step l j _ (x0 w) (x1 w) small
  refine ⟨C,fun _ => ⟨rfl,rfl,rfl,rfl⟩,register_count K,?_⟩
  intro a
  have h := path_lower C K.p δ V (fun _ j => hazard_nn b j _) (tick_pos b).le s m a [] i
  have root : V [] i = 0 := by
    change hazard K δ i (phi K.p 1) = 0
    rw [phi_one (dim_pos K)]
    exact clean _ (by rw [sub_self,abs_zero]; linarith)
  rw [root,sub_zero] at h
  exact h.trans_eq (at_atom _ _).symm

end Marginal.Horizon
#print axioms Marginal.Horizon.path_lower
#print axioms Marginal.Horizon.local_rows
#print axioms Marginal.Horizon.finite_realization
