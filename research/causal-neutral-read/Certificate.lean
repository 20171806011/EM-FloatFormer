import Allocation

noncomputable section
namespace Gate

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] (G : Game I A)

def block (r : Bool) (a : A) := if ∃ i, G.key r i=a then 0 else U G

def testQuote : Quote A where
  start := 0
  price := block G
  first := le_rfl
  fee := by
    intro r a
    unfold block
    split
    · exact le_rfl
    exact (positive G).le

theorem test_values (i : I) (r : Bool) : V G (testQuote G) i r=U G := by
  have b := cheap G (testQuote G) i r (G.key r i) ((G.exclusive r i i).mpr rfl)
  have u : (testQuote G).price r (G.key r i)=0 :=
    ite_eq_left (show ∃ j, G.key r j=G.key r i from ⟨i,rfl⟩)
  rw [u] at b
  apply le_antisymm (V_bounds G (testQuote G) i r).2
  unfold V
  exact le_max_of_le_right (by linarith)

theorem test_full (i : I) : W G (testQuote G) i=U G := by
  rw [W,test_values,test_values,show (testQuote G).start=0 from rfl,
    show (U G+U G)/2-0=U G by ring,max_eq_right (positive G).le]

omit [Fintype A] [DecidableEq A] in
theorem singleton_signal (r : Bool) (j : I) : ∑ i, level G r (G.key r j) i=G.u := by
  classical
  simp only [level,G.exclusive]
  simp

omit [Fintype A] in
theorem branch_sum (n : 0 < (Fintype.card I:ℝ)) (r : Bool) (b : Arm A) :
    ∑ i, branch G (testQuote G) i r b ≤ U G/Fintype.card I := by
  have z := div_nonneg (positive G).le n.le
  cases b with
  | stop d =>
    apply le_trans _ z
    exact Finset.sum_nonpos fun _ _ => neg_nonpos.mpr (sq_nonneg d)
  | use a x y =>
    by_cases h : ∃ i, G.key r i=a
    · have p : (testQuote G).price r a=0 := ite_eq_left h
      obtain ⟨j,rfl⟩ := h
      simp only [branch,p,sub_zero,forecast,Finset.sum_sub_distrib,← Finset.sum_mul,
        singleton_signal,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have q := mul_le_mul_of_nonneg_left (best_forecast (G.u/Fintype.card I) x y) n.le
      rw [forecast] at q
      field_simp at q ⊢
      unfold U
      linarith only [q]
    have p : (testQuote G).price r a=U G := ite_eq_right h
    apply le_trans _ z
    apply Finset.sum_nonpos
    intro i _
    rw [branch,p,level,sub_nonpos]
    split
    · exact best_forecast _ _ _
    exact (best_forecast _ _ _).trans (by simpa using (positive G).le)

omit [Fintype A] in
theorem plan_sum (n : 0 < (Fintype.card I:ℝ)) (p : Plan A) :
    ∑ i, net G (testQuote G) i p ≤ U G/Fintype.card I := by
  cases p with
  | stop d =>
    exact (Finset.sum_nonpos fun _ _ => neg_nonpos.mpr (sq_nonneg d)).trans
      (div_nonneg (positive G).le n.le)
  | buy f =>
    simp only [net,show (testQuote G).start=0 from rfl,sub_zero,div_eq_mul_inv,
      ← Finset.sum_mul,Finset.sum_add_distrib]
    have x := branch_sum G n true (f true)
    have y := branch_sum G n false (f false)
    rw [div_eq_mul_inv] at x y
    linarith

omit [Fintype A] in
theorem mixed_sum (n : 0 < (Fintype.card I:ℝ)) (L : Lottery A) :
    ∑ i, expected G (testQuote G) L i ≤ U G/Fintype.card I := by
  unfold expected
  rw [Finset.sum_comm]
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (plan_sum G n (L.p j)) (L.nonneg j))
  rw [← Finset.sum_mul,L.total,one_mul] at b
  simpa only [Finset.mul_sum] using b

theorem random_lower (n : 0 < (Fintype.card I:ℝ)) {ε : ℝ} (h : mixed G ε) :
    U G*(1-1/(Fintype.card I:ℝ)^2) ≤ ε := by
  obtain ⟨L,v⟩ := h (testQuote G)
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => v i)
  simp only [test_full,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  have e : (Fintype.card I:ℝ)*U G-U G/Fintype.card I ≤ Fintype.card I*ε := by
    linarith only [a,mixed_sum G n L]
  field_simp at e ⊢
  linarith only [e]

theorem mixed_threshold (n : 2 ≤ Fintype.card I) (ε : ℝ) :
    mixed G ε ↔ U G*(1-1/(Fintype.card I:ℝ)^2) ≤ ε := by
  classical
  constructor
  · exact random_lower G (by exact_mod_cast (show 0 < Fintype.card I by omega))
  intro b d
  obtain ⟨L,v⟩ := random_upper G n d
  exact ⟨L,fun i => (v i).trans b⟩

omit [DecidableEq A] in
theorem pure_isolated (e : Fintype.card I=1) : pure G 0 := by
  classical
  obtain ⟨i,d⟩ := Fintype.card_eq_one_iff.mp e
  intro c
  refine ⟨serve G c i 1,?_⟩
  intro j
  rw [d j,informed_equal,sub_self]

end Gate
end

#print axioms Gate.test_values
#print axioms Gate.test_full
#print axioms Gate.singleton_signal
#print axioms Gate.branch_sum
#print axioms Gate.plan_sum
#print axioms Gate.mixed_sum
#print axioms Gate.random_lower
#print axioms Gate.mixed_threshold
#print axioms Gate.pure_isolated
