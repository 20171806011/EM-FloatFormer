import Strict
noncomputable section
namespace Gate
variable {I A : Type} [Fintype I] [Nonempty I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (G : Game I A) {K : ℕ} {ε : ℝ}

omit [Fintype A] [DecidableEq I] in
theorem outside_key (p : Plan A) (i : I) (h : ∀ r, label G p r ≠ i) :
    net G (testQuote G) i p ≤ 0 := by
  cases p with
  | stop x => exact neg_nonpos.mpr (sq_nonneg _)
  | buy f =>
    have b (r : Bool) : branch G (testQuote G) i r (f r) ≤ 0 := by
      have m := h r
      rw [label] at m
      cases z : f r with
      | stop x => exact neg_nonpos.mpr (sq_nonneg _)
      | use a x y =>
        rw [z] at m
        by_cases e : ∃ j, G.key r j=a
        · obtain ⟨j,rfl⟩ := e
          have bad : j ≠ i := by simpa only [mark_key] using m
          rw [branch,level,ite_eq_right (mt (G.exclusive _ _ _).mp (Ne.symm bad))]
          linarith [best_forecast 0 x y,(testQuote G).fee r (G.key r j)]
        have t : (testQuote G).price r a=U G := ite_eq_right e
        rw [branch,t,level,sub_nonpos]
        split
        · exact best_forecast _ _ _
        exact (best_forecast _ _ _).trans (by simpa using (positive G).le)
    rw [net,show (testQuote G).start=0 from rfl]
    linarith [b false,b true]

omit [DecidableEq I] in
theorem crowding (h : limited G K ε) (small : ε < U G) : Fintype.card I ≤ 2*K := by
  obtain ⟨L,t,b⟩ := h (testQuote G)
  let f : L.Ω × Bool → I := fun x => label G (L.p x.1) x.2
  have sur : Function.Surjective f := by
    intro i
    by_contra z
    have d (x : L.Ω) (r : Bool) : label G (L.p x) r≠i := fun y => z ⟨(x,r),y⟩
    have v : expected G (testQuote G) L i ≤ 0 :=
      Finset.sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (L.nonneg x)
        (outside_key G (L.p x) i (d x))
    linarith only [b i,v,small,test_full G i]
  have g := Fintype.card_le_of_surjective f sur
  rw [Fintype.card_prod,Fintype.card_bool] at g
  omega

theorem ticket_threshold (k : 0 < K) :
    ((∃ d, d < U G ∧ uniformOK G K d) ↔ Fintype.card I ≤ 2*K) ∧
    ((∃ d, d < U G ∧ limited G K d) ↔ Fintype.card I ≤ 2*K) := by
  have u : U G*(1-(chunk K)^3/4) < U G := by
    have p : 0 < chunk K := by unfold chunk;positivity
    exact mul_lt_of_lt_one_right (positive G) (sub_lt_self _ (by positivity))
  constructor
  · exact ⟨fun ⟨_,a,b⟩ => crowding G (includes_uniform G k b) a,
      fun m => ⟨_,u,strict_uniform G k m⟩⟩
  exact ⟨fun ⟨_,a,b⟩ => crowding G b a,
    fun m => ⟨_,u,includes_uniform G k (strict_uniform G k m)⟩⟩

theorem no_finite_uniform (k : 0 < K) (s : 2 ≤ Fintype.card I) :
    ¬ uniformOK G K (U G*(1-(1/(Fintype.card I:ℝ))^2)) := by
  intro h
  have v : U G*(1-(1/(Fintype.card I:ℝ))^2) < U G := by
    have w : 0 < (Fintype.card I:ℝ) := by exact_mod_cast (show 0 < Fintype.card I by omega)
    exact mul_lt_of_lt_one_right (positive G) (sub_lt_self _ (by positivity))
  have m := (ticket_threshold G k).1.mp ⟨_,v,h⟩
  have p : 0 < chunk K := by unfold chunk;positivity
  have d := tape_gap G s m h
  linarith only [d,mul_pos (positive G) (sq_pos_of_pos p)]

end Gate
end

#print axioms Gate.outside_key
#print axioms Gate.crowding
#print axioms Gate.ticket_threshold
#print axioms Gate.no_finite_uniform
