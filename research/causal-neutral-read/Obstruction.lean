import Atoms
noncomputable section
namespace Gate
variable {I Ω A : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable (r : ℝ) (H L : Ω → I) (T : Finset Ω)

omit [DecidableEq Ω] [DecidableEq I] in
theorem missed_high (s : Fintype.card I=Fintype.card Ω+1) : ∃ i, ∀ x, H x≠i := by
  by_contra h
  have b : Function.Surjective H := by
    intro i
    by_contra e
    exact h ⟨i,fun j f => e ⟨j,f⟩⟩
  have v := Fintype.card_le_of_surjective H b
  omega

theorem corner (p : 0 ≤ r) (s : Fintype.card I=Fintype.card Ω+1)
    {x y : ℝ} (yp : 0 ≤ y) (xy : y ≤ x) (eq : x+Fintype.card Ω*y=1) :
    ∃ w : I → ℝ, valid w ∧ credit r w H L T ≤ Fintype.card Ω*y^2+T.card*(r*x^2) := by
  obtain ⟨i,t⟩ := missed_high H s
  let w := fun j => if j=i then x else y
  have v (j : I) : 0 ≤ w j ∧ w j ≤ x := by
    unfold w; split <;> constructor <;> linarith
  refine ⟨w,⟨fun j => (v j).1,?_⟩,?_⟩
  · unfold w
    rw [atom_top i x y,s,Nat.cast_add,Nat.cast_one]
    linarith only [eq]
  have z (a : Ω) : w (H a) = y := ite_eq_right (t a)
  unfold credit
  simp only [z,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply add_le_add_right
  calc
    _ ≤ ∑ _ ∈ T, r*x^2 := by
      apply Finset.sum_le_sum
      intro j _
      have e := v (L j)
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg y]) p
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem many_bound {m t : ℝ} (d : 2 ≤ m) (u : 2 ≤ t) (p : 0 < r) (q : r ≤ 1/2) :
    m*(2*r/(1+2*r*m))^2 + t*(r*(1/(1+2*r*m))^2) ≤ t*cutoff m r := by
  have z : 0 < m := by linarith
  have v : 0 < 1+2*r*m := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (repeat_cut r d p q) (by linarith : 0 ≤ t))
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ r*m by positivity),
    mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ r^2*m by positivity)]

theorem all_probes (m : 2 ≤ (Fintype.card Ω:ℝ))
    (s : Fintype.card I=Fintype.card Ω+1) (p : 0 ≤ r) (q : r ≤ 1/2) :
    ∃ w : I → ℝ, valid w ∧ credit r w H L T ≤ T.card*cutoff (Fintype.card Ω) r := by
  by_cases er : r=0 ∨ T.card=0
  · obtain ⟨w,h,e⟩ := corner r H L T p s (x:=1) (y:=0) le_rfl zero_le_one (by ring)
    refine ⟨w,h,e.trans ?_⟩
    rcases er with er|er
    · rw [er];simp [cutoff]
    simp [er]
  have rp := lt_of_le_of_ne p (Ne.symm fun t => er (.inl t))
  by_cases y : T.card=1
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp y
    simpa only [Finset.card_singleton,Nat.cast_one,one_mul] using private_one v r H L m s rp q
  have h : T.card≠0 := fun b => er (.inr b)
  have u : 2 ≤ (T.card:ℝ) := by exact_mod_cast (show 2 ≤ T.card by omega)
  let n : ℝ := Fintype.card Ω
  have b : 0 < n := by unfold n; linarith
  have w : 0 < 1+2*r*n := by positivity
  have e : 2*r/(1+2*r*n) ≤ 1/(1+2*r*n) :=
    div_le_div_of_nonneg_right (by linarith) w.le
  obtain ⟨v,k,l⟩ := corner r H L T p s (by positivity) e (by change _+n*_=1;field_simp)
  exact ⟨v,k,l.trans (many_bound r m u rp q)⟩

variable [Fintype A] [DecidableEq A] [Nonempty I]
variable (G : Game I A) {K : ℕ} {a : ℝ}

theorem needed (k : 0 < K) (s : Fintype.card I=Fintype.card (Cell K)+1)
    (p : 0 ≤ r) (q : r ≤ 1/2) (ok : clears G K r a) :
    a < cutoff (Fintype.card (Cell K)) r := by
  obtain ⟨d,u,v⟩ := ok
  obtain ⟨P,e⟩ := v (testQuote G)
  have z (i : I) : 0 < turnover G (testQuote G) r a P i := by
    have b := e i
    rw [test_full,sub_self,mul_zero,zero_add] at b
    exact u.trans_le b
  obtain ⟨B,C,g⟩ := payable G P p q z
  obtain ⟨w,y,b⟩ := all_probes r B C P.paid (cell_lower k) s p q
  exact lt_of_mul_lt_mul_left ((g w y).trans_le b) (Nat.cast_nonneg _)

end Gate
end

#print axioms Gate.missed_high
#print axioms Gate.corner
#print axioms Gate.many_bound
#print axioms Gate.all_probes
#print axioms Gate.needed
