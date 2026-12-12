import Neutral
noncomputable section
namespace Gate
variable {I A Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq Ω]

def valid (w : I → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i,w i=1

def credit (r : ℝ) (w : I → ℝ) (H L : Ω → I) (T : Finset Ω) :=
  ∑ x, ((w (H x))^2 + if x ∈ T then r*((w (L x))^2-(w (H x))^2) else 0)

variable [Nonempty I] [DecidableEq A] (G : Game I A)

theorem identify (b : Bool) (f : Arm A) :
    ∃ i, ∀ w : I → ℝ, valid w →
      ∑ j,w j*branch G (testQuote G) j b f ≤ U G*(w i)^2 := by
  classical
  cases f with
  | stop x =>
    refine ⟨Classical.arbitrary I,fun w h => le_trans ?_ (mul_nonneg (positive G).le (sq_nonneg _))⟩
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (h.1 _) (neg_nonpos.mpr (sq_nonneg _))
  | use a x y =>
    by_cases e : ∃ i,G.key b i=a
    · obtain ⟨i,rfl⟩ := e
      refine ⟨i,?_⟩
      intro w h
      have z : (testQuote G).price b (G.key b i)=0 :=
        ite_eq_left (show ∃ j, G.key b j=G.key b i from ⟨i,rfl⟩)
      have q : ∑ j,w j*level G b (G.key b i) j=w i*G.u := by
        simp only [level,G.exclusive,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      have p := best_forecast (w i*G.u) x y
      rw [forecast] at p
      simp only [branch,z,sub_zero,forecast,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
        ← Finset.sum_mul,q,h.2,one_mul]
      unfold U
      linarith only [p]
    refine ⟨Classical.arbitrary I,fun w h => le_trans ?_ (mul_nonneg (positive G).le (sq_nonneg _))⟩
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (h.1 i)
    have z : (testQuote G).price b a=U G := ite_eq_right e
    rw [branch,z,level,sub_nonpos]
    split
    · exact best_forecast _ _ _
    exact (best_forecast _ _ _).trans (by simpa using (positive G).le)

variable {K : ℕ} {r a : ℝ} (P : Rule A K)

omit [Nonempty I] in
theorem cell_bound (rp : 0 ≤ r) (rq : r ≤ 1/2) (w : I → ℝ) (b : valid w)
    (x : Cell K) (i j : I)
    (h : ∑ k,w k*branch G (testQuote G) k x.2 (act P P.high x) ≤ U G*(w i)^2)
    (l : ∑ k,w k*branch G (testQuote G) k x.2 (act P P.low x) ≤ U G*(w j)^2) :
    ∑ k,w k*takeAt G (testQuote G) r a P k x ≤
      U G*((w i)^2+(if x ∈ P.paid then r*((w j)^2-(w i)^2) else 0)
         -(if x∈P.paid then a else 0)) := by
  by_cases e : x∈P.paid
  · simp only [takeAt,ite_eq_left e,show (testQuote G).start=0 from rfl,
      ite_self,sub_zero,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have u := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-r by linarith)
    have v := mul_le_mul_of_nonneg_left l rp
    simp only [mul_left_comm (w _) r,← Finset.mul_sum,← Finset.sum_mul,b.2,one_mul]
    linarith only [u,v]
  simpa only [takeAt,ite_eq_right e,show (testQuote G).start=0 from rfl,ite_self,
    add_zero,sub_zero] using h

theorem payable (rp : 0 ≤ r) (rq : r ≤ 1/2)
    (profit : ∀ i,0 < turnover G (testQuote G) r a P i) :
    ∃ H L : Cell K → I, ∀ w : I → ℝ, valid w →
      (P.paid.card:ℝ)*a < credit r w H L P.paid := by
  let H := fun x => Classical.choose (identify G x.2 (act P P.high x))
  let L := fun x => Classical.choose (identify G x.2 (act P P.low x))
  refine ⟨H,L,?_⟩
  intro w b
  have u : 0 < ∑ k,w k*turnover G (testQuote G) r a P k := by
    have d : ∃ k, 0 < w k := by
      by_contra v
      have h := Finset.sum_nonpos (s:=Finset.univ) (f:=w) fun i _ =>
        le_of_not_gt fun f => v ⟨i,f⟩
      linarith [b.2]
    obtain ⟨i,f⟩ := d
    exact Finset.sum_pos' (fun i _ => mul_nonneg (b.1 i) (profit i).le)
      ⟨i,Finset.mem_univ _,mul_pos f (profit i)⟩
  simp only [turnover,Finset.mul_sum] at u
  rw [Finset.sum_comm] at u
  have v := Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    cell_bound G P (a:=a) rp rq w b x (H x) (L x)
      (Classical.choose_spec (identify G x.2 (act P P.high x)) w b)
      (Classical.choose_spec (identify G x.2 (act P P.low x)) w b)
  have t := u.trans_le v
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_filter] at t
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at t
  exact sub_pos.mp (pos_of_mul_pos_right t (positive G).le)

end Gate
end

#print axioms Gate.identify
#print axioms Gate.cell_bound
#print axioms Gate.payable
