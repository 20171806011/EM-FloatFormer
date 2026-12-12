import Fibre
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Rare
variable {H O I : Type} [Fintype O] [Fintype I]
variable (R : Read H O) {S : Finset H} {ε : ℝ}

def meanOf (w : I → ℝ) (v : I → O → ℝ) (o : O) := ∑ i, w i * v i o

theorem convex_report (w : I → ℝ) (v : I → O → ℝ) (h : H)
    (a : ∀ i, 0 ≤ w i) (t : ∑ i, w i=1)
    (u : ∀ i, w i ≠ 0 → radius R h (v i) ≤ ε) :
    radius R h (meanOf w v) ≤ ε := by
  have b (o : O) : ∑ i, w i * (v i o - meanOf w v o) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,t,one_mul]
    exact sub_self _
  have d (o : O) :
      (meanOf w v o-R.μ h o)^2 ≤ ∑ i, w i*(v i o-R.μ h o)^2 := by
    have q := Finset.sum_nonneg (s:=Finset.univ)
      (fun i _ => mul_nonneg (a i) (sq_nonneg (v i o-meanOf w v o)))
    have e : ∑ i, w i*(v i o-R.μ h o)^2 =
        (∑ i, w i*(v i o-meanOf w v o)^2) +
        (∑ i, w i * (v i o - meanOf w v o))*(2*(meanOf w v o-R.μ h o)) +
        (∑ i, w i) * (meanOf w v o-R.μ h o)^2 := by
      rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e,t,b,zero_mul,add_zero,one_mul]
    exact le_add_of_nonneg_left q
  calc
    _ ≤ ∑ o, R.q h o * ∑ i, w i * (v i o-R.μ h o)^2 :=
      Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (d o) (R.prob _ _))
    _ = ∑ i, w i*radius R h (v i) := by
      simp only [radius,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro o _
      ring
    _ ≤ ∑ i, w i*ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases e : w i = 0
      · rw [e,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (u i e) (a i)
    _ = ε := by rw [← Finset.sum_mul,t,one_mul]

def signedLift (x : O → ℝ) : Option O → ℝ
  | none => 1
  | some o => x o

theorem signed_relation (v : I → O → ℝ) (h : Fintype.card O+1 < Fintype.card I) :
    ∃ w : I → ℝ, (∑ i, w i = 0) ∧ (∀ o, ∑ i, w i*v i o = 0) ∧ ∃ i, w i ≠ 0 := by
  have e : ¬ LinearIndependent ℝ (fun i => signedLift (v i)) := by
    intro u
    have q := u.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_option] at q
    exact h.not_ge q
  obtain ⟨w,b,a⟩ := Fintype.not_linearIndependent_iff.mp e
  refine ⟨w,?_,?_,a⟩
  · simpa [Finset.sum_apply,signedLift] using congrFun b none
  intro o
  simpa [Finset.sum_apply,signedLift] using congrFun b (some o)

theorem sum_divisor (f : I → ℝ) (z : ℝ) : (∑ i, f i)/z = ∑ i, f i/z := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem split_mean (v : I → O → ℝ) (h : Fintype.card O+1 < Fintype.card I) :
    ∃ a b : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∑ i, a i=1) ∧ (∑ i, b i=1) ∧ (∀ i, a i=0 ∨ b i=0) ∧ meanOf a v=meanOf b v := by
  obtain ⟨w,t,u,i,ne⟩ := signed_relation v h
  let p (i : I) := max (w i) 0
  let n (i : I) := max (-w i) 0
  have xy (i : I) : p i - n i = w i := by
    unfold p n
    rcases le_total (w i) 0 with e|e
    · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e)];ring
    rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e)];ring
  let z := ∑ i, p i
  have zp : 0 < z := by
    obtain ⟨j,q,c⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero w t
      ⟨i,Finset.mem_univ i,ne⟩
    exact Finset.sum_pos' (fun l _ => le_max_right _ _)
      ⟨j,q,c.trans_le (le_max_left _ _)⟩
  have nz : ∑ i, n i=z := by
    have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => xy i)
    rw [Finset.sum_sub_distrib,t,sub_eq_zero] at s
    exact s.symm
  refine ⟨fun i => p i/z,fun i => n i/z,
    fun i => div_nonneg (le_max_right _ _) zp.le,
    fun i => div_nonneg (le_max_right _ _) zp.le,?_,?_,?_,?_⟩
  · rw [← sum_divisor]; exact div_self zp.ne'
  · rw [← sum_divisor,nz,div_self zp.ne']
  · intro j
    dsimp only
    rcases le_total (w j) 0 with e|e
    · left; rw [show p j=0 from max_eq_right e,zero_div]
    right; rw [show n j=0 from max_eq_right (neg_nonpos.mpr e),zero_div]
  funext o
  have q := u o
  simp_rw [← xy] at q
  simp only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at q
  simp only [meanOf,div_mul_eq_mul_div,← sum_divisor,q]

theorem deletion_glue [DecidableEq H] (h : Fintype.card O + 1 < S.card)
    (p : ∀ i ∈ S, feasible R (S.erase i) ε) :
    feasible R S ε := by
  classical
  let v (i : ↥S) := Classical.choose (p i i.property)
  have useV (i : ↥S) (a : H) (b : a ∈ S) (c : a ≠ i) : radius R a (v i) ≤ ε :=
    Classical.choose_spec (p i i.property) a (Finset.mem_erase.mpr ⟨c,b⟩)
  obtain ⟨a,b,p1,p2,t1,t2,e,q⟩ := split_mean v (by simpa)
  refine ⟨meanOf a v,?_⟩
  intro i m
  rcases e ⟨i,m⟩ with y|y
  · apply convex_report R a v i p1 t1
    intro j ne
    apply useV j i m
    intro d
    exact ne ((congrArg a (Subtype.ext d.symm : j=⟨i,m⟩)).trans y)
  rw [q]
  apply convex_report R b v i p2 t2
  intro j ne
  apply useV j i m
  intro d
  exact ne ((congrArg b (Subtype.ext d.symm : j=⟨i,m⟩)).trans y)

theorem witness_iff :
    feasible R S ε ↔ ∀ T ⊆ S, T.card ≤ Fintype.card O+1 → feasible R T ε := by
  classical
  constructor
  · exact fun p _ u _ => restrictCell R u p
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    rcases le_or_gt S.card (Fintype.card O + 1) with e|e
    · exact h S (Finset.Subset.refl _) e
    apply deletion_glue R e
    intro i m
    apply ih (S.erase i) (Finset.erase_ssubset m)
    exact fun T q => h T (q.trans (Finset.erase_subset i S))

theorem price_witness :
    random R S ε ↔ ∀ T ⊆ S, T.card ≤ Fintype.card O+1 → pure R T ε := by
  simp only [random_iff,pure_iff]
  exact witness_iff R

end Rare
end

#print axioms Rare.convex_report
#print axioms Rare.signed_relation
#print axioms Rare.sum_divisor
#print axioms Rare.split_mean
#print axioms Rare.deletion_glue
#print axioms Rare.witness_iff
#print axioms Rare.price_witness
