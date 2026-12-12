import Strategy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
namespace Gate
variable {I : Type} [Fintype I]

def loadAt (w a t : ℝ) := Real.sqrt ((w-t)/(2*a))

theorem load_zero {w a t : ℝ} (h : w ≤ t) (e : 0 ≤ a) : loadAt w a t=0 :=
  Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (mul_nonneg (by norm_num) e))

theorem flat_score {w a t : ℝ} (h : w ≤ a) (e : 0 ≤ a) (u : 0 ≤ t) :
    w-2*a*(loadAt w a t)^2 ≤ t ∧
    loadAt w a t * (w-2*a*(loadAt w a t)^2)=loadAt w a t * t := by
  rcases le_or_gt w t with q|q
  · rw [load_zero q e]
    constructor <;>linarith
  have b : 0 < 2*a := by linarith
  have d : 0 ≤ (w-t)/(2*a) := div_nonneg (sub_nonneg.mpr q.le) b.le
  have y : w-2*a*(loadAt w a t)^2=t := by
    rw [loadAt,Real.sq_sqrt d,mul_div_cancel₀ _ b.ne']
    ring
  rw [y]
  exact ⟨le_rfl,rfl⟩

structure Filling (w a : I → ℝ) where
  t : ℝ
  p : I → ℝ
  nonneg : ∀ i, 0 ≤ p i
  cap : ∑ i, p i ≤ 1
  residual : (∑ i,p i)*t=t
  bound : ∀ i, w i-2*a i*(p i)^2 ≤ t
  balance : ∀ i, p i*(w i-2*a i*(p i)^2)=p i*t

theorem water_fill (w a : I → ℝ) (M : ℝ) (m : 0 ≤ M)
    (u : ∀ i, w i ≤ M) (h : ∀ i, w i ≤ a i) (e : ∀ i, 0 ≤ a i) :
    Nonempty (Filling w a) := by
  let L (t : ℝ) := ∑ i, loadAt (w i) (a i) t
  have top : L M=0 := Finset.sum_eq_zero fun i _ => load_zero (u i) (e i)
  have cont : Continuous L := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_const.sub continuous_id').div_const _).sqrt
  have pick : ∃ t, 0 ≤ t ∧ L t ≤ 1 ∧ L t*t=t := by
    rcases le_or_gt (L 0) 1 with y|y
    · exact ⟨0,le_rfl,y,mul_zero _⟩
    obtain ⟨t,b,r⟩ := intermediate_value_Icc' m cont.continuousOn
      (show (1:ℝ) ∈ Set.Icc (L M) (L 0) from ⟨top.trans_le zero_le_one,y.le⟩)
    exact ⟨t,b.1,r.le,by rw [r,one_mul]⟩
  obtain ⟨t,z,x,y⟩ := pick
  exact ⟨⟨t,fun i => loadAt (w i) (a i) t,fun _ => Real.sqrt_nonneg _,x,y,
    fun i => (flat_score (h i) (e i) z).1, fun i => (flat_score (h i) (e i) z).2⟩⟩

theorem cubic_tangent {p b : ℝ} (a : 0 ≤ p) (d : 0 ≤ b) :
    p*(1-p^2) ≤ (1-3*b^2)*p+2*b^3 := by
  linarith only [mul_nonneg (sq_nonneg (p-b)) (show 0 ≤ p+2*b by linarith)]

theorem cubic_bound (p : I → ℝ) (z : ∀ i, 0 ≤ p i) (u : ∑ i, p i ≤ 1)
    (n : 2 ≤ Fintype.card I) :
    ∑ i, p i*(1-(p i)^2) ≤ 1 - 1/(Fintype.card I:ℝ)^2 := by
  let b := 1/(Fintype.card I:ℝ)
  have e : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast n
  have pos : 0 < (Fintype.card I:ℝ) := by linarith
  have bp : 0 ≤ b := div_nonneg zero_le_one pos.le
  have bc : b ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
  have c : 0 ≤ 1-3*b^2 := by nlinarith
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => cubic_tangent (z i) bp)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left u c) _)
  unfold b
  apply le_of_eq
  field_simp; ring

theorem weighted_cubic (p a : I → ℝ) (z : ∀ i, 0 ≤ p i) (u : ∑ i, p i ≤ 1)
    {M : ℝ} (b : 0 ≤ M) (h : ∀ i, a i ≤ M) (n : 2 ≤ Fintype.card I) :
    ∑ i, a i*(p i*(1-(p i)^2)) ≤ M*(1 - 1/(Fintype.card I:ℝ)^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cubic_bound p z u n) b)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have m := (Finset.single_le_sum (f:=p) (fun i _ => z i) (Finset.mem_univ i)).trans u
  exact mul_le_mul_of_nonneg_right (h i) (mul_nonneg (z i) (by nlinarith [z i]))

end Gate
end

#print axioms Gate.load_zero
#print axioms Gate.flat_score
#print axioms Gate.water_fill
#print axioms Gate.cubic_tangent
#print axioms Gate.cubic_bound
#print axioms Gate.weighted_cubic
