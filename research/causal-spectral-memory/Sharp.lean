import After
import Eight

open scoped InnerProductSpace
noncomputable section
namespace Spectral

variable {U E Z X M L : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem slack (x y z : Z) :
    2*(dist x z ^ 2 + dist y z ^ 2) =
      dist x y ^ 2 + ‖(x+y) - (2:ℝ) • z‖^2 := by
  simp only [dist_eq_norm,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_right,
    inner_add_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem center_forced (x y b c : Z) (e : ℝ)
    (sep : dist x y ^ 2 = 4*e)
    (hx : (dist x b^2 + dist x c^2)/2 ≤ e)
    (hy : (dist y b^2 + dist y c^2)/2 ≤ e) :
    b = (2:ℝ)⁻¹ • (x+y) ∧ c = (2:ℝ)⁻¹ • (x+y) := by
  have h : ‖x+y - (2:ℝ) • b‖^2 + ‖x+y - (2:ℝ) • c‖^2 ≤ 0 := by
    linarith [slack x y b,slack x y c]
  have hb : x+y - (2:ℝ) • b = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x+y-(2:ℝ) • c‖])
  have hc : x+y - (2:ℝ) • c = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x+y-(2:ℝ) • b‖])
  constructor
  · rw [sub_eq_zero.mp hb, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  · rw [sub_eq_zero.mp hc, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem zero_residual (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (x : X) (p : Policy U E) :
    cost H x p =
      (dist (feature H T x) (T.make (probeVec p.command) p.plus)^2 +
       dist (feature H T x) (T.make (probeVec p.command) (-p.minus))^2)/2 := by
  have he (b : E) : lossPart H x p.command b =
      dist (feature H T x) (T.make (probeVec p.command) b)^2 := by
    obtain ⟨h,h'⟩ := sandwich H T x p.command b
    simp only [hg, sub_zero,add_zero,one_mul] at h h'
    exact le_antisymm h' h
  rw [cost,he,he]

theorem force_palette (H : Channel X U E) (T : Outer U E Z) (hg : H.gapRatio = 0)
    (D : Readout M L U E) (m : M) (x y : X) (e : ℝ)
    (sep : dist (feature H T x) (feature H T y) ^ 2 = 4*e)
    (hx : cost H x (decode D m) ≤ e) (hy : cost H y (decode D m) ≤ e) :
    D.quote (D.write m true) = -D.quote (D.write m false) ∧
    ‖D.quote (D.write m true)‖^2 = ‖(2:ℝ)⁻¹ • (feature H T x + feature H T y)‖^2 := by
  rw [zero_residual H T hg] at hx hy
  obtain ⟨hp,hn⟩ := center_forced _ _ _ _ e sep hx hy
  have hh := hp.trans hn.symm
  have hb := same_command T (decode D m).command (decode D m).plus (-(decode D m).minus)
  rw [hh,dist_self] at hb
  exact ⟨dist_eq_zero.mp hb.symm,(outer_norm T _ _).symm.trans (congrArg (fun z => ‖z‖^2) hp)⟩

theorem four_signed [Fintype L] (f : L → E) (a b c d : L)
    (h : f a = -f b) (k : f c = -f d)
    (hp : 0 < ‖f a‖^2) (hq : 0 < ‖f c‖^2) (hd : ‖f a‖^2 ≠ ‖f c‖^2) :
    4 ≤ Fintype.card L := by
  have hb : ‖f b‖^2 = ‖f a‖^2 := by rw [h,norm_neg]
  have he : ‖f d‖^2 = ‖f c‖^2 := by rw [k,norm_neg]
  have hn (u v : L) (h₁ : f u = -f v) (h₂ : 0 < ‖f u‖^2) : u ≠ v := by
    intro huv
    rw [← huv] at h₁
    have hz : f u = 0 := by
      have hsum : (2:ℝ) • f u = 0 := by rw [two_smul,← sub_neg_eq_add,← h₁,sub_self]
      exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
    simp [hz] at h₂
  apply four_objects (hn a b h hp) _ _ _ _ (hn c d k hq)
  · intro heq; exact hd (by rw [heq])
  · intro heq; exact hd (by rw [heq,he])
  · intro heq; exact hd (by rw [← hb,heq])
  · intro heq; exact hd (by rw [← hb,heq,he])

theorem seven_obligations [Fintype M] (S : Fin 7 → Finset M)
    (disjoint : (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint S)
    (nonempty : ∀ i, (S i).Nonempty) :
    7 ≤ Fintype.card M ∧ (Fintype.card M ≤ 8 →
      ∀ i j, i ≠ j → (S i).card = 1 ∨ (S j).card = 1) := by
  classical
  have ht : ∑ i, (S i).card ≤ Fintype.card M := by
    rw [← Finset.card_biUnion disjoint]
    exact Finset.card_le_univ _
  have h : ∀ i, 1 ≤ (S i).card := fun i => Finset.card_pos.mpr (nonempty i)
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  norm_num at h1
  refine ⟨h1.trans ht,?_⟩
  intro hb i j hij
  by_contra! hn
  have hex : ∀ l : Fin 7, (1:ℕ)+(if l=i then 1 else 0)+(if l=j then 1 else 0) ≤ (S l).card := by
    intro l
    have hl := h l
    split <;> split <;> subst_vars <;> omega
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hex i)
  simp [Finset.sum_add_distrib] at h2
  omega

end Spectral

#print axioms Spectral.slack
#print axioms Spectral.center_forced
#print axioms Spectral.zero_residual
#print axioms Spectral.force_palette
#print axioms Spectral.four_signed
#print axioms Spectral.seven_obligations
