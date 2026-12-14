import Count
import Buffer

/-! The missing-command penalty with only three intermediate labels.
A missing gain on one route leaves that route at best a fixed guess;
the remaining route still faces the full weighted counting converse. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {n : ℕ} {M K : Type} {x q e : ℝ}

def deficient (R : M → Fin (n+1) → Row) : Prop :=
  ∀ i, ∃ c : Cmd, ∀ m, (R m i).cmd c.1 ≠ c

theorem missing [Fintype K] (hk : Fintype.card K < 4)
    (R : M → Fin (n+1) → Row) (act : Fin (n+1) → K → Cmd)
    (factor : ∀ i m z, ∃ k, (R m i).cmd z = act i k) : deficient R := by
  intro i
  have ns : ¬ Function.Surjective (act i) := by
    intro h
    have h₁ := Fintype.card_le_of_surjective (act i) h
    simp [Cmd] at h₁
    omega
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨c,hc⟩ := ns
  refine ⟨c,?_⟩
  intro m
  obtain ⟨k,hk'⟩ := factor i m c.1
  rw [hk']
  exact hc k

theorem mode_penalty (a : Bool) (c u : Cmd) (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : u ≠ c) : scale*x*miss a (!c.2) ≤ gap (sgn a*x) u c.1 := by
  by_cases hr : u.1 = c.1
  · have hh : u.2 = !c.2 := by
      have ne : u.2 ≠ c.2 := fun eq => h (Prod.ext hr eq)
      cases e₁ : u.2 <;> cases e₂ : c.2 <;> simp_all
    rw [←hh]
    exact gap_mode a u c.1 hx hu
  have hm : miss a (!c.2) ≤ 1 := by unfold miss; split <;> norm_num
  have hs := mul_le_of_le_one_right (mul_nonneg scale_pos.le hx) hm
  apply le_trans hs
  apply le_trans _ (gap_wrong (signed_mild a hx hu) hr)
  unfold scale
  linarith only [hu]

theorem trio_penalty (a : Bool) (c : Cmd) (R : Row) (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : R.cmd c.1 ≠ c) :
    scale*x*(miss a (!c.2) + miss a (R.cmd (!c.1)).2) / 2 ≤
       excess (sgn a*x) R true := by
  have hd := signed_mild a hx hu
  have h₀ := mode_penalty a c (R.cmd c.1) hx hu h
  have h₁ := gap_mode a (R.cmd (!c.1)) (!c.1) hx hu
  rw [gap_sum]
  unfold sum₂
  cases hz : c.1 <;> rw [hz] at h₀ h₁ <;> simp only [Bool.not_true,Bool.not_false] at h₁ ⊢ <;>
    linarith only [h₀,h₁,cell_lower hd R false false,cell_lower hd R false true,
      cell_lower hd R true false,cell_lower hd R true true]

theorem dist_complement (b v : Block n) :
    dist (flip (fun _ => true) v) b + dist v b = (n+1:ℝ) := by
  rw [dist,dist,← Finset.sum_add_distrib]
  have hc (i : Fin (n+1)) :
      miss (flip (fun _ => true) v i) (b i) + miss (v i) (b i) = 1 := by
    change miss (v i ^^ true) (b i) + miss (v i) (b i) = 1
    cases v i <;> cases b i <;> norm_num [miss]
  simp [hc]

theorem dist_mean (b : Block n) :
    (∑ v : Block n, dist v b) = (2:ℝ)^(n+1)*((n+1:ℝ)/2) := by
  have h := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun v _ => dist_complement b v)
  rw [Finset.sum_add_distrib,
    Equiv.sum_comp (flip (n:=n) (fun _ => true)) (fun v => dist v b)] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Block n) = 2^(n+1) by simp [Block],Nat.cast_pow,Nat.cast_ofNat] at h
  linarith only [h]

theorem trio_seed [Fintype M] (E : Block n → M) (R : M → Fin (n+1) → Row)
    (h : deficient R) (a x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (2:ℝ)^(n+1)*(scale*x*((a+(n+1:ℝ)/2)/2)) -
      (∑ v : Block n, ∑ i, excess (sgn (v i)*x) (R (E v) i) true)
      ≤ scale*x*((Fintype.card M : ℝ)*vol n a /2) := by
  unfold deficient at h
  choose c hc using h
  let B : Block n := fun i => !(c i).2
  let Y : M → Block n := fun m i => ((R m i).cmd (!(c i).1)).2
  have single (v : Block n) :
      scale*x*(dist v B + dist v (Y (E v)))/2 ≤
        ∑ i, excess (sgn (v i)*x) (R (E v) i) true := by
    rw [dist,dist,← Finset.sum_add_distrib,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [←div_eq_mul_inv]
    exact trio_penalty (v i) (c i) (R (E v) i) hx hu (hc i (E v))
  have both := Finset.sum_le_sum (s:=Finset.univ) (fun (v : Block n) _ => single v)
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib] at both
  rw [dist_mean] at both
  have bound := mul_le_mul_of_nonneg_left (book E Y a) (mul_nonneg scale_pos.le hx)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,show Fintype.card (Block n) = 2^(n+1) by simp [Block],Nat.cast_pow,
    Nat.cast_ofNat] at bound
  linarith only [both,bound]

def laps_three (n : ℕ) (q e : ℝ) (M : Type) : Prop :=
  ∀ k : ℕ, ∃ (r : ℕ) (p : Fin r → ℝ) (E : Fin r → Block n → M)
    (R : Fin r → M → Fin (n+1) → Row),
    (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧ (∀ s, deficient (R s)) ∧
      ∀ (v : Block n) i, (∑ s, p s * excess (signal false n q
        (ext i ++ cycles v k [])) (R s (E s v) i) true) ≤ e

theorem trio_bound [Fintype M] (hq : 0 < q) (hu : q ≤ 1) (p : ℝ)
    (h : laps_three n q (scale*q*p) M) (a : ℝ) :
    (2:ℝ)^(n+1)*(a-(n+1:ℝ)*(2*p-1/2)) ≤ (Fintype.card M : ℝ)*vol n a := by
  have hh : (2:ℝ)^(n+1)*(scale*q*((a+(n+1:ℝ)/2)/2)-(n+1:ℝ)*(scale*q*p))
      ≤ scale*q*((Fintype.card M : ℝ)*vol n a /2) := by
    apply lap_limit
    intro k
    obtain ⟨_,mass,E,R,hn,ht,hr,he⟩ := h k
    simp only [edge_many] at he
    obtain ⟨h₀,h₁⟩ := fade_unit k
    let y := q*(1-fade k)
    have hy : 0 ≤ y := mul_nonneg hq.le (by linarith only [h₁])
    have hy' : y ≤ 1 :=
      (mul_le_of_le_one_right hq.le (by linarith only [h₀])).trans hu
    exact sub_nonpos.mpr (mix_linear mass hn ht
      (fun s v i => excess (sgn (v i)*y) (R s (E s v) i) true) he _ _
      (fun s => trio_seed (E s) (R s) (hr s) a y hy hy'))
  apply le_of_mul_le_mul_left _ (mul_pos scale_pos hq)
  linarith only [hh]

theorem dist_nonneg (x y : Block n) : 0 ≤ dist x y := by
  apply Finset.sum_nonneg
  intro i _
  unfold miss
  split <;> norm_num

theorem vol_zero (n : ℕ) : vol n 0 = 0 := by
  have hz (v : Block n) : max (0 - dist v (fun _ => false)) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr (dist_nonneg _ _))
  simp only [vol,hz,Finset.sum_const_zero]

theorem vol_one (n : ℕ) : vol n 1 = 1 := by
  let z : Block n := fun _ => false
  have step (v : Block n) : max (1 - dist v z) 0 = if z = v then 1 else 0 := by
    by_cases h : z = v
    · rw [←h]
      simp [dist,miss]
    have ne : v ≠ z := Ne.symm h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have hm : 1 ≤ dist v z := by
      rw [←show miss (v i) (z i) = 1 by simp [miss,hi]]
      apply Finset.single_le_sum (f:=fun j => miss (v j) (z j)) _ (Finset.mem_univ i)
      intro _ _
      unfold miss
      split <;> norm_num
    rw [ite_eq_right h,max_eq_right (sub_nonpos.mpr hm)]
  change (∑ v : Block n, max (1-dist v z) 0) = 1
  simp [step]

theorem trio_floor [Fintype M] (hq : 0 < q) (hu : q ≤ 1) {p : ℝ}
    (h : laps_three n q (scale*q*p) M) : 1/4 ≤ p := by
  have hh := trio_bound hq hu p h 0
  rw [vol_zero, mul_zero] at hh
  by_contra! hn
  have bad : 0 < (2:ℝ)^(n+1)*((n+1:ℝ)*(1/2-2*p)) :=
    mul_pos (by positivity) (mul_pos (by positivity) (by linarith only [hn]))
  linarith only [hh,bad]

theorem trio_edge [Fintype M] (hq : 0 < q) (hu : q ≤ 1)
    (h : laps_three n q (scale*q*(1/4)) M) : 2^(n+1) ≤ Fintype.card M := by
  have hh := trio_bound hq hu (1/4) h 1
  rw [vol_one] at hh
  norm_num at hh
  exact_mod_cast hh

end Coins
end Twin
