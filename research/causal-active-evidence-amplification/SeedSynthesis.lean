import SeedBudget
import CellLottery

open Finset
noncomputable section
namespace Active
open scoped Classical

section Groups
variable {J B : Type} [Fintype J] [Fintype B]

theorem collect_groups (a : J → B) (p : J → ℝ) (v : B → ℝ) :
    (∑ b, v b * ∑ j with a j = b, p j) = ∑ j, v (a j) * p j := by
  rw [← sum_fiberwise univ a (fun j => v (a j) * p j)]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])

theorem bill_average (a : J → B) (d : ℕ) :
    (∑ j, (loadSize a (a j) : ℝ)^d) = ∑ b, (loadSize a b : ℝ)^(d+1) := by
  have h := collect_groups a (fun _ => 1) (fun b => (loadSize a b : ℝ)^d)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← h]
  exact sum_congr rfl (fun b _ => (pow_succ _ d).symm)

/-- Relabel the groups for a non-uniform specialist lottery. -/
theorem reassign [AddCommGroup J] (a : J → B) (d : ℕ) (p : J → ℝ)
    (hp : (∑ j, p j) = 1) :
    ∃ c : J → B, (∀ b, loadSize c b = loadSize a b) ∧
      (∑ j, (loadSize c (c j) : ℝ)^d * p j) ≤
        (∑ b, (loadSize a b : ℝ)^(d+1)) / Fintype.card J := by
  let w := fun j => (loadSize a (a j) : ℝ)^d
  let D := ∑ j, w j
  let score := fun t => ∑ j, w (j+t) * p j
  have h (j : J) : (∑ t, w (j+t)) = D := Fintype.sum_equiv (Equiv.addLeft j) _ w
    (fun _ => rfl)
  have hn : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cost : ∑ t, score t ≤ ∑ _ : J, D / Fintype.card J := by
    unfold score
    rw [sum_comm,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
    simp only [← sum_mul,h,← mul_sum,hp,mul_one,le_refl]
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty cost
  let c := fun j => a (j+t)
  have eq (b : B) : loadSize c b = loadSize a b := by
    have he := Fintype.sum_equiv (Equiv.addRight t)
      (fun j => if c j = b then 1 else (0:ℕ))
      (fun j => if a j = b then 1 else (0:ℕ)) (fun _ => rfl)
    simpa only [← sum_filter,sum_const,smul_eq_mul,mul_one,loadSize] using he
  refine ⟨c,eq,?_⟩
  simp only [eq,← bill_average]
  exact ht

variable {d : ℕ}

/-- Draw one seed. At the first decision use the desired conditional proportions.
    At later decisions, draw uniformly on the seed's group using fresh coins. -/
theorem implement_weighted (a : J → B) (d : ℕ) (hne : ∀ b, 0 < loadSize a b)
    (p : J → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp : (∑ j, p j) = 1) :
    let E := ∑ j, (loadSize a (a j) : ℝ)^d * p j
    1 ≤ E ∧ ∃ (q : B → ℝ) (f : B → Fin (d+1) → J → ℝ),
      (∀ b, 0 ≤ q b) ∧ (∑ b, q b) = 1 ∧
      (∀ b t j, 0 ≤ f b t j) ∧ (∀ b t, (∑ j, f b t j) = 1) ∧
      ∀ j, matched q f j = p j / E := by
  intro E
  let n := fun b => (loadSize a b : ℝ)
  let P := fun b => ∑ j with a j = b, p j
  have hn (b : B) : 0 < n b := Nat.cast_pos.mpr (hne b)
  have hn1 (b : B) : 1 ≤ n b := (Nat.one_le_cast).mpr (hne b)
  have hP (b : B) : 0 ≤ P b := sum_nonneg (fun j _ => hp0 j)
  have hE : 1 ≤ E := by
    calc
      1 = ∑ j, p j := hp.symm
      _ ≤ _ := sum_le_sum (fun j _ => le_mul_of_one_le_left (hp0 j) (one_le_pow₀ (hn1 (a j))))
  have hE0 := lt_of_lt_of_le zero_lt_one hE
  let q := fun b => (n b)^d * P b / E
  let f := fun b (t : Fin (d+1)) j =>
    if a j = b then (if t = 0 ∧ P b ≠ 0 then p j / P b else 1 / n b) else 0
  refine ⟨hE,q,f,fun b => div_nonneg (mul_nonneg (pow_nonneg (hn b).le _) (hP b)) hE0.le,?_,?_,?_,?_⟩
  · have cost : (∑ b, (n b)^d * P b) = E :=
      collect_groups a p (fun b => (n b)^d)
    simp only [q,div_eq_mul_inv,← sum_mul,cost]
    exact mul_inv_cancel₀ hE0.ne'
  · intro b t j
    unfold f
    split
    · split
      · exact div_nonneg (hp0 j) (hP b)
      · exact div_nonneg zero_le_one (hn b).le
    · exact le_rfl
  · intro b t
    unfold f
    rw [← sum_filter]
    by_cases hh : t = 0 ∧ P b ≠ 0
    · simp only [ite_eq_left hh,div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ hh.2
    · simp only [ite_eq_right hh,sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ _ (hn b).ne'
  · intro j
    have entry (b : B) :
        q b * (∏ t, f b t j) = if a j = b then p j / E else 0 := by
      rw [Fin.prod_univ_succ]
      by_cases h : a j = b
      · have hle : p j ≤ P b :=
          single_le_sum (f := p) (fun i _ => hp0 i) (mem_filter.mpr ⟨mem_univ _,h⟩)
        by_cases hh : P b = 0
        · have hpj : p j = 0 := by linarith [hp0 j]
          simp [q,hh,h,hpj]
        · simp only [q,f,ite_eq_left h,Fin.succ_ne_zero,false_and,ite_false,hh,
            ne_eq,not_false_eq_true,true_and,ite_true,prod_const,card_univ,Fintype.card_fin,
            one_div,inv_pow]
          have hn' := hn b
          field_simp
      · simp [f,h]
    simp only [matched,entry,sum_ite_eq,mem_univ,ite_true]

end Groups


section Coordination
variable {J B : Type} [Fintype J] [Fintype B] {d : ℕ}

/-- Conditional stage selectors are independent once the retained seed has been sampled. -/
def selectProb (q : B → ℝ) (f : B → Fin d → J → ℝ) (s : Fin d → J) :=
  ∑ b, q b * ∏ t, f b t (s t)

theorem select_mass (q : B → ℝ) (f : B → Fin d → J → ℝ)
    (hq : (∑ b, q b) = 1) (hf : ∀ b t, (∑ j, f b t j) = 1) :
    ∑ s, selectProb q f s = 1 := by
  unfold selectProb
  rw [sum_comm]
  have h (b : B) : (∑ s : Fin d → J, ∏ t, f b t (s t)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => J) (f b)]
    simp [hf]
  simp only [← mul_sum,h,mul_one,hq]

theorem consistent_success (q : B → ℝ) (f : B → Fin (d+1) → J → ℝ)
    (hq0 : ∀ b, 0 ≤ q b) (hq : (∑ b, q b) = 1)
    (hf0 : ∀ b t j, 0 ≤ f b t j) (hf : ∀ b t, (∑ j, f b t j) = 1)
    (R : (Fin (d+1) → J) → ℝ) (hR : ∀ s, R s ≤ 1) :
    (∑ j, matched q f j * (1 - R (fun _ => j))) ≤
      1 - ∑ s, selectProb q f s * R s := by
  let c := fun (j : J) (_ : Fin (d+1)) => j
  have hi : Function.Injective c := fun _ _ e => congrFun e 0
  have h0 (s : Fin (d+1) → J) : 0 ≤ selectProb q f s :=
    sum_nonneg fun b _ => mul_nonneg (hq0 b) (prod_nonneg (fun t _ => hf0 _ t _))
  let u := fun s => selectProb q f s * (1 - R s)
  have he : (∑ s, u s) = 1 - ∑ s, selectProb q f s * R s := by
    simp only [u,mul_sub,mul_one,sum_sub_distrib,select_mass q f hq hf]
  rw [← he]
  have h := sum_le_sum_of_subset_of_nonneg (f := u) (subset_univ (univ.image c))
    (fun s _ _ => mul_nonneg (h0 s) (sub_nonneg.mpr (hR s)))
  rw [sum_image hi.injOn] at h
  exact h

theorem price_conversion {v g E m D r y : ℝ}
    (hv : 0 ≤ v) (hm : 0 < m) (hd : 0 < D) (hE : 1 ≤ E) (hD : E ≤ D/m)
    (hy : 0 ≤ y) (hb : 1 - y - v ≤ g * (1 - 1/m)) (hr : y/E ≤ 1-r) :
    r - v ≤ 1 - (m - (m-1)*g)/D := by
  have he := zero_lt_one.trans_le hE
  have h1 : m / D ≤ 1 / E := by
    rw [div_le_div_iff₀ hd he,one_mul,mul_comm]
    exact (le_div_iff₀ hm).mp hD
  have h2 : m / D * y ≤ 1-r := by
    apply le_trans _ hr
    simpa only [div_eq_mul_inv,mul_comm,mul_one,one_mul] using mul_le_mul_of_nonneg_right h1 hy
  have h3 : m / D ≤ 1 := le_trans h1 (one_div_le_one_div_of_le zero_lt_one hE |>.trans (by simp))
  have h4 := mul_le_mul_of_nonneg_left hb (div_nonneg hm.le hd.le)
  have heq : m/D * (g * (1-1/m)) = (m-1)*g/D := by field_simp
  rw [heq] at h4
  simp only [div_eq_mul_inv] at h2 h3 h4 ⊢
  linarith [mul_le_mul_of_nonneg_right h3 hv]

end Coordination


/-- The nonconstant branch of the finite-seed transfer bound. The other branch
    chooses a lowest-risk specialist deterministically. -/
theorem seed_transfer {J B : Type} [Fintype J] [Fintype B] [AddCommGroup J]
    (a : J → B) (d : ℕ) (hne : ∀ b, 0 < loadSize a b)
    (v : J → ℝ) (hv : ∀ j, 0 ≤ v j)
    (g : ℝ) (hg : 0 ≤ g) (R : J → (Fin (d+1) → J) → ℝ)
    (hR : ∀ i s, R i s ≤ 1) (diag : ∀ i, R i (fun _ => i) ≤ v i)
    (trans : ∀ i j, R i (fun _ => j) ≤ v j + g) :
    let D := ∑ b, (loadSize a b : ℝ)^(d+1)
    let m : ℝ := Fintype.card J
    ∃ (q : B → ℝ) (f : B → Fin (d+1) → J → ℝ),
      (∀ b, 0 ≤ q b) ∧ (∑ b, q b) = 1 ∧
      (∀ b t j, 0 ≤ f b t j) ∧ (∀ b t, (∑ j, f b t j) = 1) ∧
      ∀ i, (∑ s, selectProb q f s * R i s) - v i ≤ 1 - (m-(m-1)*g)/D := by
  intro D m
  obtain ⟨p,hp0,hp,hr⟩ := cell_lottery v (fun i j => R i (fun _ => j)) g hg diag trans
  obtain ⟨c,hc,hcost⟩ := reassign a d p hp
  have hne' (b) : 0 < loadSize c b := by rw [hc]; exact hne b
  let E := ∑ j, (loadSize c (c j) : ℝ)^d * p j
  obtain ⟨hE,q,f,hq0,hq,hf0,hf,hmatch⟩ := implement_weighted c d hne' p hp0 hp
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < D := by
    have h := (le_div_iff₀ hm).mp (show E ≤ D / m from hcost)
    exact lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hE) hm) h
  refine ⟨q,f,hq0,hq,hf0,hf,?_⟩
  intro i
  let y := ∑ j, p j * (1 - R i (fun _ => j))
  have hy : 0 ≤ y :=
    sum_nonneg (fun j _ => mul_nonneg (hp0 j) (sub_nonneg.mpr (hR i _)))
  have hb : 1 - y - v i ≤ g * (1 - 1/m) := by
    unfold y
    simpa only [mul_sub,mul_one,sum_sub_distrib,hp,sub_sub_cancel] using hr i
  apply price_conversion (hv i) hm hd hE hcost hy hb
  have h := consistent_success q f hq0 hq hf0 hf (R i) (hR i)
  rw [show y / E = ∑ j, matched q f j * (1 - R i (fun _ => j)) from ?_]
  · exact h
  · unfold y
    rw [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl (fun j _ => by rw [hmatch,div_eq_mul_inv,mul_right_comm])

end Active

#print axioms Active.collect_groups
#print axioms Active.bill_average
#print axioms Active.reassign
#print axioms Active.implement_weighted
#print axioms Active.select_mass
#print axioms Active.consistent_success
#print axioms Active.price_conversion
#print axioms Active.seed_transfer
