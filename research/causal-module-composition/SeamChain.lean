import SeamInterval

open Finset
open scoped Classical
noncomputable section
namespace Seam

variable {M : Type} [Fintype M] {n : ℕ}

/-- For every used code, the maximum old level on its writing support.
An unused code is assigned the supplied default, which cannot affect any price. -/
def PeakLabel (F : Channel (Fin n) M) (t : M → Fin n) : Prop :=
  (∀ r m, 0 < F.p r m → r ≤ t m) ∧
  ∀ m, (∃ r, 0 < F.p r m) → 0 < F.p (t m) m

theorem max_label (F : Channel (Fin n) M) (r₀ : Fin n) : ∃ t, PeakLabel F t := by
  have h (m : M) : ∃ v : Fin n, (∀ r, 0 < F.p r m → r ≤ v) ∧
      ((∃ r, 0 < F.p r m) → 0 < F.p v m) := by
    by_cases pos : ∃ r, 0 < F.p r m
    · obtain ⟨r,hr⟩ := pos
      obtain ⟨v,hv,hmax⟩ := exists_max_image (univ.filter fun s => 0 < F.p s m) id
        ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
      refine ⟨v,fun u hu => hmax u (mem_filter.mpr ⟨mem_univ _,hu⟩),?_⟩
      exact fun _ => (mem_filter.mp hv).2
    exact ⟨r₀,fun r hr => False.elim (pos ⟨r,hr⟩),fun hh => False.elim (pos hh)⟩
  choose t ht hpos using h
  exact ⟨t,fun r m => ht m r,hpos⟩

def tierPlant (p : Mass n) (full : ∀ i, 0 < p.p i) :
    Kernel Unit (Unit × Fin n) Unit where
  p _ z := p.p z.2
  nn _ z := p.nn z.2
  norm _ := by simp [Fintype.sum_prod_type,p.total]
  ok _ := True
  loss _ := 0
  peak _ z _ := z.2.val
  empty _ z _ e := False.elim ((full z.2).ne' e)

def paidMass (p : Mass n) (F : Channel (Fin n) M) (G : Channel M (Fin n)) (j : Fin n) :=
  ∑ m, labelMass p F m * G.p m j

theorem paid_norm (p : Mass n) (F : Channel (Fin n) M) (G : Channel M (Fin n)) :
    ∑ j, paidMass p F G j = 1 := by
  unfold paidMass
  rw [sum_comm]
  simp only [← mul_sum,G.rows,mul_one,label_total]

theorem tier_variation (p : Mass n) (full : ∀ i, 0 < p.p i) (F : Channel (Fin n) M)
    (G : Channel M (Fin n)) (i : Unit) :
    variation (redraw (tierPlant p full) F G i) ((tierPlant p full).p i) =
      variation (paidMass p F G) p.p := by
  rw [← delivered_redraw]
  simp [variation,Fintype.sum_prod_type,delivered,grouped,tierPlant,paidMass,labelMass]

theorem tier_safe (p : Mass n) (full : ∀ i, 0 < p.p i) (F : Channel (Fin n) M)
    (G : Channel M (Fin n)) :
    LedgerSafe (tierPlant p full) F G ↔
      ∀ m s, 0 < G.p m s → ∀ r, 0 < F.p r m → r ≤ s := by
  constructor
  · exact fun h m s hs r hr => (h m s hs r hr () () (full r)).2 ()
  · exact fun h m s hs r hr _ _ _ => ⟨full s,fun _ => h m s hs r hr⟩

def TierPrice (p : Mass n) (full : ∀ i, 0 < p.p i) (F : Channel (Fin n) M) (e : ℝ) :=
  ContextMargin (freeGate Unit (Fin n) Unit) (decoded (tierPlant p full) F Set.univ)
    {tierPlant p full} e

theorem tier_price (p : Mass n) (full : ∀ i, 0 < p.p i) (F : Channel (Fin n) M) (e : ℝ) :
    TierPrice p full F e ↔ ∃ G : Channel M (Fin n),
      (∀ m s, 0 < G.p m s → ∀ r, 0 < F.p r m → r ≤ s) ∧ variation (paidMass p F G) p.p ≤ e := by
  rw [TierPrice,price_iff _ (fun _ => trivial)]
  simp only [tier_safe,tier_variation,forall_const]

theorem tier_limit (p : Mass n) (F : Channel (Fin n) M) (t : M → Fin n)
    (ht : PeakLabel F t) (G : Channel M (Fin n))
    (safe : ∀ m s, 0 < G.p m s → ∀ r, 0 < F.p r m → r ≤ s) (k : ℕ) :
    (∑ j : Fin n, if j.val < k then paidMass p F G j else 0) ≤ below (imageMass p F t) k := by
  rw [image_below]
  simp only [paidMass,ite_sum_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro m _
  by_cases lo : (t m).val < k
  · rw [ite_eq_left lo]
    apply le_trans _ (show ∑ j, labelMass p F m * G.p m j ≤ labelMass p F m by
      rw [← mul_sum,G.rows,mul_one])
    refine sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (label_nn _ _ _) (G.nn _ _)
  rw [ite_eq_right lo]
  apply le_of_eq
  apply sum_eq_zero
  intro j _
  split
  · rename_i h
    rcases (G.nn m j).eq_or_lt with e|e
    · rw [← e,mul_zero]
    have z : labelMass p F m = 0 := by
      apply sum_eq_zero
      intro r _
      have h' : F.p r m = 0 := by
        refine le_antisymm (le_of_not_gt fun hp => ?_) (F.nn _ _)
        have le := safe m j e (t m) (ht.2 m ⟨r,hp⟩)
        exact lo (lt_of_le_of_lt le h)
      rw [h',mul_zero]
    rw [z,zero_mul]
  · rfl

theorem tier_lower (p : Mass n) (F : Channel (Fin n) M) (t : M → Fin n)
    (ht : PeakLabel F t) (G : Channel M (Fin n))
    (safe : ∀ m s, 0 < G.p m s → ∀ r, 0 < F.p r m → r ≤ s) (k : ℕ) :
    below p k - below (imageMass p F t) k ≤ variation (paidMass p F G) p.p := by
  have h := test_le_variation p.p (paidMass p F G) (fun j => if j.val < k then 1 else 0)
    (fun j => by split <;> norm_num)
  simp only [mul_ite,mul_one,mul_zero] at h
  have g := covered_exact p.p (paidMass p F G) p.total
  rw [covered_symm] at g
  exact (sub_le_sub_left (tier_limit p F t ht G safe k) (below p k)).trans
    (h.trans (by linarith [covered_exact (paidMass p F G) p.p (paid_norm p F G)]))

/-- Exact universal hard-resource error from all threshold deficits.
The same decoder works at every threshold. -/
theorem tier_formula (p : Mass n) (full : ∀ i, 0 < p.p i) (F : Channel (Fin n) M)
    (t : M → Fin n) (ht : PeakLabel F t) (e : ℝ) :
    TierPrice p full F e ↔ ∀ k : Fin n, below p k.val - below (imageMass p F t) k.val ≤ e := by
  rw [tier_price]
  constructor
  · rintro ⟨G,h,g⟩ k
    exact (tier_lower p F t ht G h k.val).trans g
  intro gap
  have pos : 0 < n := by
    by_contra! eq
    have hz : n = 0 := by omega
    have z := p.total
    subst n
    simp at z
  have nn : 0 ≤ e := by simpa [below_zero] using gap ⟨0,pos⟩
  let q := imageMass p F t
  let G : Channel M (Fin n) :=
    { p := fun m j => (transport q p e nn).p (t m) j
      nn := fun m j => (transport q p e nn).nn (t m) j
      rows := fun m => (transport q p e nn).rows (t m) }
  refine ⟨G,?_,?_⟩
  · exact fun m s h r hr => (ht.1 r m hr).trans
      (transport_order q p nn gap (i := t m) (j := s) h)
  have he : paidMass p F G = fun j => ∑ i, q.p i * (transport q p e nn).p i j :=
    funext fun j => (image_pay p F t (fun i => (transport q p e nn).p i j)).symm
  rw [he]
  exact transport_exact q p nn

end Seam

#print axioms Seam.max_label
#print axioms Seam.paid_norm
#print axioms Seam.tier_variation
#print axioms Seam.tier_safe
#print axioms Seam.tier_price
#print axioms Seam.tier_limit
#print axioms Seam.tier_lower
#print axioms Seam.tier_formula
