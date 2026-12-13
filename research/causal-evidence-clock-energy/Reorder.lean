import Prefix

noncomputable section
namespace Pace
open Finset

theorem prepend_strict {c : Clock} (s w : List ℝ) (hg : good (s++w))
    (hs : flat c w < full c w) : flat c (s++w) < full c (s++w) := by
  induction s with
  | nil => exact hs
  | cons x s ih =>
    rw [List.cons_append] at hg ⊢
    obtain ⟨hx,hr⟩ := good_cons.mp hg
    rw [full_cons]
    exact (flat_le_step c hx hr).trans_lt (add_lt_add_right (ih hr) _)

theorem discordant {w : List ℝ} {f : ℝ → ℝ} {n : ℕ} {D : ℝ}
    (hn : 3 ≤ n) (hl : w.length = n) (hs : w.sum = D)
    (hp : (w.map f).prod < (f (D/n))^n) :
    ∃ y z : ℝ, y ∈ w ∧ z ∈ w ∧ y ≠ z := by
  classical
  by_contra he
  obtain ⟨a,ha⟩ : ∃ a, a ∈ w := List.exists_mem_of_ne_nil w (by
    intro hw
    simp [hw] at hl
    omega)
  have heq : w = List.replicate n a := List.eq_replicate_iff.mpr
    ⟨hl,fun x hx => by by_contra h; exact he ⟨x,a,hx,ha,h⟩⟩
  rw [heq,List.sum_replicate,nsmul_eq_mul] at hs
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : D/(n:ℝ) = a := by rw [← hs]; field_simp
  rw [heq,List.map_replicate,List.prod_replicate,hv] at hp
  exact (lt_irrefl _ hp)

theorem bury_pair {w : List ℝ} {y z : ℝ} (hn : 3 ≤ w.length)
    (hy : y ∈ w) (hz : z ∈ w) (hne : y ≠ z) :
    ∃ x : ℝ, ∃ r : List ℝ, w.Perm (x::(r++[y,z])) := by
  classical
  have hz' : z ∈ w.erase y := (List.mem_erase_of_ne hne.symm).mpr hz
  have h := (List.perm_cons_erase hy).trans ((List.perm_cons_erase hz').cons y)
  generalize (w.erase y).erase z = r at h
  have hl := h.length_eq
  cases r with
  | nil => simp at hl; omega
  | cons x r =>
    refine ⟨x,r,?_⟩
    have he : ([y,z]++(x::r)).Perm ((x::r)++[y,z]) := List.perm_append_comm
    exact h.trans he

theorem strict_reorder (c : Clock) {f : ℝ → ℝ} (hf : Prob f)
    (hit : ∀ x : ℝ, 0 < x → f x < 1) {w : List ℝ} {n : ℕ} {D : ℝ}
    (hw : good w) (hn : 3 ≤ n) (hl : w.length = n) (hs : w.sum = D)
    (hp : (w.map f).prod < (f (D/n))^n) :
    ∃ u : List ℝ, w.Perm u ∧ envelope c f u < full c w := by
  obtain ⟨y,z,hy,hz,hne⟩ := discordant hn hl hs hp
  obtain ⟨x,r,hm⟩ := bury_pair (by omega) hy hz hne
  refine ⟨x::(r++[y,z]),hm,?_⟩
  have hg : good (x::(r++[y,z])) := fun _ hi => hw _ (hm.mem_iff.mpr hi)
  obtain ⟨hx,hr⟩ := good_cons.mp hg
  rw [show full c w = full c (x::(r++[y,z])) from (hm.map (cost c)).sum_eq]
  exact saving_strict c hf hx (hit x hx) hr
    (prepend_strict r [y,z] hr (pair_strict c (hw y hy) (hw z hz) hne))

/-- Any finite mixture of full preallocated schedules that beats the uniform
    miss rate admits a strictly cheaper mixture of legal causal plans, keeping
    each seed's own miss rate and peak energy. -/
theorem strict_lottery {ι : Type} [Fintype ι] (c : Clock) {f : ℝ → ℝ} (hf : Prob f)
    (hit : ∀ x : ℝ, 0 < x → f x < 1) {n : ℕ} {D : ℝ} (hn : 3 ≤ n)
    (q : ι → ℝ) (w : ι → List ℝ) (hq : ∀ i, 0 ≤ q i) (hm : ∑ i, q i = 1)
    (hw : ∀ i, good (w i)) (hl : ∀ i, (w i).length = n) (hs : ∀ i, (w i).sum = D)
    (hp : ∑ i, q i * ((w i).map f).prod < (f (D/n))^n) :
    ∃ T : ι → Plan, (∀ i, legal (T i) ∧ (word (T i)).length = n ∧
      (word (T i)).sum = D ∧ failure f (T i) = ((w i).map f).prod ∧ peak c (T i) = full c (w i)) ∧
      ∑ i, q i * energy c f (T i) < ∑ i, q i * full c (w i) := by
  classical
  have he : ∑ i, q i * ((w i).map f).prod < ∑ i, q i * (f (D/n))^n := by
    rw [← sum_mul,hm,one_mul]
    exact hp
  obtain ⟨j,hj,hj'⟩ := exists_lt_of_sum_lt he
  have hj0 : 0 < q j := lt_of_le_of_ne (hq j) (by intro h; rw [← h,zero_mul,zero_mul] at hj'; exact (lt_irrefl _ hj'))
  obtain ⟨u,hu,hgu⟩ := strict_reorder c hf hit (hw j) hn (hl j) (hs j)
    (lt_of_mul_lt_mul_left hj' (hq j))
  let r := fun i => if i=j then u else w i
  have hr : ∀ i, (w i).Perm (r i) := by
    intro i
    unfold r
    split
    · subst i; exact hu
    · exact List.Perm.refl _
  have hg : ∀ i, good (r i) := fun i _ hi => hw i _ ((hr i).mem_iff.mpr hi)
  have hc : ∀ i, full c (r i) = full c (w i) := fun i => ((hr i).map (cost c)).sum_eq.symm
  refine ⟨fun i => adapt (r i),?_,?_⟩
  · intro i
    rw [adapt_word,failure_word,adapt_word,(adapt_exact c f _ (hg i)).2,hc i]
    exact ⟨adapt_legal c _ (hg i),(hr i).length_eq.symm.trans (hl i),
      (hr i).sum_eq.symm.trans (hs i),((hr i).map f).prod_eq.symm,rfl⟩
  · apply sum_lt_sum
    · intro i _
      rw [(adapt_exact c f _ (hg i)).1,← hc i]
      apply mul_le_mul_of_nonneg_left _ (hq i)
      apply sub_nonneg.mp
      rw [saving_exact]
      exact saving_nonneg c hf _ (hg i)
    · refine ⟨j,hj,?_⟩
      rw [(adapt_exact c f _ (hg j)).1]
      apply mul_lt_mul_of_pos_left _ hj0
      simpa [r] using hgu

end Pace
#print axioms Pace.prepend_strict
#print axioms Pace.discordant
#print axioms Pace.bury_pair
#print axioms Pace.strict_reorder
#print axioms Pace.strict_lottery
