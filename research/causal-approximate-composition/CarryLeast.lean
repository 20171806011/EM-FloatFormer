import CarryQuadratic

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {q p r : Law I} {u c : I → ℝ} {b : ℝ} {h : M → I}

theorem profile_contact (g : Minimal q p u) (full : ∀ i, 0 < q.p i) (z : ℝ) :
    let e := profile (⟨p,q⟩ : Pair I) z
    e = 0 ∨ e = 1-z ∨ ∃ i, cdf p i = u i ∧ e = 1-u i-z*(1-cdf q i) := by
  let f (i : I) := p.p i / q.p i
  let A : Pair I := ⟨p,q⟩
  have w : profile A z = value p (reject A 1 z) - z*value q (reject A 1 z) := by
    simpa [A,profile] using (reward_eq A 1 z).symm
  have Y (i : I) (l : z < f i) : reject A 1 z i = 1 := by
    simp [reject,A,(lt_div_iff₀ (full i)).mp l]
  have N (i : I) (l : f i ≤ z) : reject A 1 z i = 0 := by
    simp [reject,A,not_lt.mpr ((div_le_iff₀ (full i)).mp l)]
  let L := univ.filter fun i => f i ≤ z
  let R := univ.filter fun i => z < f i
  by_cases a : L.Nonempty
  · by_cases d : R.Nonempty
    · let i := L.max' a
      let j := R.min' d
      have x : f i ≤ z := (mem_filter.mp (max'_mem L a)).2
      have y : z < f j := (mem_filter.mp (min'_mem R d)).2
      have k (l : I) (r : i < l) : z < f l := lt_of_not_ge fun t =>
        r.not_ge (le_max' L l (mem_filter.mpr ⟨mem_univ _,t⟩))
      have near (l : I) (r : i < l) : j ≤ l :=
        min'_le R l (mem_filter.mpr ⟨mem_univ _,k l r⟩)
      have e := kink_contact g full (x.trans_lt y) near
      have h : reject A 1 z = high i := by
        funext l
        rcases le_or_gt l i with l'|l'
        · simp [high,low,l',N l ((ratio_order g full l').trans x)]
        · simp [high,low,l'.not_ge,Y l (k l l')]
      right; right
      refine ⟨i,e,w.trans ?_⟩
      rw [h,high_value,high_value,e]
    · have v : reject A 1 z = fun _ => 0 := by
        funext i
        exact N _ (le_of_not_gt fun r => d ⟨i,mem_filter.mpr ⟨mem_univ _,r⟩⟩)
      left
      exact w.trans (by rw [v,val_const,val_const]; ring)
  · have v : reject A 1 z = fun _ => 1 := by
      funext i
      exact Y _ (lt_of_not_ge fun r => a ⟨i,mem_filter.mpr ⟨mem_univ _,r⟩⟩)
    right; left
    exact w.trans (by rw [v,val_const,val_const]; ring)

theorem minimum_curve (g : Minimal q p u) (full : ∀ i, 0 < q.p i)
    (k : beneath r u) : Weaker (⟨p,q⟩ : Pair I) (⟨r,q⟩ : Pair I) := by
  intro z _
  rcases profile_contact g full z with w|w|⟨i,_,w⟩
  · rw [w]; exact profile_nonneg _ _
  · rw [w]
    exact (pp_large _).trans (tail_floor (⟨r,q⟩ : Pair I) 1 z)
  · rw [w]
    have v := reward_le (⟨r,q⟩ : Pair I) 1 z (high i) (high_range i)
    change 1*value r (high i) - z*value q (high i) ≤ _ at v
    rw [high_value,high_value] at v
    exact le_trans (by linarith [k i] : 1-u i-z*(1-cdf q i) ≤ 1*(1-cdf r i)-z*(1-cdf q i)) v

def available (q : Law I) (c : I → ℝ) (b : ℝ) (h : M → I) (i : I) :=
  insert (0:ℝ) ((univ.filter fun m => c (h m) ≤ c i + b).image (cdf q ∘ h))

def capacity (q : Law I) (c : I → ℝ) (b : ℝ) (h : M → I) (i : I) :=
  (available q c b h i).max' (insert_nonempty _ _)

theorem cap_source (q : Law I) (c : I → ℝ) (b : ℝ) (h : M → I) (i : I) :
    capacity q c b h i = 0 ∨
      ∃ m, c (h m) ≤ c i+b ∧ capacity q c b h i = cdf q (h m) := by
  have v : capacity q c b h i ∈ available q c b h i := max'_mem _ _
  rcases mem_insert.mp v with w|w
  · exact Or.inl w
  obtain ⟨m,k,r⟩ := mem_image.mp w
  exact Or.inr ⟨m,(mem_filter.mp k).2,r.symm⟩

theorem capacity_iff : beneath p (capacity q c b h) ↔ Hits q p c b h := by
  constructor
  · intro g i w
    rcases cap_source q c b h i with e | ⟨m,k,r⟩
    · exact False.elim (w.not_ge ((g i).trans_eq e))
    · exact ⟨m,k,(g i).trans_eq r⟩
  · intro g i
    by_cases w : 0 < cdf p i
    · obtain ⟨m,k,l⟩ := g i w
      exact l.trans (le_max' (available q c b h i) (cdf q (h m)) (mem_insert_of_mem (mem_image.mpr
        ⟨m,mem_filter.mpr ⟨mem_univ _,k⟩,rfl⟩)))
    · exact (le_of_not_gt w).trans (le_max' (available q c b h i) 0 (mem_insert_self _ _))

theorem shared_thresholds (o : Monotone c) {F : Channel I M}
    (ends : ∀ x m, 0 < (F x).p m → x ≤ h m ∧ 0 < (F (h m)).p m)
    {G : Channel M I} (g : Safe c b F G) (q : Law I) :
    beneath (outputLaw q F G) (capacity q c b h) := by
  apply capacity_iff.mpr
  intro i d
  obtain ⟨x,k,y,v,w⟩ := last_sender q (follow F G) i d
  obtain ⟨m,l,z⟩ := (mix_pos _ _ _).mp w
  obtain ⟨e,f⟩ := ends x m l
  exact ⟨m,(g _ _ _ f z).trans (add_le_add (o v) (le_refl _)),k.trans (cdf_mono q e)⟩

theorem best_thresholds (o : Monotone c) (full : ∀ i, 0 < q.p i)
    (w : ∃ r : Law I, Hits q r c b h) :
    ∃ (f : I → M) (G : Channel M I), CeilingMap h f ∧
      Safe c b (pureLaw ∘ f) G ∧
      Minimal q (outputLaw q (pureLaw ∘ f) G) (capacity q c b h) ∧
      ∀ r, Hits q r c b h →
        Weaker (⟨outputLaw q (pureLaw ∘ f) G,q⟩ : Pair I) (⟨r,q⟩ : Pair I) := by
  obtain ⟨r,k⟩ := w
  obtain ⟨p,g⟩ := energy_min q (u := capacity q c b h) ⟨r,capacity_iff.mpr k⟩
  have a := capacity_iff.mp g.1
  obtain ⟨f,v⟩ := choose_ceiling full a
  obtain ⟨G,s,d⟩ := ceiling_reader o full a v
  refine ⟨f,G,v,s,?_,?_⟩
  · rw [d]; exact g
  · rw [d]; exact fun _ u => minimum_curve g full (capacity_iff.mpr u)

/-- The old writer may be random. One new deterministic writer and one
reader, at the same width, dominate its entire legal decoder family. -/
theorem common_best (o : Monotone c) (full : ∀ i, 0 < q.p i)
    (F : Channel I M) (w : ∃ G, Safe c b F G) :
    ∃ (f : I → M) (G : Channel M I), Safe c b (pureLaw ∘ f) G ∧
      ∀ K, Safe c b F K → Weaker (⟨outputLaw q (pureLaw ∘ f) G,q⟩ : Pair I)
        (⟨outputLaw q F K,q⟩ : Pair I) := by
  obtain ⟨h,u⟩ := threshold_names F q
  obtain ⟨K,k⟩ := w
  obtain ⟨f,G,_,g,_,r⟩ := best_thresholds o full
    ⟨_,capacity_iff.mp (shared_thresholds o u k q)⟩
  exact ⟨f,G,g,fun _ l => r _ (capacity_iff.mp (shared_thresholds o u l q))⟩

/-- Public disclosure *after* writing is redundant if it changes only
the downward-closed statistical objective, not the law, costs or slack.
Both writer and reader may be redesigned. -/
theorem late_free {T : Type} [Nonempty T] (o : Monotone c) (full : ∀ i, 0 < q.p i)
    (C : T → Law I → Prop)
    (down : ∀ t (p r : Law I), Weaker (⟨p,q⟩ : Pair I) (⟨r,q⟩ : Pair I) →
      C t r → C t p) :
    LateReader (fun _ : T => q) (fun _ => c) (fun _ => b) C M ↔
      ∃ (f : I → M) (G : Channel M I), Safe c b (pureLaw ∘ f) G ∧
        ∀ t, C t (outputLaw q (pureLaw ∘ f) G) := by
  constructor
  · rintro ⟨F,K,w⟩
    obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
    obtain ⟨f,G,g,k⟩ := common_best o full F ⟨K t₀,(w t₀).1⟩
    exact ⟨f,G,g,fun t => down _ _ _ (k _ (w t).1) (w t).2⟩
  · rintro ⟨f,G,g,k⟩
    exact ⟨pureLaw ∘ f,fun _ => G,fun t => ⟨g,k t⟩⟩

theorem price_formula (g : Minimal q p u) (full : ∀ i, 0 < q.p i) (z a : ℝ) :
    profile (⟨p,q⟩ : Pair I) z ≤ a ↔
      0 ≤ a ∧ 1-z ≤ a ∧ ∀ i, 1-u i-z*(1-cdf q i) ≤ a := by
  constructor
  · intro k
    refine ⟨(profile_nonneg _ _).trans k,(pp_large _).trans ((tail_floor _ _ _).trans k),?_⟩
    intro i
    have v := reward_le (⟨p,q⟩ : Pair I) 1 z (high i) (high_range i)
    change 1*value p (high i) - z*value q (high i) ≤ _ at v
    rw [high_value,high_value] at v
    exact le_trans (by linarith [g.1 i] :
      1-u i-z*(1-cdf q i) ≤ 1*(1-cdf p i)-z*(1-cdf q i)) (v.trans k)
  · rintro ⟨a,d,r⟩
    rcases profile_contact g full z with w|w|⟨i,_,w⟩
    · exact w.le.trans a
    · exact w.le.trans d
    · exact w.le.trans (r i)

end Carry

#print axioms Carry.profile_contact
#print axioms Carry.minimum_curve
#print axioms Carry.cap_source
#print axioms Carry.capacity_iff
#print axioms Carry.shared_thresholds
#print axioms Carry.best_thresholds
#print axioms Carry.common_best
#print axioms Carry.late_free
#print axioms Carry.price_formula
