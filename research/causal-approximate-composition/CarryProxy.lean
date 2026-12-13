import CarryEconomy

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {q p : Law I} {c : I → ℝ} {b : ℝ} {h : M → I}

/-- The writer is determined by the threshold list, not by a particular
source, requested floor, or bill. -/
def CeilingMap (h : M → I) (f : I → M) :=
  (∀ x, x ≤ h (f x)) ∧ (∀ x m, x ≤ h m → h (f x) ≤ h m)

theorem choose_ceiling (full : ∀ x, 0 < q.p x) (a : Hits q p c b h) :
    ∃ f, CeilingMap h f := by
  obtain ⟨g,d,_⟩ := assign full a
  have r (x : I) : ∃ m, x ≤ h m ∧ ∀ j, x ≤ h j → h m ≤ h j := by
    let U := univ.filter fun m => x ≤ h m
    have v : U.Nonempty := ⟨g x,mem_filter.mpr ⟨mem_univ _,d x⟩⟩
    obtain ⟨m,u,w⟩ := exists_min_image U h v
    exact ⟨m,(mem_filter.mp u).2,fun j k => w _ (mem_filter.mpr ⟨mem_univ _,k⟩)⟩
  choose f r using r
  exact ⟨f,fun x => (r x).1,fun x => (r x).2⟩

omit [Fintype M] in
theorem ceiling_bond (o : Monotone c) (a : Hits q p c b h) {f : I → M}
    (g : CeilingMap h f) {x y : I} (w : 0 < bond q p x y) :
    c (h (f x)) ≤ c y + b := by
  obtain ⟨m,k,v⟩ := reach a w
  exact (o (g.2 x m k)).trans v

theorem ceiling_reader (o : Monotone c) (full : ∀ x, 0 < q.p x)
    (a : Hits q p c b h) {f : I → M} (g : CeilingMap h f) :
    ∃ G : Channel M I, Safe c b (pureLaw ∘ f) G ∧ outputLaw q (pureLaw ∘ f) G = p := by
  let K := quantiles q p
  refine ⟨regroup q f K,?_,?_⟩
  · intro x m y z u
    have w := (pure_pos (f x) m).mp z
    have e : 0 < (push q f).p m := (push_pos _ _ _).mpr ⟨x,full _,w⟩
    obtain ⟨i,v,l,r⟩ := regroup_support e u
    have t := mul_pos l r
    change 0 < q.p i * (quantiles q p i).p y at t
    rw [joint_quantile] at t
    have k := ceiling_bond o a g t
    rw [v,← w] at k
    exact (o (g.1 x)).trans k
  · rw [outputLaw,← mix_assoc]
    exact (regroup_law q f K).trans (quantile_output q p)

def NamesFor (M : Type) (t : Law I) :=
  ∃ h : M → I, ∀ x, 0 < t.p x → ∃ m, h m = x

omit [Fintype M] in
theorem proxy_bounds (o : StrictMono c) (a : Hits q p c 0 h)
    {f : I → M} (g : CeilingMap h f) :
    NamesFor M (push q (h ∘ f)) ∧
    ∀ i, cdf p i ≤ cdf (push q (h ∘ f)) i ∧ cdf (push q (h ∘ f)) i ≤ cdf q i := by
  refine ⟨⟨h,fun x v => ?_⟩,fun i => ⟨?_,?_⟩⟩
  · obtain ⟨y,_,e⟩ := (push_pos _ _ _).mp v
    exact ⟨f y,e⟩
  · by_cases w : 0 < cdf p i
    · obtain ⟨m,r,u⟩ := a i w
      have k : h m ≤ i := o.le_iff_le.mp (by simpa using r)
      apply u.trans
      rw [← low_value,← low_value,push_test]
      apply val_mono
      intro x
      by_cases d : x ≤ h m
      · simp [low,d,(g.2 x m d).trans k]
      · simpa [low,d] using (low_range i (h (f x))).1
    · exact (le_of_not_gt w).trans (cdf_nn _ _)
  · rw [← low_value,← low_value,push_test]
    apply val_mono
    intro x
    by_cases d : h (f x) ≤ i
    · simp [low,d,(g.1 x).trans d]
    · simpa [low,d] using (low_range i x).1

omit [Fintype M] in
theorem proxy_lower (o : Monotone c) (t : Law I) (g : NamesFor M t)
    (a : ∀ i, cdf p i ≤ cdf t i ∧ cdf t i ≤ cdf q i) :
    ∃ h : M → I, Hits q p c 0 h := by
  obtain ⟨h,e⟩ := g
  refine ⟨h,fun i v => ?_⟩
  let S := univ.filter fun x => x ≤ i ∧ 0 < t.p x
  obtain ⟨x,u,k⟩ := (cdf_witness t i).mp (v.trans_le (a i).1)
  have w : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,u,k⟩⟩
  let y := S.max' w
  have r := (mem_filter.mp (show y ∈ S from max'_mem _ _)).2
  obtain ⟨m,d⟩ := e _ r.2
  refine ⟨m,by simpa [d] using o r.1,?_⟩
  rw [d]
  apply (a i).1.trans
  apply le_trans _ (a y).2
  rw [← low_value,← low_value]
  apply val_support_le
  intro j l
  by_cases b : j ≤ i
  · have z : j ≤ y := le_max' S j (mem_filter.mpr ⟨mem_univ _,b,l⟩)
    simp [low,b,z]
  · simpa [low,b] using (low_range y j).1

theorem width_proxy {C : Law I → Prop} (o : StrictMono c) (full : ∀ x, 0 < q.p x)
    (a : FloorLaw C q p) :
    Feasible q c 0 C M ↔
      ∃ t : Law I, NamesFor M t ∧ ∀ i, cdf p i ≤ cdf t i ∧ cdf t i ≤ cdf q i := by
  constructor
  · rintro ⟨F,G,g,u⟩
    obtain ⟨h,w⟩ := names_needed o.monotone g (a.least _ u)
    obtain ⟨f,r⟩ := choose_ceiling full w
    exact ⟨_,proxy_bounds o w r⟩
  · rintro ⟨t,k,v⟩
    obtain ⟨h,w⟩ := proxy_lower o.monotone t k v
    obtain ⟨f,G,g,u⟩ := names_suffice o.monotone full w
    exact ⟨pureLaw ∘ f,G,g,u.symm ▸ a.meets⟩

theorem support_iff (t : Law I) :
    NamesFor M t ↔ (univ.filter fun i => 0 < t.p i).card ≤ Fintype.card M := by
  let S := univ.filter fun i => 0 < t.p i
  constructor
  · rintro ⟨f,u⟩
    have s : S ⊆ univ.image f := by
      intro i w
      obtain ⟨m,r⟩ := u i (mem_filter.mp w).2
      exact mem_image.mpr ⟨m,mem_univ _,r⟩
    exact (card_le_card s).trans (card_image_le.trans_eq (card_univ))
  · intro k
    change S.card ≤ _ at k
    rw [← Fintype.card_coe] at k
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le k
    refine ⟨Function.extend e (fun x : S => x.1) (fun _ => topI t),fun x u => ?_⟩
    let y : S := ⟨x,mem_filter.mpr ⟨mem_univ _,u⟩⟩
    exact ⟨e y,e.injective.extend_apply _ _ y⟩

/-- One-sided Kolmogorov approximation of a proxy, not of the actual
decoded law. The latter may have full support. -/
theorem kolmogorov {δ : ℝ} (a : 0 ≤ δ) (d : δ ≤ 1)
    (o : StrictMono c) (full : ∀ x, 0 < q.p x) :
    Feasible q c 0 (fun r => tv (⟨r,q⟩ : Pair I) ≤ δ) M ↔
      ∃ t : Law I, (univ.filter fun i => 0 < t.p i).card ≤ Fintype.card M ∧
        ∀ i, cdf q i - δ ≤ cdf t i ∧ cdf t i ≤ cdf q i := by
  have g : FloorLaw (fun r => tv (⟨r,q⟩ : Pair I) ≤ δ) q (trim q a d) :=
    ⟨by simpa [tv,tail,pp] using a,trim_allowed q a d,fun _ h => trim_required a d h⟩
  rw [width_proxy o full g]
  apply exists_congr
  intro t
  rw [support_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply and_congr_left
  intro _
  by_cases k : i = topI q
  · rw [k,cdf_top,cdf_top,cdf_top]
    exact iff_of_true le_rfl (by linarith)
  · rw [trim_prefix a d k,pp,max_le_iff]
    exact and_iff_left (cdf_nn _ _)

end Carry

#print axioms Carry.choose_ceiling
#print axioms Carry.ceiling_bond
#print axioms Carry.ceiling_reader
#print axioms Carry.proxy_bounds
#print axioms Carry.proxy_lower
#print axioms Carry.width_proxy
#print axioms Carry.support_iff
#print axioms Carry.kolmogorov
