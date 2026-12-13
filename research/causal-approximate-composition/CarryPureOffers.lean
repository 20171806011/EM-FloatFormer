import CarryReceipts

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M J : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype J]
variable {c : I → ℝ} {s : ℝ} {F : Channel I M} {G : Channel M I}

/-- Select from the support of both channels, never increasing
the report on any supported path of the original code. -/
theorem downward_select (F : Channel I M) (G : Channel M I) :
    ∃ (a : I → M) (b : M → I),
      (∀ i, 0 < (F i).p (a i)) ∧ (∀ m, 0 < (G m).p (b m)) ∧
      ∀ i m j, 0 < (F i).p m → 0 < (G m).p j → b (a i) ≤ j := by
  have best (m : M) : ∃ j, 0 < (G m).p j ∧ ∀ k, 0 < (G m).p k → j ≤ k := by
    let V := univ.filter fun k => 0 < (G m).p k
    obtain ⟨x,z⟩ := positive_member (G m)
    have h : V.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,z⟩⟩
    exact ⟨V.min' h,(mem_filter.mp (min'_mem _ h)).2,fun k y =>
      min'_le V k (mem_filter.mpr ⟨mem_univ _,y⟩)⟩
  choose b e d using best
  have pick (i : I) : ∃ m, 0 < (F i).p m ∧ ∀ k, 0 < (F i).p k → b m ≤ b k := by
    let V := univ.filter fun k => 0 < (F i).p k
    obtain ⟨x,z⟩ := positive_member (F i)
    have h : V.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,z⟩⟩
    obtain ⟨m,w,t⟩ := exists_min_image V b h
    exact ⟨m,(mem_filter.mp w).2,fun k y => t k (mem_filter.mpr ⟨mem_univ _,y⟩)⟩
  choose a v u using pick
  exact ⟨a,b,v,e,fun i m j y z => (u i m y).trans (d m j z)⟩

theorem pure_reduction (v : Safe c s F G) :
    ∃ (a : I → M) (b : M → I), Safe c s (pureLaw ∘ a) (pureLaw ∘ b) ∧
      ∀ (q : Law I) (f : I → ℝ), Monotone f →
        value (outputLaw q (pureLaw ∘ a) (pureLaw ∘ b)) f ≤ value (outputLaw q F G) f := by
  obtain ⟨a,b,e,d,z⟩ := downward_select F G
  refine ⟨a,b,?_,?_⟩
  · intro i m j t k
    have h : a i = m := (pure_pos _ _).mp t
    have w : b m = j := (pure_pos _ _).mp k
    rw [← w,← h]
    exact v i _ _ (e i) (d _)
  intro q f h
  simp only [outputLaw,follow,mix_test,Function.comp_apply,pure_test]
  apply val_mono
  intro i
  rw [← val_const (F i) (f (b (a i)))]
  apply sum_le_sum
  intro m _
  rcases (F i).nn m |>.eq_or_lt with k|k
  · rw [← k,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ k.le
  rw [← val_const (G m) (f (b (a i)))]
  apply sum_le_sum
  intro j _
  rcases (G m).nn j |>.eq_or_lt with t|t
  · rw [← t,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h (z i m j k t)) t.le

def PureBudget (q : Law I) (c : I → ℝ) (s : ℝ) (menu : Pair J → Prop)
    (limit : Pair J → ℝ) (M : Type) [Fintype M] :=
  ∃ (a : I → M) (b : M → I), Safe c s (pureLaw ∘ a) (pureLaw ∘ b) ∧
    ∀ C, menu C → Shared C → ∀ f, UpperTest C f → ∀ K t, informedOK c C K t →
      ticketRisk (outputLaw q (pureLaw ∘ a) (pureLaw ∘ b)) C.left f -
        informedRisk q C K t f ≤ limit C

theorem pure_reports (q : Law I) (menu : Pair J → Prop) (limit : Pair J → ℝ) :
    PureBudget q c s menu limit M ↔ ReportBudget q c s menu limit M := by
  constructor
  · rintro ⟨a,b,g,k⟩
    refine ⟨_,_,fun _ => 0,g,fun C u v => ⟨skip_ready _ C,?_⟩⟩
    intro f h K t e
    rw [erased_only v (skip_ready _ _)]
    exact k C u v f h K t e
  rintro ⟨F,G,w,g,k⟩
  obtain ⟨a,b,y,z⟩ := pure_reduction g
  refine ⟨a,b,y,?_⟩
  intro C u v f h K t e
  obtain ⟨j,r⟩ := k C u v
  have p := r f h K t e
  rw [erased_only v j] at p
  apply le_trans _ p
  apply sub_le_sub _ le_rfl
  exact z q (fun i => value C.left (fun l => f l i))
    (fun _ _ l => val_mono _ (fun y => h.rank y l))


end Carry

#print axioms Carry.downward_select
#print axioms Carry.pure_reduction
#print axioms Carry.pure_reports
