import CarryLeast
import CarryFinite

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {q p : Law I} {c : I → ℝ} {b : ℝ} {h : M → I}

/-- Prefix heights of a row with increasing likelihood ratios lie below
the diagonal. A turn only needs a vertex at an old cumulative mass. -/
def GridRow (q p : Law I) :=
  (∀ i, cdf p i ≤ cdf q i) ∧
  ∀ i j, i < j → (∀ k, i < k → j ≤ k) →
    p.p i / q.p i ≠ p.p j / q.p j → cdf p i ∈ marks q

theorem diagonal (g : Monotone (fun i => p.p i / q.p i))
    (full : ∀ i, 0 < q.p i) (i : I) : cdf p i ≤ cdf q i := by
  rcases le_total (p.p i/q.p i) 1 with u|u
  · apply sum_le_sum
    intro k w
    have v := (g (mem_filter.mp w).2).trans u
    simpa only [one_mul] using (div_le_iff₀ (full k)).mp v
  · suffices value q (high i) ≤ value p (high i) by
      rw [high_value,high_value] at this
      linarith
    apply sum_le_sum
    intro k _
    by_cases a : k ≤ i
    · simp [high,low,a]
    · have v := u.trans (g (le_of_not_ge a))
      simpa [high,low,a] using (le_div_iff₀ (full k)).mp v

theorem on_grid (g : Minimal q p (capacity q c b h)) (full : ∀ i, 0 < q.p i) :
    GridRow q p := by
  have s := ratio_order g full
  refine ⟨diagonal s full,?_⟩
  intro i j l v d
  rw [kink_contact g full (lt_of_le_of_ne (s l.le) d) v]
  rcases cap_source q c b h i with w|⟨m,_,w⟩
  · rw [w]; exact mem_insert_self _ _
  · rw [w]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))

def PrefixChecks (L : Tests) (q p : Law I) :=
  ∀ v ∈ L, ∀ i, ramp v.1 v.2 (cdf q i) ≤ cdf p i

theorem lower_checks {L : Tests} (g : Minimal q p (capacity q c b h))
    (full : ∀ i, 0 < q.p i) (a : Clean L) {r : Law I}
    (w : Hits q r c b h) (e : PrefixChecks L q r) : TestsMet L q p := by
  intro v k
  obtain ⟨_,d,f⟩ := a v k
  refine (price_formula g full _ _).mpr ⟨d,f,fun i => ?_⟩
  have y := (capacity_iff.mpr w i)
  have z := e v k i
  unfold ramp at z
  linarith

/-- The path is allowed to have unsorted slopes. It is scored on its own
row, checks only prefix bounds for the side caps, and can be repaired at
the same thresholds to a row satisfying the actual caps. -/
theorem path_complete {L : Tests} (a : Clean L) (o : Monotone c)
    (full : ∀ i, 0 < q.p i) (C : Law I → Prop)
    (down : ∀ p r, Weaker (⟨p,q⟩ : Pair I) (⟨r,q⟩ : Pair I) → C r → C p) :
    Feasible q c b (fun r => TestsMet L q r ∧ C r) M ↔
      ∃ (h : M → I) (p : Law I),
        GridRow q p ∧ Hits q p c b h ∧ PrefixChecks L q p ∧ C p := by
  constructor
  · rintro ⟨F,K,s,y,w⟩
    obtain ⟨h,v⟩ := threshold_names F q
    have d := capacity_iff.mp (shared_thresholds o v s q)
    obtain ⟨f,G,_,_,g,t⟩ := best_thresholds o full ⟨_,d⟩
    have u := t _ d
    refine ⟨h,_,on_grid g full,capacity_iff.mp g.1,?_,down _ _ u w⟩
    intro z e i
    exact test_required ((u _ (a z e).1).trans (y z e)) i
  · rintro ⟨h,p,_,w,e,k⟩
    obtain ⟨f,G,_,s,g,t⟩ := best_thresholds o full ⟨_,w⟩
    exact ⟨pureLaw ∘ f,G,s,lower_checks g full a w e,down _ _ (t _ w) k⟩

/- One block of constant slope contributes one weighted hinge. -/
omit [LinearOrder I] in
theorem edge_hinge (q p : Law I) (S : Finset I) (t z : ℝ)
    (g : ∀ i ∈ S, p.p i = t*q.p i) :
    ∑ i ∈ S, pp (p.p i-z*q.p i) = pp ((∑ i ∈ S, p.p i)-z*(∑ i ∈ S, q.p i)) := by
  have e : (∑ i ∈ S, p.p i) = t*∑ i ∈ S, q.p i := by
    rw [mul_sum]; exact sum_congr rfl g
  rw [e,← sub_mul,mul_comm,pp_mul (sum_nonneg fun i _ => q.nn i),sum_mul]
  apply sum_congr rfl
  intro i h
  rw [g i h,← sub_mul,mul_comm,pp_mul (q.nn i)]

omit [LinearOrder I] in
theorem weighted_down {J : Type} [Fintype J] {r : Law I} (w z : J → ℝ)
    (pos : ∀ i, 0 ≤ w i) (nn : ∀ i, 0 ≤ z i)
    (g : Weaker (⟨p,q⟩ : Pair I) (⟨r,q⟩ : Pair I)) :
    ∑ i, w i * profile (⟨p,q⟩ : Pair I) (z i) ≤
      ∑ i, w i * profile (⟨r,q⟩ : Pair I) (z i) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (g _ (nn _)) (pos i)

end Carry

#print axioms Carry.diagonal
#print axioms Carry.on_grid
#print axioms Carry.lower_checks
#print axioms Carry.path_complete
#print axioms Carry.edge_hinge
#print axioms Carry.weighted_down
