import CarryTests
import CarrySuffix

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {p q : Law I} {c : I → ℝ} {b r : ℝ}

/-- Possible upper masses of a cheap prefix under a fixed set of
name thresholds. Each grid has at most n(n+1)+2 elements. -/
def marks (q : Law I) := insert (0:ℝ) (univ.image (cdf q))

def ticks (q : Law I) (z : ℝ) :=
  insert (0:ℝ) (insert (1-z) (univ.biUnion fun i => (marks q).image
    fun v => 1-z*(1-cdf q i)-v))

def truncateSet (p q : Law I) (z : ℝ) :=
  (ticks q z).filter (· ≤ profile (⟨p,q⟩ : Pair I) z)

theorem truncate_nonempty (p q : Law I) (z : ℝ) : (truncateSet p q z).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,profile_nonneg _ _⟩⟩

def truncate (p q : Law I) (z : ℝ) := (truncateSet p q z).max' (truncate_nonempty p q z)

theorem truncate_le (p q : Law I) (z : ℝ) :
    truncate p q z ∈ ticks q z ∧ truncate p q z ≤ profile (⟨p,q⟩ : Pair I) z :=
  mem_filter.mp (max'_mem _ (truncate_nonempty p q z))

theorem truncate_ge {x z : ℝ} (a : x ∈ ticks q z) (e : x ≤ profile (⟨p,q⟩ : Pair I) z) :
    x ≤ truncate p q z :=
  le_max' (truncateSet p q z) _ (mem_filter.mpr ⟨a,e⟩)

def testList (Z : List ℝ) (u : ℝ → ℝ) : Tests := Z.map fun z => (z,u z)

theorem truncate_clean {Z : List ℝ} (h : ∀ z ∈ Z, 0 ≤ z) (p q : Law I) :
    Clean (testList Z (truncate p q)) := by
  intro v e
  obtain ⟨z,k,rfl⟩ := List.mem_map.mp e
  exact ⟨h _ k,truncate_ge (mem_insert_self _ _) (profile_nonneg _ _),
    truncate_ge (mem_insert_of_mem (mem_insert_self _ _)) (profile_base _ _)⟩

theorem price_round (z : ℝ) (i : I) {v : ℝ} (j : v ∈ marks q) (l : cdf p i ≤ v) :
    ramp z (truncate p q z) (cdf q i) ≤ v := by
  have t : 1-z*(1-cdf q i)-v ∈ ticks q z := mem_insert_of_mem (mem_insert_of_mem
    (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨v,j,rfl⟩⟩))
  have e := test_required (p := p) (q := q) (z := z) le_rfl i
  unfold ramp at *
  exact sub_le_comm.mp (truncate_ge t (by linarith : 1-z*(1-cdf q i)-v ≤
    profile (⟨p,q⟩ : Pair I) z))

omit [Fintype M] in
theorem all_rounded {Z : List ℝ} (h : ∀ z ∈ Z, 0 ≤ z)
    (u : 1 ≤ r) (e : ExtraLine r q) {w : M → I} (a : Hits q p c b w) :
    Hits q (increments q (hull_rising u (truncate_clean h p q))) c b w := by
  have aux (i) {v} (d : v ∈ marks q) (k : cdf p i ≤ v) :
      cdf (increments q (hull_rising u (truncate_clean h p q))) i ≤ v := by
    rw [increments_below,hull_le]
    refine ⟨(cdf_nn _ _).trans k,(e p i).trans k,?_⟩
    intro y g
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp g
    exact price_round z i d k
  intro i f
  have positive : 0 < cdf p i := lt_of_not_ge fun d =>
    f.not_ge (aux i (mem_insert_self _ _) d)
  obtain ⟨m,s,y⟩ := a i positive
  exact ⟨m,s,aux i (mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)) y⟩

/-- Discretize a monotone target on finitely many profile ordinates.
The right side is decidable by scanning finite grids and running interval
stabbing at each vector. It never needs a list of controllers. -/
theorem finite_prices {Z : List ℝ} (h : ∀ z ∈ Z, 0 ≤ z)
    (u : 1 ≤ r) (e : ExtraLine r q) (full : ∀ i, 0 < q.p i) (o : Monotone c)
    (Accept : (ℝ → ℝ) → Prop)
    (down : ∀ f g, (∀ z ∈ Z, f z ≤ g z) → Accept g → Accept f)
    (M : Type) [Fintype M] :
    Feasible q c b (fun p => Accept (profile (⟨p,q⟩ : Pair I))) M ↔
    ∃ y : ℝ → ℝ, (∀ z ∈ Z, y z ∈ ticks q z) ∧ Clean (testList Z y) ∧ Accept y ∧
      Feasible q c b (TestsMet (testList Z y) q) M := by
  constructor
  · rintro ⟨F,G,s,t⟩
    let p := outputLaw q F G
    have k := truncate_clean h p q
    obtain ⟨w,d⟩ := names_needed (p := p) (q := q) o s (fun _ => le_rfl)
    obtain ⟨f,G',s',m⟩ := names_suffice o full (all_rounded h u e d)
    refine ⟨truncate p q,fun z _ => (truncate_le p q z).1,k,?_,pureLaw ∘ f,G',s',?_⟩
    · exact down _ _ (fun z _ => (truncate_le p q z).2) t
    · rw [m]
      exact (test_floor k u e).meets
  · rintro ⟨y,_,_,t,F,G,s,m⟩
    refine ⟨F,G,s,down _ y ?_ t⟩
    exact fun z v => m (z,y z) (List.mem_map.mpr ⟨z,v,rfl⟩)

end Carry

#print axioms Carry.truncate_nonempty
#print axioms Carry.truncate_le
#print axioms Carry.truncate_ge
#print axioms Carry.truncate_clean
#print axioms Carry.price_round
#print axioms Carry.all_rounded
#print axioms Carry.finite_prices
