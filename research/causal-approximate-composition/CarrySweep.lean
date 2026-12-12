import CarrySlopes
import CarryPath

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M J : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype J]
variable {q p : Law I} {c : I → ℝ} {b d : ℝ} {B : Pair J} {h : M → I}

def axes (q : Law I) (B : Pair J) (d : ℝ) : Finset ℝ :=
  insert 0 (((knots B).filter (fun z => 1 < z)).biUnion fun z =>
    (ticks q z).image fun y => (y - profile B z - d)/(z-1))

theorem exact_ticks (g : Minimal q p (capacity q c b h)) (full : ∀ i, 0 < q.p i) (z : ℝ) :
    profile (⟨p,q⟩ : Pair I) z ∈ ticks q z := by
  rcases profile_contact g full z with u|u|⟨i,_,u⟩
  · rw [u]
    exact mem_insert_self _ _
  · rw [u]
    exact mem_insert_of_mem (mem_insert_self _ _)
  have v : capacity q c b h i ∈ marks q := by
    rcases cap_source q c b h i with e|⟨m,_,e⟩
    · rw [e]; exact mem_insert_self _ _
    · rw [e]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image.mpr ⟨_,v,by linarith only [u]⟩⟩))

theorem slope_axis (g : Minimal q p (capacity q c b h)) (full : ∀ i, 0 < q.p i)
    (B : Pair J) (d : ℝ) :
    slopeBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d ∈ axes q B d := by
  have m : slopeBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d ∈
      rates (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d := max'_mem _ _
  rcases mem_insert.mp m with w|w
  · rw [w]; exact mem_insert_self _ _
  obtain ⟨⟨_,z⟩,k,e⟩ := mem_image.mp w
  obtain ⟨v,y⟩ := mem_filter.mp k
  exact mem_insert_of_mem (mem_biUnion.mpr
    ⟨z,mem_filter.mpr ⟨(mem_product.mp v).2,y⟩,
      mem_image.mpr ⟨_,exact_ticks g full z,e⟩⟩)

def onAxis (B : Pair J) (d w : ℝ) :=
  testList (knots B).toList (fun z => profile B z + (d-w) + w*z)

theorem axis_clean (B : Pair J) {w : ℝ} (l : 0 ≤ w) (r : w ≤ d) :
    Clean (onAxis B d w) := by
  intro v k
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp k
  have n := knot_nonneg (mem_toList.mp t)
  exact ⟨n,add_nonneg (add_nonneg (profile_nonneg B z) (sub_nonneg.mpr r))
    (mul_nonneg l n),by
      change 1-z ≤ profile B z + (d-w) + w*z
      linarith only [profile_base B z,r,mul_nonneg l n]⟩

omit [LinearOrder I] in
theorem axis_iff (B : Pair J) (d w : ℝ) (p q : Law I) :
    TestsMet (onAxis B d w) q p ↔ AtKnots (⟨p,q⟩ : Pair I) B (d-w) w := by
  constructor
  · exact fun r z k => r (z,profile B z + (d-w) + w*z) (List.mem_map.mpr ⟨z,mem_toList.mpr k,rfl⟩)
  · intro r v k
    obtain ⟨z,t,rfl⟩ := List.mem_map.mp k
    exact r z (mem_toList.mp t)

/-- Exact feasibility with a positive error budget and one common
recoding before all suffixes. Only O(n² |knots B|) splits are needed. -/
theorem ordered_sweep (full : ∀ i, 0 < q.p i) (o : Monotone c)
    (s : Shared B) (n : 0 ≤ d) (M : Type) [Fintype M] :
    Feasible q c b
      (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d) M ↔
    ∃ w ∈ axes q B d, 0 ≤ w ∧ w ≤ d ∧
      Feasible q c b (TestsMet (onAxis B d w) q) M := by
  have ok (p : Law I) : Shared (⟨p,q⟩ : Pair I) := fun i _ => full i
  constructor
  · rintro ⟨F,G,u,r⟩
    let z := outputLaw q F G
    obtain ⟨m,k⟩ := names_needed (p := z) (q := q) o u (fun _ => le_rfl)
    obtain ⟨f,K,_,a,g,l⟩ := best_thresholds o full ⟨z,k⟩
    let y := outputLaw q (pureLaw ∘ f) K
    have t : ContextBound (fun _ : Unit => (⟨y,q⟩ : Pair I)) B d := by
      obtain ⟨v,vp,vs,ks⟩ := (all_margins n (fun _ => ok z) s).mp r
      refine (all_margins n (fun _ => ok y) s).mpr ⟨v,vp,vs,?_⟩
      exact fun _ x i => (l _ k x (knot_nonneg i)).trans (ks () _ i)
    let w := slopeBound (fun _ : Unit => (⟨y,q⟩ : Pair I)) B d
    obtain ⟨np,wp,v⟩ := common_slope n ((margin_equivalence n (fun _ => ok y) s).mp t)
    exact ⟨w,slope_axis g full _ _,np,wp,pureLaw ∘ f,K,a,(axis_iff B d w y q).mpr (v ())⟩
  rintro ⟨w,_,wp,wd,F,G,k,z⟩
  refine ⟨F,G,k,(all_margins n (fun _ => ok _) s).mpr ⟨w,wp,wd,?_⟩⟩
  exact fun _ => (axis_iff B d w _ _).mp z

/-- For each candidate the interval packing is both an obstruction at
smaller widths and the cardinality of a deterministic writing solution. -/
theorem sweep_packing (full : ∀ i, 0 < q.p i) (o : Monotone c) (k : 0 ≤ b)
    (s : Shared B) (n : 0 ≤ d) (M : Type) [Fintype M] :
    Feasible q c b (fun p => ContextBound (fun _ : Unit => (⟨p,q⟩ : Pair I)) B d) M ↔
    ∃ w ∈ axes q B d, 0 ≤ w ∧ w ≤ d ∧
      ∃ p S D, Economy q p c b (TestsMet (onAxis B d w) q) S D ∧
        D.card ≤ Fintype.card M := by
  rw [ordered_sweep full o s n]
  constructor
  · rintro ⟨w,u,v,h,f⟩
    let r := 1 + 1/q.p (topI q)
    have j := full (topI q)
    have l : 1 ≤ r := le_add_of_nonneg_right (by positivity)
    have a : 1 ≤ r*q.p (topI q) := by
      unfold r
      rw [add_mul,one_mul,div_mul_cancel₀ _ j.ne']
      linarith
    obtain ⟨S,D,z⟩ := tests_economy (axis_clean B v h) l (extra_max q l a) o full k
    exact ⟨w,u,v,h,_,S,D,z,z.size ▸ (z.iff_size M).mp f⟩
  rintro ⟨w,u,v,h,_,_,_,z,i⟩
  exact ⟨w,u,v,h,(z.iff_size M).mpr (z.size.symm ▸ i)⟩

end Carry

#print axioms Carry.exact_ticks
#print axioms Carry.slope_axis
#print axioms Carry.axis_clean
#print axioms Carry.axis_iff
#print axioms Carry.ordered_sweep
#print axioms Carry.sweep_packing
