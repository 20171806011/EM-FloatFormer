import CarryOdds

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J]

def Below (A : Pair I) (B : Pair J) (g : ℝ → ℝ) : Prop :=
  value A.right (fun i => g (odds A i)) ≤ value B.right (fun j => g (odds B j))

def ConvexRay (f : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z →
    (z-x)*f y ≤ (z-y)*f x + (y-x)*f z

theorem below_const (A : Pair I) (B : Pair J) (c : ℝ) : Below A B (fun _ => c) := by
  simp only [Below,val_const,le_refl]

theorem below_bump {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B)
    (h : Weaker A B) {g : ℝ → ℝ} (hg : Below A B g)
    {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    Below A B (fun u => g u + c * pp (u-x)) := by
  simp only [Below,val_add,val_mul,odds_profile sa,odds_profile sb]
  exact add_le_add hg (mul_le_mul_of_nonneg_left (h x hx) hc)

def RayFit (A : Pair I) (B : Pair J) (f : ℝ → ℝ) (s : Finset ℝ) (y : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (m : ℝ), Below A B g ∧ (∀ x ∈ s, g x = f x) ∧
    ∀ t : ℝ, y ≤ t → g t = f y + m*(t-y) ∧ g t ≤ f t

theorem raise_ray {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B)
    (h : Weaker A B) {f : ℝ → ℝ} (hf : ConvexRay f)
    {s : Finset ℝ} {y z : ℝ} (ny : 0 ≤ y) (hy : ∀ x ∈ s, x ≤ y) (lt : y < z)
    (prev : RayFit A B f s y) : RayFit A B f (insert z s) z := by
  obtain ⟨g,m,hg,fit,line⟩ := prev
  let c := (f z - g z)/(z-y)
  have nc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (line z lt.le).2) (sub_nonneg.mpr lt.le)
  have cz : c*(z-y) = f z - g z := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  refine ⟨fun u => g u+c*pp (u-y),m+c,below_bump sa sb h hg ny nc,?_,?_⟩
  · intro x k
    dsimp only
    rcases mem_insert.mp k with rfl|r
    · rw [pp_id _ (sub_nonneg.mpr lt.le)]
      linarith only [cz]
    · rw [pp_zero _ (sub_nonpos.mpr (hy x r)),mul_zero,add_zero,fit x r]
  intro t ht
  dsimp only
  rw [pp_id _ (sub_nonneg.mpr (lt.le.trans ht))]
  have l := (line z lt.le).1
  have r := (line t (lt.le.trans ht)).1
  refine ⟨by linarith only [l,r,cz],?_⟩
  have e : (z-y)*(g t+c*(t-y)) = (t-y)*f z - (t-z)*f y := by
    linarith only [congrArg (fun w => (t-y)*w) l,
      congrArg (fun w => (z-y)*w) r,congrArg (fun w => (t-y)*w) cz]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [e,hf y z t ny lt.le ht]

/-- Interpolate a nondecreasing convex function on finitely many likelihood
ratios by adding one nonnegative hinge at a time. -/
theorem finite_fit {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B)
    (h : Weaker A B) (f : ℝ → ℝ) (hf : ConvexRay f) (mono : Monotone f)
    (s : Finset ℝ) (ne : s.Nonempty) (nn : ∀ x ∈ s, 0 ≤ x) :
    RayFit A B f s (s.max' ne) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let z := s.max' ne
    have hz : z ∈ s := max'_mem s ne
    let r := s.erase z
    by_cases kr : r.Nonempty
    · let y := r.max' kr
      have hy : y ∈ r := max'_mem _ _
      have co : r ⊆ s := erase_subset _ _
      have yz : y < z := lt_of_le_of_ne (le_max' _ _ (co hy)) (mem_erase.mp hy).1
      have data := ih r (erase_ssubset hz) kr (fun x w => nn x (co w))
      have step := raise_ray sa sb h hf (nn y (co hy)) (fun x w => le_max' r x w) yz data
      have back : insert z r = s := insert_erase hz
      rw [back] at step
      exact step
    · refine ⟨fun _ => f z,0,below_const _ _ _,?_,?_⟩
      · intro x hx
        have xz : x = z := by
          by_contra hne
          exact kr ⟨x,mem_erase.mpr ⟨hne,hx⟩⟩
        rw [xz]
      · intro t ht
        exact ⟨by rw [zero_mul,add_zero],mono ht⟩

theorem convex_below {A : Pair I} {B : Pair J} (sa : Shared A) (sb : Shared B)
    (h : Weaker A B) (f : ℝ → ℝ) (hf : ConvexRay f) (mono : Monotone f) :
    Below A B f := by
  let s := knots A ∪ knots B
  have n : s.Nonempty := ⟨0,mem_union_left _ (knot_zero A)⟩
  have z : ∀ x ∈ s, 0 ≤ x := fun _ k => (mem_union.mp k).elim knot_nonneg knot_nonneg
  obtain ⟨g,_,b,fit,_⟩ := finite_fit sa sb h f hf mono s n z
  have l : (fun i => f (odds A i)) = (fun i => g (odds A i)) :=
    funext fun i => (fit _ (mem_union_left _ (knot_odds A i))).symm
  have r : (fun i => f (odds B i)) = (fun i => g (odds B i)) :=
    funext fun i => (fit _ (mem_union_right _ (knot_odds B i))).symm
  unfold Below
  rw [l,r]
  exact b

end Carry

#print axioms Carry.below_const
#print axioms Carry.below_bump
#print axioms Carry.raise_ray
#print axioms Carry.finite_fit
#print axioms Carry.convex_below
