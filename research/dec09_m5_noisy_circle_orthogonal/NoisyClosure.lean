import Std

namespace NoisyClosure

def refl (a x : Int) : Int := 2*a-x

theorem orthogonal_after_antipode (a x q : Int) :
    refl (a+q) (x+2*q) = refl a x := by unfold refl; omega

theorem orthogonal_before_antipode (a x q : Int) :
    refl (a+q) x = refl a x + 2*q := by unfold refl; omega

theorem shared_axis_overlap_forbidden (S T : V → Prop) (x p : V)
    (covered : S p ∨ T p)
    (badS : ¬(S x ∧ S p)) (badT : ¬(T x ∧ T p)) :
    ¬(S x ∧ T x) := by
  intro h
  cases covered with
  | inl hp => exact badS ⟨h.1,hp⟩
  | inr hp => exact badT ⟨h.2,hp⟩

theorem orthogonal_axis_overlap_forbidden (S T : V → Prop)
    (x opp p q : V)
    (oppCovered : S opp ∨ T opp)
    (pCovered : S p ∨ T p) (qCovered : S q ∨ T q)
    (sp : ¬(S x ∧ S p)) (tp : ¬(T opp ∧ T p))
    (tq : ¬(T x ∧ T q)) (sq : ¬(S opp ∧ S q)) :
    ¬(S x ∧ T x) := by
  intro h
  cases oppCovered with
  | inl ho =>
    cases qCovered with
    | inl hq => exact sq ⟨ho,hq⟩
    | inr hq => exact tq ⟨h.2,hq⟩
  | inr ho =>
    cases pCovered with
    | inl hp => exact sp ⟨h.1,hp⟩
    | inr hp => exact tp ⟨ho,hp⟩

theorem disjoint_fold_bands_exclude_overlap (S T N0 N1 : V → Prop)
    (b0 : ∀ x, S x → T x → N0 x)
    (b1 : ∀ x, S x → T x → N1 x)
    (disj : ∀ x, ¬(N0 x ∧ N1 x)) : ∀ x, ¬(S x ∧ T x) := by
  intro x h
  exact disj x ⟨b0 x h.1 h.2,b1 x h.1 h.2⟩

theorem scalar_intervals_overlap_doubled (u v noise : Int)
    (h1 : u-v ≤ 2*noise) (h2 : v-u ≤ 2*noise) :
    let doubledMidpoint := u+v;
    -2*noise ≤ doubledMidpoint-2*u ∧ doubledMidpoint-2*u ≤ 2*noise ∧
    -2*noise ≤ doubledMidpoint-2*v ∧ doubledMidpoint-2*v ≤ 2*noise := by
  dsimp
  omega

theorem expanded_half_circle_two_roots (x d h half : Int)
    (hd : 0 ≤ d) (a : -x ≥ -d-h ∨ 2*half-x ≤ half-d+h) :
    x ≤ d+h ∨ half-x ≤ d+h := by omega

theorem opposite_root_same_receiver_coordinate (a s n : Int) :
    refl a (a+s) % n = (a-s) % n := by unfold refl; congr 1 <;> omega

end NoisyClosure

#print axioms NoisyClosure.orthogonal_after_antipode
#print axioms NoisyClosure.orthogonal_before_antipode
#print axioms NoisyClosure.shared_axis_overlap_forbidden
#print axioms NoisyClosure.orthogonal_axis_overlap_forbidden
#print axioms NoisyClosure.disjoint_fold_bands_exclude_overlap
#print axioms NoisyClosure.scalar_intervals_overlap_doubled
#print axioms NoisyClosure.expanded_half_circle_two_roots
#print axioms NoisyClosure.opposite_root_same_receiver_coordinate
