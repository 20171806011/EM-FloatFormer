import Std
set_option autoImplicit false

namespace LateIdentity

def report (r x y : Int) : Prop := x-r ≤ y ∧ y ≤ x+r

theorem close_common (r x z : Int) (hxz : x ≤ z)
    (close : z-x ≤ 2*r) : report r x (z-r) ∧ report r z (z-r) := by
  unfold report
  omega

theorem far_disjoint (r x z y : Int) (h : 2*r < z-x) :
    ¬ (report r x y ∧ report r z y) := by
  unfold report
  omega

theorem cut_works (r x z y : Int) (h : 2*r < z-x) :
    (report r x y → y ≤ x+r) ∧ (report r z y → x+r < y) := by
  unfold report
  omega

def switch (f : Int → Bool) (d b : Int) (side : Bool) : Prop :=
  (∀ y, b-d+1 ≤ y → y ≤ b → f y = side) ∧
  (∀ y, b+1 ≤ y → y ≤ b+d → f y = !side)

theorem touching_pair_forces_switch (f : Int → Bool) (r x : Int) (s : Bool)
    (before : ∀ y, report r x y → f y = s)
    (after : ∀ y, report r (x+2*r+1) y → f y = !s) :
    switch f (2*r+1) (x+r) s := by
  unfold switch
  constructor
  · intro y h1 h2
    apply before
    unfold report
    omega
  · intro y h1 h2
    apply after
    unfold report
    omega

theorem opposite_switch_impossible (f : Int → Bool) (d b : Int) (s : Bool)
    (hd : 0 < d) (h1 : switch f d b s) (h2 : switch f d b (!s)) : False := by
  have hu := h1.1 b (by omega) (by omega)
  have hv := h2.1 b (by omega) (by omega)
  have hn : s = !s := hu.symm.trans hv
  cases s <;> contradiction

theorem nearby_switch_impossible (f : Int → Bool) (d b c : Int) (u v : Bool)
    (hbc : b < c) (hn : c-b < d)
    (h1 : switch f d b u) (h2 : switch f d c v) : False := by
  have hb := h1.1 b (by omega) (by omega)
  have hb' := h1.2 (b+1) (by omega) (by omega)
  have hc := h2.1 b (by omega) (by omega)
  have hc' := h2.1 (b+1) (by omega) (by omega)
  have hh : u = !u := (hb.symm.trans hc).trans (hc'.symm.trans hb')
  cases u <;> contradiction

theorem near_positive_periodic (d l b y : Int) (hld : d ≤ l)
    (hlo : b-d+1 ≤ y) (hhi : y ≤ b) :
    ¬ ((y-(b+1)) % (2*l) < l) := by
  have hq : (y-(b+1)) % (2*l) = y-(b+1)+2*l := by
    rw [← Int.add_emod_self (a := y-(b+1)) (b := 2*l)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

theorem near_negative_periodic (l b y : Int) (hlo : b+1 ≤ y) (hhi : y ≤ b+l) :
    (y-(b+1)) % (2*l) < l := by
  have hq : (y-(b+1)) % (2*l) = y-(b+1) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  omega

theorem far_shift_at_most_one_boundary (d a b lo hi : Int) (wide : hi-lo < d)
    (apart : a+d ≤ b) (hlo : lo < a) (hhi : b ≤ hi) : False := by
  omega

theorem distance_no_one_block (size lo x z : Int) (hx : lo ≤ x)
    (hz : z < lo+size) (apart : x+size ≤ z) : False := by
  omega

theorem same_prefix_group_separators_distinct (g : Nat → Nat → Bool)
    (c1 c2 z : Nat) (h1 : g c1 z = true) (h2 : g c2 z = false) : c1 ≠ c2 := by
  intro h
  rw [h,h2] at h1
  contradiction

theorem incompatible_frequency_signature (f : Nat → Nat → Bool)
    (a b c1 c2 : Nat)
    (ab : f c1 a = false ∧ f c1 b = true) (ba : f c2 a = true ∧ f c2 b = false) :
    c1 ≠ c2 := by
  intro h
  have hn := ab.1
  rw [h,ba.1] at hn
  contradiction

#print axioms close_common
#print axioms far_disjoint
#print axioms cut_works
#print axioms touching_pair_forces_switch
#print axioms opposite_switch_impossible
#print axioms nearby_switch_impossible
#print axioms near_positive_periodic
#print axioms near_negative_periodic
#print axioms far_shift_at_most_one_boundary
#print axioms distance_no_one_block
#print axioms same_prefix_group_separators_distinct
#print axioms incompatible_frequency_signature

end LateIdentity
