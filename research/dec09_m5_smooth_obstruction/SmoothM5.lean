import Std

namespace SmoothM5

def center (i : Fin 5) : Int := ([466,149,10385,4511,0] : List Int)[i.val]!
def pilot (a : Fin 4) : Int := ([325,123,839,869] : List Int)[a.val]!

def x (t : Int) : Int := 1000000 - t*t
def y (t : Int) : Int := 2000*t
def den (t : Int) : Int := 1000000+t*t
abbrev onCircle (t : Int) : Prop := x t*x t+y t*y t = den t*den t ∧ 0 < den t

theorem all_centers_unit : ∀ i, onCircle (center i) := by decide
theorem all_pilots_unit : ∀ i, onCircle (pilot i) := by decide

def proj (u v : Int) : Int := x u*x v+y u*y v

def diffNum (a : Fin 4) (i j : Fin 5) : Nat :=
  let u := center i
  let v := center j
  let t := pilot a
  (proj u t*den v - proj v t*den u).natAbs

def diffDen (a : Fin 4) (i j : Fin 5) : Nat :=
  (den (pilot a)*den (center i)*den (center j)).toNat

def pair (i j x y : Fin 5) : Bool := (i==x && j==y) || (i==y && j==x)

def expectedB (a : Fin 4) (i j : Fin 5) : Bool :=
  if a.val=0 then pair i j 0 1 || pair i j 0 4 || pair i j 1 4
  else if a.val=1 then pair i j 2 3 || pair i j 0 4 || pair i j 1 4
  else if a.val=2 then pair i j 2 4 || pair i j 3 4
  else pair i j 1 3 || pair i j 2 4 || pair i j 3 4

abbrev expected (a : Fin 4) (i j : Fin 5) : Prop := expectedB a i j = true

set_option maxRecDepth 4096 in
theorem projection_margins : ∀ a i j,
    (expected a i j → 250*diffNum a i j < 43*diffDen a i j) ∧
    (i ≠ j → ¬expected a i j → 47*diffDen a i j < 250*diffNum a i j) := by decide

theorem no_noise_positive_spacing : ∀ a i j,
    i ≠ j → diffDen a i j < 50*diffNum a i j := by decide


def initialDiffNum (i j : Fin 5) : Nat :=
  let u := center i
  let v := center j
  (x u*den v-x v*den u).natAbs

theorem initial_inphase_separates_arc_ids : ∀ i j : Fin 5,
    i ≠ j → (den (center i)*den (center j)).toNat < 50*initialDiffNum i j := by decide

theorem analytic_post_pilot_noncritical_near_each_center :
    ∀ a : Fin 4, ∀ i : Fin 5,
    let u := center i
    let t := pilot a
    (den u*den t).toNat < 50*(x u*y t-y u*x t).natAbs := by decide

def chordNum (i j : Fin 5) : Int :=
  let u := center i
  let v := center j
  let dx := x u*den v - x v*den u
  let dy := y u*den v - y v*den u
  dx*dx+dy*dy

def chordDen (i j : Fin 5) : Int :=
  let u := den (center i)*den (center j)
  u*u

theorem center_chord_over_one_fifth :
    ∀ i j : Fin 5, i ≠ j → chordDen i j < 25*chordNum i j := by decide

def inside (mask : Nat) (i : Fin 5) : Bool := (mask/2^i.val)%2=1

def axes (q : Fin 2) (a : Fin 2) : Fin 4 :=
  ⟨2*q.val+a.val, by omega⟩

def usable (mask : Nat) (q : Fin 2) (a : Fin 2) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
    !(inside mask i && inside mask j && expectedB (axes q a) i j)

def feasible (mask : Nat) (q : Fin 2) : Bool := usable mask q 0 || usable mask q 1

def shared (mask : Nat) : Bool := feasible mask 0 && feasible mask 1

theorem peripherals_blocked : ¬shared 15 := by decide

theorem every_proper_peripheral_subset_safe : ∀ k : Fin 15, shared k.val := by decide

theorem center_with_peripheral_never_safe :
    ∀ i : Fin 4, ¬shared (16+2^i.val) := by decide

theorem single_query_exact_uses_two :
    (¬feasible 31 0 ∧ feasible 28 0 ∧ feasible 3 0) ∧
    (¬feasible 31 1 ∧ feasible 19 1 ∧ feasible 12 1) := by decide

theorem shared_three_upper : shared 7 ∧ shared 8 ∧ shared 16 := by decide

set_option maxRecDepth 4096 in
theorem shared_two_impossible :
    ∀ s : Fin 32, ¬(shared s.val ∧ shared (31 - s.val)) := by decide

theorem q0_disjoint_peripheral_reflection_conflicts :
    expected (axes 0 0) 0 1 ∧ expected (axes 0 1) 2 3 := by decide

theorem center_overlap_pair (m n : Int) : m+n-m = n ∧ m+n-n = m := by omega

theorem eroded_separation (a b r s : Int)
    (gt : a-b > 2*(r+s)) :
    a-(r+s)>b+(r+s) := by omega

end SmoothM5

#print axioms SmoothM5.all_centers_unit
#print axioms SmoothM5.all_pilots_unit
#print axioms SmoothM5.projection_margins
#print axioms SmoothM5.no_noise_positive_spacing
#print axioms SmoothM5.initial_inphase_separates_arc_ids
#print axioms SmoothM5.analytic_post_pilot_noncritical_near_each_center
#print axioms SmoothM5.center_chord_over_one_fifth
#print axioms SmoothM5.peripherals_blocked
#print axioms SmoothM5.every_proper_peripheral_subset_safe
#print axioms SmoothM5.center_with_peripheral_never_safe
#print axioms SmoothM5.single_query_exact_uses_two
#print axioms SmoothM5.shared_three_upper
#print axioms SmoothM5.shared_two_impossible
#print axioms SmoothM5.q0_disjoint_peripheral_reflection_conflicts
#print axioms SmoothM5.center_overlap_pair
#print axioms SmoothM5.eroded_separation
