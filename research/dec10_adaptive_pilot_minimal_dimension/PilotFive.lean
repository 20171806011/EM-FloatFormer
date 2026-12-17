import Std
namespace PilotFive

def excess (η x : Int) := max 0 (x-η)

def fits (η y u : Int) := -η ≤ y-u ∧ y-u ≤ η

theorem spread_three (η x y z : Int)
    (hxy : -(2*η) ≤ x-y ∧ x-y ≤ 2*η)
    (hxz : -(2*η) ≤ x-z ∧ x-z ≤ 2*η)
    (hyz : -(2*η) ≤ y-z ∧ y-z ≤ 2*η) :
    ∃ r : Int, fits η r x ∧ fits η r y ∧ fits η r z := by
  refine ⟨max x (max y z)-η, ?_⟩
  unfold fits
  omega

theorem five_cheap_twelve (η a b c d e : Int)
    (ha : 0 ≤ a) (_hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hc : a+b+c+d+e ≤ 4*η) :
    b+excess η c+excess η d ≤ η := by
  unfold excess
  omega

theorem four_cube_prism (η p q r m : Int)
    (_hp : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrm : r ≤ m)
    (hc : p+q+r+m ≤ 4*η) :
    p+excess η q+excess η r ≤ η := by
  unfold excess
  omega

theorem twelve_free_max_basic (η x y u v : Int)
    (hxy : x ≤ y) (huv : u ≤ v) (hc : x+y+u+v ≤ 4*η)
    (hp : 2*η < y+max x u)
    (middle : max x u ≤ η ∨ η ≤ y) :
    min x u+excess η (max x u)+excess η v ≤ η := by
  unfold excess
  omega

theorem twelve_free_max_pendant (η x y u v : Int)
    (hx : 0 ≤ x) (hxy : x ≤ y) (huv : u ≤ v) (hc : x+y+u+v ≤ 4*η)
    (hp : 2*η < y+max x u) (hm : η < max x u) (hy : y < η) :
    x+u ≤ 2*η ∧ η < u ∧ u ≤ 2*η ∧ 3*η < x+y+u+v := by omega

theorem twelve_moderate_corner (η x y u v : Int)
    (hx : 0 ≤ x) (_hu : 0 ≤ u) (hxy : x ≤ y) (huv : u ≤ v)
    (hc : x+y+u+v ≤ 6*η) :
    (x ≤ 2*η ∧ u ≤ 2*η ∧ excess η x+excess η u ≤ η) ∨
    u+v ≤ 2*η ∨ x+y ≤ 2*η := by
  unfold excess
  omega

theorem pendant_budget_geometry (η x y z : Int)
    (_hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z)
    (hc : 2*(x+y+z) ≤ 7*η) :
    (x ≤ 2*η ∧ y ≤ 2*η ∧ excess η x+excess η y ≤ η) ∨
       x+z ≤ 2*η ∨ y+z ≤ 2*η ∨ x+y ≤ 2*η := by
  unfold excess
  omega

theorem pendant_x_centers (η x u : Int) (hx : 0 ≤ x) (hu : η ≤ u) (hc : x+u ≤ 2*η) :
    let d := u-η
    fits η 0 (x+d) ∧ fits η 0 (x-d) ∧ fits η 0 (-x+d) ∧ fits η 0 (-x-d) := by
  unfold fits
  omega

theorem pendant_y_centers (η y e : Int) (hy : 0 ≤ y) (hyη : y ≤ η)
    (he : 0 ≤ e) (heη : e ≤ η) :
    ∃ r, fits η r (y+e) ∧ fits η r (y-e) ∧ fits η r (-y+e) := by
  apply spread_three <;> omega

theorem five_medium_prism (η a b c d e : Int)
    (ha : 0 ≤ a) (haη : a ≤ η) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hc : 2*(a+b+c+d+e) ≤ 9*η) :
    a+excess η b+excess η c ≤ η := by
  unfold excess
  omega

theorem five_medium_pendant (η a b c d e : Int)
    (ha : 0 ≤ a) (_haη : a ≤ η) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hc : a+b+c+d+e ≤ 6*η) (hm : a+b ≤ 2*η) :
    a+excess η b ≤ η ∧ excess η b+excess η c ≤ η := by
  unfold excess
  omega

theorem variable_free_centers (η a h H : Int)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hH : h ≤ H)
    (h1 : a+h ≤ η) (h2 : H ≤ η) :
    ∃ r, fits η r (a+H) ∧ fits η r (-a+H) ∧
       fits η r (a+H-2*h) ∧ fits η r (-a+H-2*h) ∧ fits η r (a-H) := by
  refine ⟨a+H-η,?_⟩
  unfold fits
  omega

theorem five_medium_chain_caps (η a b c d e : Int)
    (ha : 0 ≤ a) (haη : a ≤ η) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) (hc : a+b+c+d+e ≤ 6*η) (hm : 2*η < a+b) :
    let H := excess η a + excess η b + excess η c + excess η d + excess η e
    H ≤ η+a ∧ H-excess η d ≤ η ∧ H-excess η e ≤ η := by
  unfold excess
  omega

theorem chain_cross_centers (η x drop : Int)
    (hlo : 2*excess η x ≤ drop) (hhi : drop ≤ 2*(η+x)) :
    -(2*η) ≤ 2*x-drop ∧ 2*x-drop ≤ 2*η := by
  unfold excess at hlo
  omega

theorem five_high_branch (η a b c d e : Int)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hc : a+b+c+d+e ≤ 8*η) :
    (a ≤ 2*η ∧ b ≤ 2*η ∧ excess η a+excess η b ≤ η) ∨ (η < a ∧ e ≤ 2*η) := by
  unfold excess
  omega

theorem group_flip_centers (η x own other : Int)
    (hx : η ≤ x) (hx2 : x ≤ 2*η) (he : excess η x ≤ own)
    (hown : own ≤ η) (hz : 0 ≤ other) (ho : other ≤ η) :
    ∃ r, fits η r (x-own-other) ∧ fits η r (-x+own-other) ∧ fits η r (-x+own+other) := by
  apply spread_three <;> unfold excess at he <;> omega

end PilotFive

#print axioms PilotFive.spread_three
#print axioms PilotFive.five_cheap_twelve
#print axioms PilotFive.four_cube_prism
#print axioms PilotFive.twelve_free_max_basic
#print axioms PilotFive.twelve_free_max_pendant
#print axioms PilotFive.twelve_moderate_corner
#print axioms PilotFive.pendant_budget_geometry
#print axioms PilotFive.pendant_x_centers
#print axioms PilotFive.pendant_y_centers
#print axioms PilotFive.five_medium_prism
#print axioms PilotFive.five_medium_pendant
#print axioms PilotFive.variable_free_centers
#print axioms PilotFive.five_medium_chain_caps
#print axioms PilotFive.chain_cross_centers
#print axioms PilotFive.five_high_branch
#print axioms PilotFive.group_flip_centers
