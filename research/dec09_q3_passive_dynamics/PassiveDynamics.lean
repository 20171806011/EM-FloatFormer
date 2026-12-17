import Std

namespace PassiveDynamics

def plant (a l0 l1 x u v vp : Int) : Int := a*x+u+l0*v+l1*vp
def receiver (c y x v : Int) : Int := c*y+x+v

theorem eliminate_hidden_state
    (a c l0 l1 y yy u v vp : Int) :
    receiver c y (plant a l0 l1 (y-c*yy-vp) u v vp) v =
       (a+c)*y-a*c*yy+u+(1+l0)*v+(l1-a)*vp := by
  unfold receiver plant
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
             Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Int.one_mul]
  omega

def step (a c l0 l1 y yy u v vp : Int) : Int :=
    (a+c)*y-a*c*yy+u+(1+l0)*v+(l1-a)*vp

theorem swapped_poles_with_delay_alias (r s l0 l1 l2 y yy u v vp : Int)
    (near : l1-r=l2-s) :
    step r s l0 l1 y yy u v vp = step s r l0 l2 y yy u v vp := by
  unfold step
  rw [near, Int.add_comm r s, Int.mul_comm r s]

theorem zero_postdelay_input_is_blind (r s l0 l1 l2 u v : Int) :
    step r s l0 l1 0 0 u v 0 = step s r l0 l2 0 0 u v 0 := by
  simp [step]

theorem delayed_leakage_intersection
    (delta l : Int) (hd : 0≤delta) (hl : 0≤l) :
    (∃ a b : Int, -l≤a ∧ a≤l ∧ -l≤b ∧ b≤l ∧ delta+a-b=0)
      ↔ delta≤l+l := by
  constructor
  · intro h; obtain ⟨a,b,h1,h2,h3,h4,h5⟩ := h; omega
  · intro h; exact ⟨-l,-l+delta,by omega,by omega,by omega,by omega,by omega⟩

theorem tap_and_terminal_overlap
    (delta l x e : Int) (hd : 0≤delta) (hl : 0≤l) (hx : 0≤x) (he : 0≤e) :
    (∃ a b : Int, -l≤a ∧ a≤l ∧ -l≤b ∧ b≤l ∧
      -(x+x)≤a-b ∧ a-b≤x+x ∧ -(e+e)≤delta+a-b ∧ delta+a-b≤e+e)
      ↔ delta ≤ min (l+l) (x+x)+e+e := by
  constructor
  · intro h
    obtain ⟨a,b,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
    simp only [Int.min_def]
    split <;> omega
  · intro h
    refine ⟨-l,-l+min delta (min (l+l) (x+x)),?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      simp only [Int.min_def] at h ⊢
      repeat first | split at h | split | omega

theorem known_instant_impulse_returns_c_after_correction
    (r s leak A : Int) :
    let y0 := A+A*leak
    let y1 := A*(s+(r+s)*leak)
    y1-(r+s)*(y0-A)=A*s := by
  dsimp
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
             Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem normalized_terminal_midpoint_touch (gap e : Int) (hg : 0≤gap) (he : 0≤e) :
    (∃ y : Int, -e≤y ∧ y≤e ∧ gap-e≤y ∧ y≤gap+e) ↔ gap≤e+e := by
  constructor
  · intro h; obtain ⟨y,a,b,c,d⟩ := h; omega
  · intro h; exact ⟨e,by omega,by omega,by omega,by omega⟩

theorem matched_two_tap_energy_identity (a b x y : Int) :
    (a*a+b*b)*(x*x+y*y)-(a*x+b*y)*(a*x+b*y) =
                       (a*y-b*x)*(a*y-b*x) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
             Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem signed_probe_removes_fixed_pedestal (B C : Int) :
    (B+C)-(B-C)=C+C := by omega

theorem two_tick_rational_example (a b : Int)
    (ha : -1≤a ∧ a≤1) (hb : -1≤b ∧ b≤1) :
    8-1-1-2=8+1+1-6 ∧ a-2-(b-6)≥2 := by omega

end PassiveDynamics

#print axioms PassiveDynamics.eliminate_hidden_state
#print axioms PassiveDynamics.swapped_poles_with_delay_alias
#print axioms PassiveDynamics.zero_postdelay_input_is_blind
#print axioms PassiveDynamics.delayed_leakage_intersection
#print axioms PassiveDynamics.tap_and_terminal_overlap
#print axioms PassiveDynamics.known_instant_impulse_returns_c_after_correction
#print axioms PassiveDynamics.normalized_terminal_midpoint_touch
#print axioms PassiveDynamics.matched_two_tap_energy_identity
#print axioms PassiveDynamics.signed_probe_removes_fixed_pedestal

#print axioms PassiveDynamics.two_tick_rational_example
