import Std
namespace FixedProbe

def step (u v : Int) : Prop := u-1 ≤ v ∧ v ≤ u+1

theorem common_neighbors (u v : Int) :
    (step u v ∧ step u (v+1)) ↔ (u=v ∨ u=v+1) := by
  unfold step
  omega

def sq (a : Int) : Int := a*a

theorem strict_threshold_hinge (e t v : Int) :
    (e+sq v<t ∧ t≤e+sq (v+1)) ↔
    (t-sq (v+1)≤e ∧ e≤t-sq v-1) := by omega

def W (a z : Int) := a*z + a*z + z*z

theorem center (a z : Int) : sq (a+z) = sq a + W a z := by
  simp only [sq, W, Int.add_mul, Int.mul_add, Int.mul_comm z a]
  ac_rfl

theorem centered_hinge (e t c a z : Int) :
    (c+e+W a z<t ∧ t≤c+e+W a (z+1)) ↔
    (t-c-W a (z+1)≤e ∧ e≤t-c-W a z-1) := by omega

def Advance (prev : Int → Int → Prop) (allowed : Int → Prop)
    (cost : Int → Int) (z out : Int) : Prop :=
  allowed z ∧ ∃ u e, step u z ∧ prev u e ∧ out=e+cost z

theorem advance_three (prev : Int → Int → Prop) (allowed : Int → Prop)
    (cost : Int → Int) (z out : Int) :
    Advance prev allowed cost z out ↔
    allowed z ∧ (prev (z-1) (out-cost z) ∨
      prev z (out-cost z) ∨ prev (z+1) (out-cost z)) := by
  constructor
  · rintro ⟨hz,u,e,hu,hp,he⟩
    have he' : e=out-cost z := by omega
    have hu' : u=z-1 ∨ u=z ∨ u=z+1 := by unfold step at hu; omega
    subst e
    rcases hu' with h|h|h
    · exact ⟨hz, Or.inl (h ▸ hp)⟩
    · exact ⟨hz, Or.inr (Or.inl (h ▸ hp))⟩
    · exact ⟨hz, Or.inr (Or.inr (h ▸ hp))⟩
  · rintro ⟨hz, h⟩
    rcases h with h|h|h
    · exact ⟨hz, z-1, out-cost z, by unfold step; omega, h, by omega⟩
    · exact ⟨hz, z, out-cost z, by unfold step; omega, h, by omega⟩
    · exact ⟨hz, z+1, out-cost z, by unfold step; omega, h, by omega⟩

-- Trace is the semantics of a path, grown at one endpoint at a time.
inductive Trace (base : Int → Int → Prop) (allowed : Nat → Int → Prop)
    (cost : Int → Int) : Nat → Int → Int → Prop
  | init {z e} : base z e → Trace base allowed cost 0 z e
  | extend {n u z e} : Trace base allowed cost n u e →
      step u z → allowed (n+1) z → Trace base allowed cost (n+1) z (e+cost z)

def DP (base : Int → Int → Prop) (allowed : Nat → Int → Prop)
    (cost : Int → Int) : Nat → Int → Int → Prop
  | 0,z,e => base z e
  | n+1,z,e => Advance (DP base allowed cost n) (allowed (n+1)) cost z e

theorem dp_exact (base : Int → Int → Prop) (allowed : Nat → Int → Prop)
    (cost : Int → Int) (n : Nat) (z e : Int) :
    DP base allowed cost n z e ↔ Trace base allowed cost n z e := by
  induction n generalizing z e with
  | zero =>
    constructor
    · exact Trace.init
    · intro h
      cases h with | init h => exact h
  | succ n ih =>
    constructor
    · rintro ⟨hz,u,y,hs,hp,he⟩
      subst e
      exact Trace.extend ((ih u y).mp hp) hs hz
    · intro h
      cases h with
      | @extend _ u _ y htr hs hz =>
        exact ⟨hz,u,y,hs,(ih u y).mpr htr,rfl⟩

theorem glue_iff
    (l r : Int → Int → Prop) (z t : Int) :
    (∃ u v x y, l u x ∧ r v y ∧ step u z ∧ step u (z+1) ∧
      step v z ∧ step v (z+1) ∧ x+y+sq z<t ∧ t≤x+y+sq (z+1)) ↔
    (∃ u v x y, l u x ∧ r v y ∧ (u=z ∨ u=z+1) ∧ (v=z ∨ v=z+1) ∧
      t-sq (z+1)≤x+y ∧ x+y≤t-sq z-1) := by
  constructor
  · rintro ⟨u,v,x,y,hl,hr,h1,h2,h3,h4,h5,h6⟩
    exact ⟨u,v,x,y,hl,hr,(common_neighbors u z).mp ⟨h1,h2⟩,
      (common_neighbors v z).mp ⟨h3,h4⟩,
      (strict_threshold_hinge (x+y) t z).mp ⟨h5,h6⟩⟩
  · rintro ⟨u,v,x,y,hl,hr,hu,hv,ha,hb⟩
    obtain ⟨h1,h2⟩ := (common_neighbors u z).mpr hu
    obtain ⟨h3,h4⟩ := (common_neighbors v z).mpr hv
    obtain ⟨h5,h6⟩ := (strict_threshold_hinge (x+y) t z).mpr ⟨ha,hb⟩
    exact ⟨u,v,x,y,hl,hr,h1,h2,h3,h4,h5,h6⟩

theorem scan_skip_left (x y y' lo : Int) (h : x+y<lo) (hy : y'≤y) :
    x+y'<lo := by omega
theorem scan_skip_right (x x' y hi : Int) (h : hi<x+y) (hx : x≤x') :
    hi<x'+y := by omega

#print axioms common_neighbors
#print axioms strict_threshold_hinge
#print axioms center
#print axioms centered_hinge
#print axioms advance_three
#print axioms dp_exact
#print axioms glue_iff
#print axioms scan_skip_left
#print axioms scan_skip_right
end FixedProbe
