import Fixed
namespace Beacon
open Rolling

variable {r k d : Nat}

theorem mismatch (s : Fit r k d) :
    gap (track (hx r k d) [0,0]) (track (hx r k d) [0,1])=0 ∧
    gap (track (hy r k) [0,0]) (track (hy r k) [0,1])=1/4 := by
  have p := pos s.toSize
  have l := big s.toSize
  have n := long s
  have g : 1<d^(k-1) := by
    have b := s.slots
    have y := Nat.pow_le_pow_right p (show 1≤k-1 by omega)
    rw [Nat.pow_one] at y
    omega
  have x0 : hx r k d 0 0=0 := by simp [hx,Xstep,mix,turn_zero]
  have x1 : hx r k d 0 1=1 := by simp [hx,Xstep,mix,turn_zero]
  have y0 : hy r k 0 0=0 := by simp [hy,turn_zero,col_zero]
  have y1 : hy r k 0 1=2^(k*r)-1 := by simp [hy,turn_zero,col,glyph]
  constructor
  · change gap (hx r k d (hx r k d 0 0) 0) (hx r k d (hx r k d 0 1) 0)=0
    rw [dichotomy,x0,x1,xlow s _ p,xlow s _ p,Nat.div_eq_of_lt g,Nat.zero_div]
    simp
  · change gap (hy r k (hy r k 0 0) 0) (hy r k (hy r k 0 1) 0)=1/4
    rw [dichotomy,y0,y1,ylow s,ylow s,turn_at _ (npos s),turn_at _ (npos s)]
    simp [show 1≠k*r by omega,show 1<k*r by omega]

/-- Incorrect relaxation for this problem: an all-history writer
can reset the sole physical bit to the target bit at every tick. -/
def Leaky (d : Nat) (A : Rule) (b : Nat) :=
  ∃ (tag : Word → Reg b) (out : Nat → Reg b → Rat),
    (∀ w a, Legal d w → a<d → Sparse (tag w) (tag (a::w))) ∧
    (∀ w, Legal d w → out w.length (tag w)=forecast (track A w))

theorem leaked_bit (d : Nat) (A : Rule) : Leaky d A 1 := by
  refine ⟨fun w _ => (track A w).testBit 0,
    fun _ p => if p ⟨0,by decide⟩ then (3:Rat)/8 else 1/8,?_,fun _ _ => rfl⟩
  intro _ _ _ _ i j _ _
  exact Fin.ext (by omega)

theorem leaky_gap (s : Fit r k d) :
    Leaky d (hx r k d) 1 ∧ Leaky d (hy r k) 1 ∧
    ¬Works d (hx r k d) 0 1 ∧ ¬Works d (hy r k) 0 1 := by
  have b := big s.toSize
  have c := physical_bounds s (e:=0) (by grind) (by grind) 1
  refine ⟨leaked_bit _ _,leaked_bit _ _,?_,?_⟩
  · intro w
    have := (c.2.1 w).1
    omega
  · intro w
    have := c.2.2.mp w
    omega

end Beacon

#print axioms Beacon.mismatch
#print axioms Beacon.leaked_bit
#print axioms Beacon.leaky_gap
