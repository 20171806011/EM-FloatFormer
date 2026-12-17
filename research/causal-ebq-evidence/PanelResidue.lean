import Init

namespace PanelResidue

abbrev Label := Fin 4 × Bool × Bool
abbrev Code := Bool × Bool × Fin 4

def packCode (s q t : Int) : Code :=
  (decide (s % 4 = 3), decide (q % 3 = 1), Fin.ofNat 4 (t % 4).toNat)

def recover (c : Code) : Label :=
  (Fin.ofNat 4 ((if c.1 then 3 else 1) * c.2.2.val), c.1, c.2.1)

def peakI (p : Label) : Int := if p.2.1 then 3 else -3
def peakQ (p : Label) : Int := if p.2.2 then 4 else -4

theorem peakOnly : ∀ p : Label, recover (packCode (peakI p) (peakQ p)
    (p.1.val * peakI p)) = p := by
  have all : ∀ u : Fin 4, ∀ a b : Bool,
      recover (packCode (peakI (u,a,b)) (peakQ (u,a,b)) (u.val * peakI (u,a,b))) =
        (u,a,b) := by decide +kernel
  intro p
  exact all p.1 p.2.1 p.2.2

-- All off-peak contributions are multiples of the indicated moduli;
-- in particular their first moment is also a multiple of four.
theorem allMultiples (p : Label) (a b d : Int) :
    recover (packCode (peakI p + 4*a) (peakQ p + 3*b) (p.1.val * peakI p + 4*d)) = p := by
  unfold packCode
  rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left]
  exact peakOnly p

def labels : List Label :=
  [(0,false,false), (0,false,true), (0,true,false), (0,true,true),
   (1,false,false), (1,false,true), (1,true,false), (1,true,true),
   (2,false,false), (2,false,true), (2,true,false), (2,true,true),
   (3,false,false), (3,false,true), (3,true,false), (3,true,true)]

-- Two correct local answers (including the slot) determine the base label.
theorem alphabetBound {S : Type} (alphabet : List S) (write : Label → S)
    (decode : S → Label) (allowed : ∀ p, write p ∈ alphabet)
    (exactness : ∀ p, decode (write p) = p) : 16 ≤ alphabet.length := by
  have nd : labels.Nodup := by decide +kernel
  have sub : labels ⊆ alphabet.map decode := by
    intro p _
    exact List.mem_map.mpr ⟨write p, allowed p, exactness p⟩
  have h := nd.length_le_of_subset sub
  rw [List.length_map] at h
  exact h

-- Post-freeze algebra, not an additional scored control.
theorem commonGainTwo (s q t : Int) :
    (recover (packCode (4*s) (4*q) (4*t))).1 = 0 := by
  have hs : (4*s)%4 = 0 := by omega
  have ht : (4*t)%4 = 0 := by omega
  unfold recover packCode
  rw [hs,ht]
  rfl

end PanelResidue

#print axioms PanelResidue.peakOnly
#print axioms PanelResidue.allMultiples
#print axioms PanelResidue.alphabetBound
#print axioms PanelResidue.commonGainTwo
