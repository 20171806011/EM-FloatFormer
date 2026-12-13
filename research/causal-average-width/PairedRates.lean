import LegacyWindow
namespace Window
open Rolling Bridge Beacon

variable {k b : Nat}

def ExactLegacy (k letter b : Nat) :=
  ∃ (enc : Encoder b) (out : Report b), Admissible 8 enc ∧
     ∀ w, Legal 8 w → (law48 k w letter : Rat)=48*out w.length (run enc w)

theorem old_floor (x y : Bool) (a : Nat) : 2≤row48 x y a ∧ row48 x y a≤18 := by
  unfold row48 high48
  cases x <;> cases y <;> split <;> simp <;> try (split <;> decide)

theorem old_channels (k : Nat) (h : Word) :
    (law48 k h 0 : Rat)=48*oldP ((track (hard k) h).testBit 0) ∧
    (law48 k h 1 : Rat)=48*oldP ((track (easy k) h).testBit 0) := by
  unfold law48
  cases (track (hard k) h).testBit 0 <;> cases (track (easy k) h).testBit 0 <;> decide +kernel

theorem old_both (p : 0<k) : ExactLegacy k 0 (7*k) ∧ ExactLegacy k 1 (3*k) := by
  have u : 0<3*k := by omega
  obtain ⟨f,F,a,l⟩ := frame u (three_spaced p).bound
    (cover_pad (rows_cover p) (Nat.le_refl _))
  obtain ⟨g,G,c,t⟩ := frame u (seven_bound u) (cover_pad (seven_cover u) (Nat.le_refl _))
  constructor
  · refine ⟨f,(fun i z => oldP ((F i z).testBit 0)),a,?_⟩
    intro w q
    simp only [l w q]
    exact (old_channels k w).1
  · refine ⟨g,(fun i z => oldP ((G i z).testBit 0)),c,?_⟩
    intro w q
    simp only [t w q]
    exact (old_channels k w).2

theorem original_comparison :
    ExactLegacy 4 1 12 ∧ ExactLegacy 4 0 28 ∧ ∀ b, b≤12 →
    ∀ enc : Encoder b, Admissible 8 enc → ∀ out : Report b,
      (↑((16*4*48^15):Nat) : Rat) < 20480 * bill enc out penaltyA ∧
      (↑((16*32*48^15):Nat) : Rat) < 655360 * bill enc out penaltyB :=
  ⟨(old_both (k:=4) (by decide)).2,(old_both (k:=4) (by decide)).1,
    fun _ l _ a out => legacy_endpoints l a out⟩

end Window

#print axioms Window.old_floor
#print axioms Window.old_channels
#print axioms Window.old_both
#print axioms Window.original_comparison
