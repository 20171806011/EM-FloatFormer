import TwoTick
namespace FlipBudget

variable {d q b : Nat} {F : Word → Nat} {e : Rat}

/-- Both tasks have exactly the same one-step collisions on input symbols,
from *every* current value and at *every* phase. -/
theorem fanout (t x y i j : Nat) :
    (Xstep t x i=Xstep t x j ↔ select t i=select t j) ∧
    (Ystep t y i=Ystep t y j ↔ select t i=select t j) := by
  constructor
  · unfold Xstep select
    by_cases h : t%2=0
    · simp only [ite_eq_left h]; omega
    · simp only [ite_eq_right h]; omega
  · unfold Ystep
    constructor
    · intro h
      have a := congrArg (fun z => y ^^^ z) h
      change y ^^^ (y ^^^ dir (select t i))=y ^^^ (y ^^^ dir (select t j)) at a
      rw [xor_cancel,xor_cancel] at a
      exact dir_injective a
    · intro h; rw [h]

/-- Rational forecasts measured in units of 1/(8*d*d) probability. -/
def Physical (d : Nat) (F : Word → Nat) (e : Rat) (b : Nat) :=
  ∃ (tag : Word → Reg b) (enc : Nat → Reg b → Nat → Nat) (out : Nat → Reg b → Rat),
    (∀ u i, Legal d u → i<d → enc u.length (tag u) i≤b ∧
      tag (i::u)=flip (tag u) (enc u.length (tag u) i)) ∧ Accurate d F tag out e

def Abstract (d : Nat) (F : Word → Nat) (e : Rat) (q : Nat) :=
  ∃ (tag : Word → Nat) (step : Nat → Nat → Nat → Nat) (out : Nat → Nat → Rat),
    (∀ w, Legal d w → tag w<q) ∧
    (∀ w i, Legal d w → i<d → tag (i::w)=step w.length (tag w) i) ∧ Accurate d F tag out e

theorem scaled {α : Type} {tag : Word → α} {dec : Nat → α → Nat}
    (h : 0≤e) (eq : ∀ u, Legal d u → dec u.length (tag u)=F u) :
    Accurate d F tag (fun t p => ((8*d+dec t p:Nat):Rat)) e := by
  intro u hu
  simp only [eq u hu]
  grind

theorem from_strong (pos : 0≤e) (h : Strong d F b) : Physical d F e b := by
  obtain ⟨tag,enc,dec,mob,eq⟩ := h
  exact ⟨tag,enc,_,mob,scaled pos eq⟩

theorem to_weak (small : e<1/2) (h : Physical d F e b) : Weak d F b := by
  obtain ⟨tag,enc,out,mob,acc⟩ := h
  exact ⟨tag,reduce_error acc small,fun u i a c => (hamming _ _).mp ⟨_,mob u i a c⟩⟩

theorem abstract_lift (f : Reaches d F) (pos : 0≤e) (small : e<1/2)
    (up : 4*d≤q → Labels d F q) : Abstract d F e q ↔ 4*d≤q := by
  constructor
  · rintro ⟨tag,step,out,bd,_,acc⟩
    exact abstract_min f _ bd (reduce_error acc small)
  · intro h
    obtain ⟨tag,step,dec,eq,trans⟩ := up h
    exact ⟨tag,step,_,fun w g => (eq w g).1,trans,scaled pos (fun w g => (eq w g).2)⟩

/-- The error parameter is in integer-mass units. -/
theorem result (s : Size d) (pos : 0≤e) (small : e<1/2) (q b : Nat) :
    (Abstract d X e q ↔ 4*d≤q) ∧
    (Abstract d Y e q ↔ 4*d≤q) ∧
    (Physical d X e b ↔ d+2≤b) ∧
    (Physical d Y e b ↔ d-1≤b) :=
  ⟨abstract_lift (reaches_X s) pos small (labels_exact s q).1.mpr,
   abstract_lift (reaches_Y s) pos small (labels_exact s q).2.mpr,
   ⟨fun h => necessary_X s (to_weak small h),fun h => from_strong pos (achieve_X s h)⟩,
   ⟨fun h => necessary_Y s (to_weak small h),fun h => from_strong pos (achieve_Y s h)⟩⟩

end FlipBudget

#print axioms FlipBudget.fanout
#print axioms FlipBudget.scaled
#print axioms FlipBudget.from_strong
#print axioms FlipBudget.to_weak
#print axioms FlipBudget.abstract_lift
#print axioms FlipBudget.result
