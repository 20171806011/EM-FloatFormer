import NoClock
namespace Rotor
open Rolling Bridge

variable {s b d L q i a : Nat} {w : Reg b} {P : Device} {K : Key s d L P}

/-- Independent cell interface; unlike a global transducer, every old
word must service every requested new data value and invert the marker. -/
def PhaseCell (q b : Nat) :=
  ∃ (pick : Reg b → Nat → Nat) (value : Reg b → Nat) (mark : Reg b → Bool),
    ∀ w i, i<q → pick w i≤b ∧ value (flip w (pick w i))=i ∧
      mark (flip w (pick w i)) = !(mark w)

theorem cell_floor (h : PhaseCell q b) : q≤b := by
  obtain ⟨pick,value,mark,ok⟩ := h
  let w := initial b
  have nz (i : Nat) (l : i<q) : pick w i≠0 := by
    intro e
    have z := (ok w i l).2.2
    rw [e,zero_move] at z
    cases t : mark w <;> simp [t] at z
  apply count (f:=fun i => pick w i-1)
  constructor
  · intro i t
    have a := nz i t
    have l := (ok w i t).1
    dsimp only;omega
  · intro i j t l u
    have a := nz i (by omega)
    have c := nz j l
    dsimp only at u
    have eq : pick w i=pick w j := by omega
    have vi := (ok w i (by omega)).2.1
    rw [eq,(ok w j l).2.1] at vi
    omega

theorem first_wire (s i : Nat) : wire s 0 i=i+1 := by
  simp [wire,addr]

theorem cell_exact (s b : Nat) : PhaseCell (cellSize s) b ↔ cellSize s≤b := by
  refine ⟨cell_floor,?_⟩
  intro t
  refine ⟨fun w i => wire s 0 (data s w 0 ^^^ i),fun w => data s w 0,fun w => parity s w 0,?_⟩
  intro w i l
  have h : data s w 0 ^^^ i < cellSize s := Nat.xor_lt_two_pow (data_bound _ _ _) l
  have v : wire s 0 (data s w 0 ^^^ i)≤b := by rw [first_wire];omega
  dsimp only
  exact ⟨v,by rw [data_here w h v,xor_cancel],
    by rw [parity_step w h v,ite_eq_left rfl]⟩

theorem never_stay (K : Key s d L P) (w : Reg b) (a : Nat) : 0<writer K w a := by
  unfold writer act wire addr
  rw [ite_eq_right (by omega : ¬_+1=0)]
  omega

theorem flips_one (l : 0<L) (p : 0<d) (cap : d≤2^s) (size : wires s L≤b)
    (fin : Finite d L P) (K : Key s d L P) {u : Word} (ok : Legal d u) (z : a<d) :
    let old := execute (writer K (b:=b)) u
    let new := execute (writer K (b:=b)) (a::u)
    Sparse old new ∧ old≠new := by
  let old := execute (writer K (b:=b)) u
  have y := (implementation l p cap size fin K).1 _ _ ok z
  have j := never_stay K old a
  change writer K old a≤b at y
  dsimp only [execute]
  refine ⟨(hamming _ _).mp ⟨_,y,rfl⟩,?_⟩
  intro e
  let idx : Fin b := ⟨writer K old a-1,by omega⟩
  have f : old idx = flip old (writer K old a) idx := congrFun e idx
  rw [Rolling.flip,ite_eq_left (show idx.val+1=writer K old a by unfold idx;dsimp;omega)] at f
  cases z : old idx <;> simp [z] at f

end Rotor

#print axioms Rotor.cell_floor
#print axioms Rotor.first_wire
#print axioms Rotor.cell_exact
#print axioms Rotor.never_stay
#print axioms Rotor.flips_one
