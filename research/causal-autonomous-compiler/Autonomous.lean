import Advance
namespace Rotor
open Rolling Bridge

variable {s b L d i a x : Nat} {P : Device} {h : Bool} {w : Reg b}
    {K : Key s d L P}

/-- The type of a write selector contains neither time nor a history. -/
abbrev Writer (b : Nat) := Reg b → Nat → Nat

def execute (E : Writer b) : Word → Reg b
  | [] => initial b
  | a::u => flip (execute E u) (E (execute E u) a)

def legalMoves (d : Nat) (E : Writer b) :=
  ∀ u a, Legal d u → a<d → E (execute E u) a≤b

def Implement (d : Nat) (P : Device) (b : Nat) :=
  ∃ E : Writer b, ∃ out : Reg b → Nat, legalMoves d E ∧
    ∀ u, Legal d u → out (execute E u)=path P u

def writer (K : Key s d L P) : Writer b :=
  fun w a => act K w (bank L (phase s L w)) (place L (phase s L w)) a

def reader (K : Key s d L P) (w : Reg b) :=
  view K w (bank L (phase s L w)) (place L (phase s L w))

theorem writer_eq (old : Ready K w h i x) (a : Nat) :
    writer K w a=act K w h i a := by
  rw [writer,phase_eq old.clock,(decode_block old.pos h).1,(decode_block old.pos h).2]

theorem reader_eq (old : Ready K w h i x) : reader K w=x := by
  rw [reader,phase_eq old.clock,(decode_block old.pos h).1,(decode_block old.pos h).2]
  exact old.correct

theorem invariant (l : 0<L) (p : 0<d) (cap : d≤2^s) (size : wires s L≤b)
    (fin : Finite d L P) (K : Key s d L P) {u : Word} (ok : Legal d u) :
    ∃ h i, Ready K (execute (writer K (b:=b)) u) h i (path P u) := by
  induction u with
  | nil => exact ⟨false,0,ready_init l fin K b⟩
  | cons a u ih =>
    obtain ⟨h,i,old⟩ := ih ok.1
    rw [execute,writer_eq old]
    exact advance p cap size old ok.2 (bounded_path fin ok)

theorem implementation (l : 0<L) (p : 0<d) (cap : d≤2^s) (size : wires s L≤b)
    (fin : Finite d L P) (K : Key s d L P) :
    legalMoves d (writer K (b:=b)) ∧
    ∀ u, Legal d u → reader K (execute (writer K (b:=b)) u)=path P u := by
  constructor
  · intro u a ok small
    obtain ⟨h,i,w⟩ := invariant l p cap size fin K ok
    rw [writer_eq w]
    exact act_bound K _ h cap size w.pos small
  · intro u ok
    obtain ⟨_,_,w⟩ := invariant l p cap size fin K ok
    exact reader_eq w

theorem compile_autonomous (p : 0<d) (cap : d≤2^s) (size : wires s L≤b)
    (fin : Finite d L P) : Implement d P b := by
  by_cases q : L=0
  · subst L
    refine ⟨fun _ _ => 0,fun _ => 0,fun _ _ _ _ => Nat.zero_le _,?_⟩
    intro u h
    have v := bounded_path fin h
    rw [Nat.pow_zero] at v
    exact Nat.eq_zero_of_le_zero (by omega : path P u≤0) |>.symm
  · obtain ⟨K⟩ := key_exists p cap fin
    exact ⟨writer K,reader K,implementation (by omega) p cap size fin K⟩

end Rotor

#print axioms Rotor.writer_eq
#print axioms Rotor.reader_eq
#print axioms Rotor.invariant
#print axioms Rotor.implementation
#print axioms Rotor.compile_autonomous
