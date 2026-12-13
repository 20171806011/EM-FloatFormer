import Compiler
namespace Bridge
open Rolling

abbrev Goal (α : Type) := Word → α → Prop
variable {α β : Type} {G : Goal α} {H : Goal β} {L s b d : Nat}

def Logical (d : Nat) (G : Goal α) (L : Nat) :=
  ∃ (P : Machine) (out : Nat → Nat → α), Bounded d L P ∧
    ∀ w, Legal d w → G w (out w.length (state P w))

def Writable (d : Nat) (G : Goal α) (b : Nat) :=
  ∃ (enc : Encoder b) (out : Nat → Reg b → α),
    (∀ u i, Legal d u → i<d → enc u.length (run enc u) i≤b) ∧
    ∀ w, Legal d w → G w (out w.length (run enc w))

def Best (f : Nat → Prop) (n : Nat) := f n ∧ ∀ j, f j → n≤j

def mirror (enc : Encoder b) : Machine :=
  ⟨encode (initial b),fun t z a => encode (flip (decode b z) (enc t (decode b z) a))⟩

theorem mirror_eq (enc : Encoder b) (u : Word) : state (mirror enc) u=encode (run enc u) := by
  induction u with
  | nil => rfl
  | cons a w ih =>
    rw [state,run,ih]
    simp only [mirror,inverse]

theorem forget_writes (p : Writable d G b) : Logical d G b := by
  obtain ⟨enc,out,_,h⟩ := p
  refine ⟨mirror enc,fun t z => out t (decode b z),?_,?_⟩
  · intro u _
    rw [mirror_eq]
    exact pack_bound b _
  · intro u l
    rw [mirror_eq]
    simpa only [inverse] using h u l

theorem end_to_end (cap : d≤2^s) (p : Logical d G L) (c : width s L≤b) :
    Writable d G b := by
  obtain ⟨P,out,h,a⟩ := p
  obtain ⟨enc,dec,m,g⟩ := compiler cap h c
  refine ⟨enc,fun t z => out t (dec t z),m,?_⟩
  intro w l
  dsimp only
  rw [g w l]
  exact a _ l

theorem cost (cap : d≤2^s) (l : Best (Logical d G) L) (w : Best (Writable d G) b) :
    L≤b ∧ b≤2*(2*2^s-1)*L := by
  have a := w.2 _ (end_to_end cap l.1 (Nat.le_refl _))
  rw [width,cellSize,Nat.pow_succ,Nat.mul_comm (2^s) 2,Nat.mul_right_comm] at a
  exact ⟨l.2 _ (forget_writes w.1),a⟩

theorem ratio {u v : Nat} (cap : d≤2^s)
    (l : Best (Logical d G) L) (r : Best (Logical d H) L)
    (x : Best (Writable d G) u) (y : Best (Writable d H) v) :
    u≤2*(2*2^s-1)*v ∧ v≤2*(2*2^s-1)*u := by
  obtain ⟨a,c⟩ := cost cap l x
  obtain ⟨e,g⟩ := cost cap r y
  exact ⟨Nat.le_trans c (Nat.mul_le_mul_left _ e),Nat.le_trans g (Nat.mul_le_mul_left _ a)⟩

theorem binary (l : Best (Logical 2 G) L) (w : Best (Writable 2 G) b) : L≤b ∧ b≤6*L :=
  cost (s:=1) (by decide) l w

theorem one_name (l : Logical d G 0) : Writable d G 0 :=
  end_to_end (s:=d) (Nat.le_of_lt Nat.lt_two_pow_self) l (by simp [width])

end Bridge

#print axioms Bridge.mirror_eq
#print axioms Bridge.forget_writes
#print axioms Bridge.end_to_end
#print axioms Bridge.cost
#print axioms Bridge.ratio
#print axioms Bridge.binary
#print axioms Bridge.one_name
