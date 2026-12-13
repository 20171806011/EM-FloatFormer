import Autonomous
namespace Rotor
open Rolling Bridge

variable {α β : Type} {G : Goal α} {H : Goal β} {s b L d : Nat}

def Ordinary (d : Nat) (G : Goal α) (L : Nat) :=
  ∃ P : Device, ∃ out : Nat → α, Finite d L P ∧
    ∀ w, Legal d w → G w (out (path P w))

def OneWrite (d : Nat) (G : Goal α) (b : Nat) :=
  ∃ E : Writer b, ∃ out : Reg b → α, legalMoves d E ∧
    ∀ w, Legal d w → G w (out (execute E w))

def direct (E : Writer b) : Device :=
  ⟨encode (initial b),fun x a => encode (flip (decode b x) (E (decode b x) a))⟩

theorem direct_ok (E : Writer b) (d : Nat) : Finite d b (direct E) :=
  ⟨pack_bound _ _,fun _ _ _ _ => pack_bound _ _⟩

theorem direct_path (E : Writer b) (w : Word) : path (direct E) w=encode (execute E w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [path,ih,execute]
    simp only [direct,inverse]

theorem ordinary_lower (h : OneWrite d G b) : Ordinary d G b := by
  obtain ⟨E,out,_,q⟩ := h
  refine ⟨direct E,fun x => out (decode b x),direct_ok E d,?_⟩
  intro w l
  rw [direct_path]
  simpa only [inverse] using q w l

theorem autonomous (p : 0<d) (cap : d≤2^s) (h : Ordinary d G L)
    (room : 4*2^s*L≤b) : OneWrite d G b := by
  obtain ⟨P,out,fin,ok⟩ := h
  have eq : wires s L=4*2^s*L := by
    rw [wires,cellSize,Nat.pow_succ,show 4=2*2 by decide];ac_rfl
  obtain ⟨E,view,moves,exactly⟩ := compile_autonomous p cap (by rwa [eq] : wires s L≤b) fin
  refine ⟨E,fun w => out (view w),moves,?_⟩
  intro w l
  dsimp only
  rw [exactly w l]
  exact ok _ l

theorem cost (p : 0<d) (cap : d≤2^s) (orig : Best (Ordinary d G) L)
    (phys : Best (OneWrite d G) b) : L≤b ∧ b≤4*2^s*L :=
  ⟨orig.2 _ (ordinary_lower phys.1),phys.2 _ (autonomous p cap orig.1 (Nat.le_refl _))⟩

theorem ratio {u v : Nat} (p : 0<d) (cap : d≤2^s)
    (l : Best (Ordinary d G) L) (r : Best (Ordinary d H) L)
    (x : Best (OneWrite d G) u) (y : Best (OneWrite d H) v) :
    u≤4*2^s*v ∧ v≤4*2^s*u := by
  obtain ⟨a,c⟩ := cost p cap l x
  obtain ⟨e,g⟩ := cost p cap r y
  exact ⟨Nat.le_trans c (Nat.mul_le_mul_left _ e),Nat.le_trans g (Nat.mul_le_mul_left _ a)⟩

theorem binary (orig : Best (Ordinary 2 G) L) (phys : Best (OneWrite 2 G) b) :
    L≤b ∧ b≤8*L := cost (s:=1) (by decide) (by decide) orig phys

theorem trivial_word (p : 0<d) (h : Ordinary d G 0) : OneWrite d G 0 :=
  autonomous p (s:=d) (Nat.le_of_lt Nat.lt_two_pow_self) h (by simp)

end Rotor

#print axioms Rotor.direct_ok
#print axioms Rotor.direct_path
#print axioms Rotor.ordinary_lower
#print axioms Rotor.autonomous
#print axioms Rotor.cost
#print axioms Rotor.ratio
#print axioms Rotor.binary
#print axioms Rotor.trivial_word
