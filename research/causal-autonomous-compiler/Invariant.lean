import RowWrite
namespace Rotor
open Rolling Bridge

variable {s b L d i j a x : Nat} {P : Device} {h : Bool} {w : Reg b}
    {K : Key s d L P}

def view (K : Key s d L P) (w : Reg b) (h : Bool) (i : Nat) :=
  walk P (payload d (row K w h)) (originAt K w h) i

structure Ready (K : Key s d L P) (w : Reg b) (h : Bool) (i x : Nat) : Prop where
  pos : i<L
  clock : Pattern s L w (block L h i)
  bound : originAt K w h<2^L
  fresh : h=true → K.virgin=true → originAt K w h≠P.seed
  snapshot : ∀ j, j<i → (row K w h j).testBit 0=(originAt K w h).testBit j
  correct : view K w h i=x

theorem ready_init (p : 0<L) (fin : Finite d L P) (K : Key s d L P) (b : Nat) :
    Ready K (initial b) false 0 P.seed := by
  refine ⟨p,phase_initial s b p,?_,?_,?_,?_⟩
  · rw [virgin_origin];exact fin.init
  · intro e;cases e
  · intro j l;omega
  · rw [view,virgin_origin,walk]

theorem extend_bits (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) (u : j<i+1) :
    (row K (push K w h i a) h j).testBit 0=(originAt K w h).testBit j := by
  by_cases p : j=i
  · rw [p,pushed cap size old.pos t,want,(pair_read _ _).2]
  · rw [pushed_earlier cap size old.pos t _ _ _ (by omega),old.snapshot j (by omega)]

theorem extend_state (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) :
    walk P (payload d (row K (push K w h i a) h)) (originAt K w h) (i+1)=P.step x a := by
  have same (j : Nat) (u : j<i) :
      payload d (row K (push K w h i a) h) j=payload d (row K w h) j := by
    rw [payload,payload,pushed_earlier cap size old.pos t _ _ _ u]
  have z := old.correct
  unfold view at z
  rw [walk,walk_away _ _ same,z,payload,pushed cap size old.pos t,want,
    (pair_read _ _).1,Nat.mod_eq_of_lt t]

theorem row_complete (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) (last : i+1=L) :
    snap L (row K (push K w h i a) h) 0=originAt K w h := by
  apply pack_recovers _ _ old.bound
  intro j l
  rw [Nat.zero_add]
  exact extend_bits cap size old t (by omega)

theorem swap_origin (cap : d≤2^s) (size : wires s L≤b)
    (old : Ready K w h i x) (t : a<d) (last : i+1=L) :
    originAt K (push K w h i a) (!h)=P.step x a := by
  have off : ¬ ((!h)=false ∧ K.virgin=true ∧
      snap L (row K (push K w h i a) h) 0=P.seed) := by
    rintro ⟨q,l,z⟩
    rw [row_complete cap size old t last] at z
    exact old.fresh (by cases h <;> simp_all) l z
  rw [originAt,Bool.not_not,startAt,ite_eq_right off,image,row_complete cap size old t last]
  have z := extend_state cap size old t
  rwa [last] at z

end Rotor

#print axioms Rotor.ready_init
#print axioms Rotor.extend_bits
#print axioms Rotor.extend_state
#print axioms Rotor.row_complete
#print axioms Rotor.swap_origin
