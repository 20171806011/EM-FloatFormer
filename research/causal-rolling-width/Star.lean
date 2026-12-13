import Model
namespace Rolling

variable {d r k b : Nat} {F : Word → Nat}

noncomputable def move (p q : Reg b) : Nat := by
  classical
  exact if h : One p q then Classical.choose h else 0

theorem valid_move {p q : Reg b} (h : Sparse p q) : move p q≤b ∧ q=flip p (move p q) := by
  have z := (hamming p q).mpr h
  unfold move
  rw [dite_eq_left z]
  exact Classical.choose_spec z

theorem fanout (sep : ∀ i j, i<d → j<d → F [i]=F [j] → i=j) (h : Weak d F b) :
    d≤b+1 := by
  obtain ⟨tag,a,mob⟩ := h
  let pick := fun i => move (tag []) (tag [i])
  have v (i : Nat) (e : i<d) : pick i≤b ∧ tag [i]=flip (tag []) (pick i) :=
    valid_move (mob [] i trivial e)
  apply count (f:=pick)
  refine ⟨fun i e => Nat.lt_succ_of_le (v i e).1,?_⟩
  intro i j e ej eq
  have ei : i<d := by omega
  have t : tag [i]=tag [j] := by rw [(v i ei).2,(v j ej).2,eq]
  have t' := a [i] [j] ⟨trivial,ei⟩ ⟨trivial,ej⟩ rfl t
  have := sep _ _ ei ej t'
  omega

theorem x_fanout (s : Size r k d) (h : Weak d (X d k) b) : d≤b+1 :=
  fanout (fun _ _ hi hj => (letters s 0 0 hi hj).1.mp) h

theorem y_fanout (s : Size r k d) (h : Weak d (Y r k) b) : d≤b+1 :=
  fanout (fun _ _ hi hj => (letters s 0 0 hi hj).2.mp) h

def writeY (_ : Nat) (_ : Reg b) (a : Nat) := a

theorem realize_Y (_s : Size r k d) (p : d-1≤b) : Realize d (Y r k) b := by
  refine ⟨writeY,fun _ => read (dir r k),?_,?_⟩
  · intro u i _ e; unfold writeY; omega
  · intro w g
    change read (dir r k) (run (writeY (b:=b)) w)=Y r k w
    induction w with
    | nil => simp [run,Y,read_initial]
    | cons i w ih =>
      have := g.2
      rw [run,Y,Ystep,show writeY w.length (run (writeY (b:=b)) w) i=i by rfl]
      rw [read_update _ (dir_zero r k) _ (by omega),ih g.1]

theorem walk_exact (s : Size r k d) {e : Rat} (h : 0≤e) (small : e<1/2) (b : Nat) :
    Physical d (d^k) (Y r k) e b ↔ d-1≤b := by
  constructor
  · intro a
    have := y_fanout s (weak small a)
    omega
  · exact fun p => exact_ok h (realize_Y s p)

end Rolling

#print axioms Rolling.valid_move
#print axioms Rolling.fanout
#print axioms Rolling.x_fanout
#print axioms Rolling.y_fanout
#print axioms Rolling.realize_Y
#print axioms Rolling.walk_exact
