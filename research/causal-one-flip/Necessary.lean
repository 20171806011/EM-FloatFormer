import Process
namespace FlipBudget

variable {d b : Nat} {F : Word → Nat}

/-- Equal simultaneous labels must imply equal target indices. -/
def Separates {α : Type} (d : Nat) (F : Word → Nat) (tag : Word → α) :=
  ∀ u v, Legal d u → Legal d v → u.length=v.length → tag u=tag v → F u=F v

/-- A relaxation for the converse. Even if a writer were told the full
history, every actual label path must have this geometry. -/
def Weak (d : Nat) (F : Word → Nat) (b : Nat) :=
  ∃ tag : Word → Reg b, Separates d F tag ∧
    ∀ w i, Legal d w → i<d → Sparse (tag w) (tag (i::w))

/-- Actual finite implementation: only the register, time and fresh letter
are visible during the update, and only register and time at readout. -/
def Strong (d : Nat) (F : Word → Nat) (b : Nat) :=
  ∃ (tag : Word → Reg b) (enc : Nat → Reg b → Nat → Nat) (dec : Nat → Reg b → Nat),
    (∀ u i, Legal d u → i<d → enc u.length (tag u) i≤b ∧
      tag (i::u)=flip (tag u) (enc u.length (tag u) i)) ∧
    (∀ u, Legal d u → dec u.length (tag u)=F u)

theorem relax (h : Strong d F b) : Weak d F b := by
  obtain ⟨tag,enc,dec,a,c⟩ := h
  refine ⟨tag,?_,?_⟩
  · intro u v hu hv l e
    rw [← c u hu,← c v hv,l,e]
  · intro u i hu hi
    exact (hamming _ _).mp ⟨_,a u i hu hi⟩

/-- In whole-number mass units, two distinct true forecasts are at least
one apart. This allows arbitrary signed rational report errors below 1/2. -/
def Accurate {α : Type} (d : Nat) (F : Word → Nat) (tag : Word → α)
    (out : Nat → α → Rat) (e : Rat) :=
  ∀ u, Legal d u →
    out u.length (tag u)≤((8*d+F u:Nat):Rat)+e ∧
    ((8*d+F u:Nat):Rat)≤out u.length (tag u)+e

theorem reduce_error {α : Type} {tag : Word → α} {out : Nat → α → Rat} {e : Rat}
    (a : Accurate d F tag out e) (small : e<1/2) : Separates d F tag := by
  intro u v hu hv l eq
  have x := a u hu
  have y := a v hv
  rw [l,eq] at x
  have ab : (8*d+F u:Nat)<8*d+F v+1 := by
    apply Rat.natCast_lt_natCast.mp
    rw [Rat.natCast_add (8*d+F v) 1]
    grind
  have ba : (8*d+F v:Nat)<8*d+F u+1 := by
    apply Rat.natCast_lt_natCast.mp
    rw [Rat.natCast_add (8*d+F u) 1]
    grind
  omega

noncomputable def move (p q : Reg b) : Nat := by
  classical
  exact if h : One p q then Classical.choose h else 0

theorem valid_move {p q : Reg b} (h : Sparse p q) : move p q≤b ∧ q=flip p (move p q) := by
  have z := (hamming p q).mpr h
  unfold move
  rw [dite_eq_left z]
  exact Classical.choose_spec z

theorem x_small (i : Nat) (hi : i<4) : X [i]=i := by
  simp [X,Xstep]
  omega

theorem x_pair (i u : Nat) (hi : i<4) : X [u,i]=4*u+i := by
  rw [X, x_small i hi]
  simp [Xstep]
  omega

theorem y_one (u : Nat) : Y [u,0]=dir u := by simp [Y,Ystep,select,dir_zero]

theorem necessary_X (z : Size d) (h : Weak d X b) : d+2≤b := by
  obtain ⟨tag,sep,mob⟩ := h
  have big := z.big
  let f := fun i => move (tag []) (tag [i])
  let s := fun i u => move (tag [i]) (tag [u,i])
  have one (i : Nat) (hi : i<4) : Legal d [i] := ⟨trivial,by omega⟩
  have ft (i : Nat) (hi : i<4) : f i≤b ∧ tag [i]=flip (tag []) (f i) :=
    valid_move (mob [] i trivial (by omega))
  have st (i u : Nat) (hi : i<4) (hu : u<d) :
      s i u≤b ∧ tag [u,i]=flip (tag [i]) (s i u) :=
    valid_move (mob [i] u (one _ hi) hu)
  apply fork_width
  refine ⟨tag [],f,s,?_,?_,?_⟩
  · refine ⟨fun i hi => Nat.lt_succ_of_le (ft i hi).1,?_⟩
    intro i j ij hj eq
    have hi : i<4 := by omega
    have t : tag [i]=tag [j] := by rw [(ft i hi).2,(ft j hj).2,eq]
    have a := sep [i] [j] (one i hi) (one j hj) rfl t
    rw [x_small i hi,x_small j hj] at a
    omega
  · intro i hi
    refine ⟨fun u hu => Nat.lt_succ_of_le (st i u hi hu).1,?_⟩
    intro u v uv hv eq
    have hu : u<d := by omega
    have t : tag [u,i]=tag [v,i] := by rw [(st i u hi hu).2,(st i v hi hv).2,eq]
    have a := sep [u,i] [v,i] ⟨one i hi,hu⟩ ⟨one i hi,hv⟩ rfl t
    rw [x_pair i u hi,x_pair i v hi] at a
    omega
  · intro i j u v ij hj hu hv eq
    have hi : i<4 := by omega
    have t : tag [u,i]=tag [v,j] := by
      rw [(st i u hi hu).2,(st j v hj hv).2,(ft i hi).2,(ft j hj).2]
      exact eq
    have a := sep [u,i] [v,j] ⟨one i hi,hu⟩ ⟨one j hj,hv⟩ rfl t
    rw [x_pair i u hi,x_pair j v hj] at a
    omega

theorem necessary_Y (z : Size d) (h : Weak d Y b) : d-1≤b := by
  obtain ⟨tag,sep,mob⟩ := h
  let s := fun u => move (tag [0]) (tag [u,0])
  have big := z.big
  have one : Legal d [0] := ⟨trivial,by omega⟩
  have st (u : Nat) (hu : u<d) : s u≤b ∧ tag [u,0]=flip (tag [0]) (s u) :=
    valid_move (mob [0] u one hu)
  have m : Marks (b+1) d s := by
    refine ⟨fun i hi => Nat.lt_succ_of_le (st i hi).1,?_⟩
    intro i j ij hj eq
    have hi : i<d := by omega
    have t : tag [i,0]=tag [j,0] := by rw [(st i hi).2,(st j hj).2,eq]
    have a := sep [i,0] [j,0] ⟨one,hi⟩ ⟨one,hj⟩ rfl t
    rw [y_one,y_one] at a
    have := dir_injective a
    omega
  have := count m
  omega

end FlipBudget

#print axioms FlipBudget.relax
#print axioms FlipBudget.reduce_error
#print axioms FlipBudget.valid_move
#print axioms FlipBudget.x_small
#print axioms FlipBudget.x_pair
#print axioms FlipBudget.y_one
#print axioms FlipBudget.necessary_X
#print axioms FlipBudget.necessary_Y
