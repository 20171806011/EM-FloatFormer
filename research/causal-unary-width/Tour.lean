import Relabel
namespace OrbitU
open Rolling Bridge Rotor

variable {b i j r : Nat} {f g : Nat → Reg b} {u v : Reg b}

/-- A full Gray order. Only indices below 2^b matter. -/
structure Route (f : Nat → Reg b) : Prop where
  inj : ∀ i j, i<j → j<2^b → f i≠f j
  near : ∀ i, i+1<2^b → Sparse (f i) (f (i+1))

def Close (f : Nat → Reg b) (r : Nat) := Sparse (f 0) (f (r-1))

theorem adjacent_ends (h : Route f) (z : Close f (2^b))
    (a : Sparse u v) (e : u≠v) (p : 1<2^b) :
    ∃ g, Route g ∧ g 0=u ∧ g (2^b-1)=v := by
  obtain ⟨m,d⟩ := differing_bit (h.inj 0 (2^b-1) (by omega) (by omega))
  obtain ⟨n,c⟩ := differing_bit e
  refine ⟨fun i => orient m n (f 0) u (f i),?_,orient_start _ _ _ _,orient_end z a d c⟩
  exact ⟨fun i j s r e => h.inj i j s r (orient_injective e),
    fun i s => orient_one _ _ _ _ (h.near _ s)⟩

def backwards (f : Nat → Reg b) (i : Nat) := f (2^b-1-i)

theorem reverse_route (h : Route f) : Route (backwards f) := by
  have t := Nat.two_pow_pos b
  constructor
  · intro i j u v
    exact Ne.symm (h.inj (2^b-1-j) (2^b-1-i) (by omega) (by omega))
  · intro i v
    apply sparse_reverse
    unfold backwards
    rw [show 2^b-1-i=2^b-1-(i+1)+1 by omega]
    exact h.near _ (by omega)

def face (c : Bool) (x : Reg b) : Reg (b+1) := Fin.cases c x

theorem face_ne {c d : Bool} (a : c≠d) (x y : Reg b) : face c x≠face d y := by
  intro e
  exact a (congrFun e 0)

theorem face_inv {c : Bool} (e : face c u=face c v) : u=v := by
  funext i
  exact congrFun e i.succ

theorem face_sparse {c : Bool} (h : Sparse u v) : Sparse (face c u) (face c v) := by
  intro i j
  cases i using Fin.cases with
  | zero => exact fun e _ => False.elim (e rfl)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact fun _ e => False.elim (e rfl)
    | succ j => exact fun a d => congrArg Fin.succ (h i j a d)

theorem across (u : Reg b) : Sparse (face false u) (face true u) := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact fun _ _ => rfl
    | succ j => exact fun _ e => False.elim (e rfl)
  | succ i => exact fun e _ => False.elim (e rfl)

def splice (f g : Nat → Reg b) (i : Nat) : Reg (b+1) :=
  if i<2^b then face false (f i) else face true (g (i-2^b))

theorem splice_route (h : Route f) (k : Route g) (e : f (2^b-1)=g 0) :
    Route (splice f g) := by
  have t := Nat.two_pow_pos b
  constructor
  · intro i j s r
    rw [Nat.two_pow_succ] at r
    unfold splice
    split
    · split
      · exact fun z => h.inj _ _ s (by omega) (face_inv z)
      · exact face_ne (by decide) _ _
    · split
      · omega
      · exact fun z => k.inj (i-2^b) (j-2^b) (by omega) (by omega) (face_inv z)
  · intro i r
    rw [Nat.two_pow_succ] at r
    unfold splice
    split
    · split
      · exact face_sparse (h.near _ (by omega))
      · rw [show i+1-2^b=0 by omega,show i=2^b-1 by omega,e]
        exact across _
    · split
      · omega
      · rw [show i+1-2^b=i-2^b+1 by omega]
        exact face_sparse (k.near _ (by omega))

end OrbitU

#print axioms OrbitU.adjacent_ends
#print axioms OrbitU.reverse_route
#print axioms OrbitU.face_ne
#print axioms OrbitU.face_inv
#print axioms OrbitU.face_sparse
#print axioms OrbitU.across
#print axioms OrbitU.splice_route
