import Tour
namespace OrbitU
open Rolling Bridge Rotor

variable {b t r : Nat} {f g : Nat → Reg b}

theorem reflected (h : Route f) : Route (splice f (backwards f)) ∧
    Close (splice f (backwards f)) (2^(b+1)) := by
  have pos := Nat.two_pow_pos b
  refine ⟨splice_route h (reverse_route h) rfl,?_⟩
  unfold Close
  rw [Nat.two_pow_succ,splice,ite_eq_left pos,splice,ite_eq_right (by omega),
    backwards,show 2^b-1-(2^b+2^b-1-2^b)=0 by omega]
  exact across _

theorem first_half (z : Close f r) (u : r≤2^b) : Close (splice f g) r := by
  have a := Nat.two_pow_pos b
  unfold Close
  rw [splice,ite_eq_left a,splice,ite_eq_left (by omega)]
  exact face_sparse z

theorem second_half (e : f 0=g (r-1)) (u : 0<r) :
    Close (splice f g) (2^b+r) := by
  have a := Nat.two_pow_pos b
  unfold Close
  rw [splice,ite_eq_left a,splice,ite_eq_right (by omega),
    show 2^b+r-1-2^b=r-1 by omega,e]
  exact across _

theorem pow_shape (b : Nat) : 2^b=1 ∨ 2^b%2=0 := by
  cases b with
  | zero => exact Or.inl rfl
  | succ b => rw [Nat.two_pow_succ];omega

/-- For each admissible r separately, not a single order for every r. -/
theorem closing_prefix (b r : Nat) (a : 0<r) (ok : r=1 ∨ r%2=0) (cap : r≤2^b) :
    ∃ f : Nat → Reg b, Route f ∧ Close f r := by
  induction b generalizing r with
  | zero =>
    simp only [Nat.pow_zero] at cap
    refine ⟨fun _ => initial 0,?_,sparse_self _⟩
    constructor
    · intro i j u v; simp only [Nat.pow_zero] at v; omega
    · intro i u; simp only [Nat.pow_zero] at u; omega
  | succ b ih =>
    have p := Nat.two_pow_pos b
    rw [Nat.two_pow_succ] at cap
    by_cases s : r≤2^b
    · obtain ⟨f,h,e⟩ := ih r a ok s
      exact ⟨_,(reflected h).1,first_half e s⟩
    obtain ⟨m,hm,em⟩ := ih (2^b) p (pow_shape b) (Nat.le_refl _)
    by_cases z : r=2^b+2^b
    · rw [z,←Nat.two_pow_succ]
      exact ⟨_,reflected hm⟩
    have h := pow_shape b
    have size : 1<r-2^b := by omega
    obtain ⟨g,hg,eg⟩ := ih (r-2^b) (by omega) (by omega) (by omega)
    have endpts : g (r-2^b-1)≠g 0 :=
      Ne.symm (hg.inj 0 _ (by omega) (by omega))
    obtain ⟨f,hf,y,x⟩ := adjacent_ends hm em (sparse_reverse eg) endpts (by omega)
    refine ⟨_,splice_route hf hg x,?_⟩
    exact (show 2^b+(r-2^b)=r by omega) ▸ second_half y (by omega)

end OrbitU

#print axioms OrbitU.reflected
#print axioms OrbitU.first_half
#print axioms OrbitU.second_half
#print axioms OrbitU.pow_shape
#print axioms OrbitU.closing_prefix
