import Three
namespace Bridge
open Rolling Beacon

variable {n k d b : Nat} {g c : Nat → Nat}

def Covered (n d b : Nat) (g c : Nat → Nat) :=
  c 0=0 ∧ ∀ a, a<d → ∀ j, j<n → ∃ i, i≤b ∧ c i = spin n j (g a)

theorem undo (p : 0<n) (s : Columns d n g) (w : Covered n d b g c)
    {a : Nat} (l : a<d) (t : Nat) :
    ∃ i, i≤b ∧ spin n t (c i)=g a := by
  obtain ⟨i,o,e⟩ := w.2 a l ((n-t%n)%n) (Nat.mod_lt _ p)
  refine ⟨i,o,?_⟩
  rw [e,←spin_mod p (s _ l),spin_mod p (spin_bounded p (s _ l) (n-t%n)) t,compose,
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt t p)),spin_full (s _ l) p]

noncomputable def addr (p : 0<n) (s : Columns d n g) (w : Covered n d b g c) :
    Encoder b := fun t _ a =>
  if h : a<d then Classical.choose (undo p s w h (t+1)) else 0

theorem addr_ok (p : 0<n) (s : Columns d n g) (w : Covered n d b g c)
    (t : Nat) (q : Reg b) {a : Nat} (h : a<d) :
    addr p s w t q a≤b ∧ spin n (t+1) (c (addr p s w t q a))=g a := by
  unfold addr
  rw [dite_eq_left h]
  exact Classical.choose_spec (undo p s w h (t+1))

theorem frame (p : 0<n) (s : Columns d n g) (h : Covered n d b g c) :
    Realize d (track (shift n g)) b := by
  refine ⟨addr p s h,fun t q => spin n t (read c q),fun _ _ _ l => (addr_ok p s h _ _ l).1,?_⟩
  intro w l
  dsimp only
  induction w with
  | nil => rw [run,read_initial,spin_zero,track]
  | cons a w ih =>
    obtain ⟨i,e⟩ := addr_ok p s h w.length (run (addr p s h) w) l.2
    rw [List.length_cons,run,read_update _ h.1 _ i,spin_linear p,e,spin,ih l.1,track,shift]

theorem cover_pad (s : Covered n d b g c) {b' : Nat} (p : b≤b') : Covered n d b' g c := by
  refine ⟨s.1,?_⟩
  intro a h j u
  obtain ⟨i,r,z⟩ := s.2 _ h j u
  exact ⟨i,Nat.le_trans r p,z⟩

end Bridge

#print axioms Bridge.undo
#print axioms Bridge.addr_ok
#print axioms Bridge.frame
#print axioms Bridge.cover_pad
