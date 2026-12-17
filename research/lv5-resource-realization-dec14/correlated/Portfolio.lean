import Std

/-! Portfolio success is a coloring condition, even for noisy supports.
    Here X is the latent world, C the late query/context, O its lawful
    observation, and A the common answer alphabet. -/

namespace Correlated
set_option maxHeartbeats 2000000

structure Lawful (X C O A : Type) where
  available : X → C → O → Prop
  answer : C → X → A

variable {X C O A L : Type}

def Conflicts (W : Lawful X C O A) (x y : X) :=
  ∃ c o, W.available x c o ∧ W.available y c o ∧ W.answer c x ≠ W.answer c y

def Good (W : Lawful X C O A) (code : X → L) (dec : L → C → O → A) (x : X) :=
  ∀ c o, W.available x c o → dec (code x) c o = W.answer c x

def Paint (W : Lawful X C O A) (U : X → Prop) (code : X → L) :=
  ∀ x y, U x → U y → Conflicts W x y → code x ≠ code y

theorem conflicts_self (W : Lawful X C O A) (x : X) : ¬ Conflicts W x x := by
  rintro ⟨c,o,_,_,h⟩
  exact h rfl

theorem conflicts_symm (W : Lawful X C O A) (x y : X) :
    Conflicts W x y ↔ Conflicts W y x := by
  constructor
  · rintro ⟨c,o,hx,hy,h⟩
    exact ⟨c,o,hy,hx,Ne.symm h⟩
  · rintro ⟨c,o,hy,hx,h⟩
    exact ⟨c,o,hx,hy,Ne.symm h⟩

theorem good_coloring (W : Lawful X C O A) (code : X → L) (dec : L → C → O → A) :
    Paint W (Good W code dec) code := by
  rintro x y hx hy ⟨c,o,hxo,hyo,neq⟩ hm
  have r := hx c o hxo
  have s := hy c o hyo
  rw [hm] at r
  exact neq (r.symm.trans s)

noncomputable def decode (W : Lawful X C O A) (U : X → Prop) (code : X → L)
    (fallback : A) (l : L) (c : C) (o : O) : A :=
  open Classical in
  if h : ∃ x, U x ∧ code x = l ∧ W.available x c o
    then W.answer c (Classical.choose h) else fallback

theorem coloring_decodes (W : Lawful X C O A) (U : X → Prop) (code : X → L)
    (fallback : A) (proper : Paint W U code) :
    ∀ x, U x → Good W code (decode W U code fallback) x := by
  intro x hu c o hx
  have ex : ∃ y, U y ∧ code y = code x ∧ W.available y c o :=
    ⟨x,hu,rfl,hx⟩
  unfold decode
  rw [dite_eq_left ex]
  let y := Classical.choose ex
  obtain ⟨uy,hcode,hy⟩ := Classical.choose_spec ex
  show W.answer c y = W.answer c x
  apply Classical.byContradiction
  intro neq
  exact proper y x uy hu ⟨c,o,hy,hx,neq⟩ hcode

theorem portfolio_iff (W : Lawful X C O A) (U : X → Prop) (fallback : A) :
    (∃ (code : X → L) (dec : L → C → O → A), ∀ x, U x → Good W code dec x) ↔
    ∃ code : X → L, Paint W U code := by
  constructor
  · rintro ⟨enc,dec,h⟩
    exact ⟨enc,fun x y hx hy z => good_coloring W enc dec x y (h x hx) (h y hy) z⟩
  · rintro ⟨enc,h⟩
    exact ⟨enc,decode W U enc fallback,coloring_decodes W U enc fallback h⟩

def Below (k : Nat) (f : X → Nat) := fun x => f x < k

def trim (k : Nat) (f : X → Nat) : X → Nat := fun x => if f x < k then f x else 0

theorem trim_bound (k : Nat) (f : X → Nat) (h : 0 < k) (x : X) :
    trim k f x < k := by
  unfold trim
  split <;> assumption

theorem prefix_preserves (W : Lawful X C O A) (k : Nat) (f : X → Nat)
    (p : Paint W (fun _ => True) f) : Paint W (Below k f) (trim k f) := by
  intro x y hx hy e h
  unfold Below at hx hy
  unfold trim at h
  rw [ite_eq_left hx,ite_eq_left hy] at h
  exact p _ _ trivial trivial e h

theorem prefix_decodes (W : Lawful X C O A) (k : Nat) (f : X → Nat)
    (fallback : A) (p : Paint W (fun _ => True) f) :
    ∃ dec, ∀ x, f x < k → Good W (trim k f) dec x := by
  exact ⟨decode W (Below k f) (trim k f) fallback,
    coloring_decodes W (Below k f) (trim k f) fallback (prefix_preserves W k f p)⟩

end Correlated
