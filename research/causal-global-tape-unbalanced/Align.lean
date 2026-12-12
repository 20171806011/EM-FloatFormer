import IID

namespace Separation
noncomputable section

inductive Letter | C | S | H
abbrev Word := List Letter
abbrev Rule (U : Type) := U → Letter → U

variable {U V : Type} {T j k : ℕ}

def walk (d : Rule U) (u : U) : Word → U
  | [] => u
  | x::xs => walk d (d u x) xs

theorem walk_join (d : Rule U) (s : U) (x y : Word) :
    walk d s (x++y)=walk d (walk d s x) y := by
  induction x generalizing s with
  | nil => rfl
  | cons b x ih => exact ih (d s b)

structure Script (U : Type) where
  start : U
  head : Letter → U
  next : Rule U
  out : U → Bool

def loc (P : Script U) : Word → U
  | [] => P.start
  | a::x => walk P.next (P.head a) x

def target (P : Script U) (x : Word) := P.out (loc P x)

def exactAt (P : Script U) (T : ℕ) (d : Rule V) (s : V) (o : V → Bool) :=
  ∀ x : Word, x.length=T → o (walk d s x)=target P x

def reaches (P : Script U) (j : ℕ) := ∀ u, ∃ x : Word, x.length=j ∧ loc P x=u

def apart (P : Script U) (k : ℕ) :=
  ∀ a b, a≠b → ∃ y : Word, y.length=k ∧ P.out (walk P.next a y)≠P.out (walk P.next b y)

def saturated (P : Script U) (j k : ℕ) :=
  ∃ w : U → Word, (∀ u, (w u).length=j) ∧ ∀ a b, a≠b →
    ∃ y : Word, y.length=k ∧ target P (w a++y)≠target P (w b++y)

theorem loc_join (P : Script U) {x : Word} (p : 0<x.length) (y : Word) :
    loc P (x++y)=walk P.next (loc P x) y := by
  cases x with
  | nil => simp at p
  | cons b x => exact walk_join P.next (P.head b) x y

variable {P : Script U} {d : Rule V} {s : V} {o : V → Bool}

theorem full (pos : 0<j) (r : reaches P j) (q : apart P k) : saturated P j k := by
  unfold reaches at r
  choose w l e using r
  refine ⟨w,l,fun a b ne => ?_⟩
  obtain ⟨y,ly,diff⟩ := q _ _ ne
  refine ⟨y,ly,?_⟩
  unfold target
  rwa [loc_join P (by rw [l]; exact pos),loc_join P (x:=w b) (by rw [l]; exact pos),e,e]

theorem respects (sol : exactAt P T d s o) (pos : 0<j) (t : j+k=T)
    (sep : apart P k) {x y : Word} (lx : x.length=j) (ly : y.length=j)
    (eq : walk d s x=walk d s y) : loc P x=loc P y := by
  by_contra bad
  obtain ⟨w,l,h⟩ := sep _ _ bad
  have sx := sol (x++w) (by simp [lx,l,t])
  have sy := sol (y++w) (by simp [ly,l,t])
  unfold target at sx sy
  rw [walk_join,eq,loc_join P (by omega)] at sx
  rw [walk_join,loc_join P (by omega)] at sy
  exact h (sx.symm.trans sy)

def aligns (P : Script U) (d : Rule V) (s : V) (j : ℕ) (f : U → V) :=
  Function.Bijective f ∧ ∀ x : Word, x.length=j → walk d s x=f (loc P x)

theorem align [Fintype U] [Fintype V]
    (size : Fintype.card V≤Fintype.card U) (sol : exactAt P T d s o)
    (pos : 0<j) (t : j+k=T) (r : reaches P j) (sep : apart P k) :
    ∃ f, aligns P d s j f := by
  unfold reaches at r
  choose w l e using r
  let f := fun a => walk d s (w a)
  have inj : Function.Injective f := by
    intro x y eq
    have a := respects sol pos t sep (l x) (l y) eq
    rwa [e,e] at a
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj) size⟩
  refine ⟨f,bij,fun x lx => ?_⟩
  obtain ⟨a,ha⟩ := bij.2 (walk d s x)
  have l' := respects sol pos t sep (l a) lx ha
  rw [e] at l'
  exact ha.symm.trans (congrArg f l')

theorem intertwine {f g : U → V} (pos : 0<j) (r : reaches P j)
    (hf : aligns P d s j f) (hg : aligns P d s (j+1) g) (a : U) (b : Letter) :
    d (f a) b = g (P.next a b) := by
  obtain ⟨x,l,locate⟩ := r a
  have q := hg.2 (x++[b]) (by simp [l])
  rw [walk_join,loc_join P (by omega),hf.2 x l,locate] at q
  exact q

def extra (P : Script U) : Rule (Option U)
  | none,b => some (P.head b)
  | some z,b => some (P.next z b)

def extraOut (P : Script U) (z : Option U) := P.out (z.getD P.start)

theorem extra_walk (P : Script U) (z : U) (x : Word) :
    walk (extra P) (some z) x=some (walk P.next z x) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih => exact ih (P.next z b)

theorem upper (P : Script U) (T : ℕ) : exactAt P T (extra P) none (extraOut P) := by
  intro x _
  cases x with
  | nil => rfl
  | cons b x =>
    change extraOut P (walk (extra P) (some (P.head b)) x) = _
    rw [extra_walk]
    rfl

#print axioms walk_join
#print axioms loc_join
#print axioms full
#print axioms respects
#print axioms align
#print axioms intertwine
#print axioms extra_walk
#print axioms upper
end
end Separation
