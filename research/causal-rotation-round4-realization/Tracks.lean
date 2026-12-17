import Mathlib.Logic.Relation

/-! Vertices are date-tagged, nonempty public cells. Updates on terminal
vertices can be filled arbitrarily: only dates strictly before T write. -/
namespace RoundFour.Tracks
open Relation

variable {V U M : Type} {d : V → U → V} {t : V → Nat} {T : Nat}
variable {R : V → V → Prop}

def Coherent (d : V → U → V) (t : V → Nat) (T : Nat) (c : V → M) : Prop :=
  ∀ x y, t x < T → t y < T → c x = c y → ∀ u, c (d x u) = c (d y u)

def Faithful (t : V → Nat) (c : V → M) : Prop := ∀ x y, t x = t y → c x = c y → x = y

theorem update_iff (c : V → M) :
    Coherent d t T c ↔ ∃ f : M → U → M,
      ∀ x, t x < T → ∀ u, c (d x u) = f (c x) u := by
  classical
  constructor
  · intro h
    have row (m : M) (u : U) : ∃ n : M, ∀ x, t x<T → c x=m → c (d x u)=n := by
      by_cases can : ∃ y, t y<T ∧ c y=m
      · obtain ⟨y,hy,ey⟩ := can
        exact ⟨c (d y u),fun x hx ex => h x y hx hy (ex.trans ey.symm) u⟩
      · exact ⟨m,fun x hx ex => (can ⟨x,hx,ex⟩).elim⟩
    exact ⟨fun m u => Classical.choose (row m u),
      fun x hx u => Classical.choose_spec (row (c x) u) x hx rfl⟩
  · rintro ⟨f,h⟩ x y hx hy e u
    rw [h x hx,h y hy,e]

def Calendar (d : V → U → V) (t : V → Nat) (T : Nat) : Prop :=
  ∀ x, t x < T → ∀ u, t (d x u) = t x+1

theorem end_date (clock : Calendar d t T) (x : V) (w : List U)
    (h : t x+w.length ≤ T) : t (w.foldl d x) = t x+w.length := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons] at h ⊢
    rw [List.foldl_cons,ih (d x a),clock x (by omega)]
    · omega
    · rw [clock x (by omega)]
      omega

theorem common {c : V → M} (clock : Calendar d t T) (hc : Coherent d t T c)
    (x y : V) (e : c x = c y) (w : List U)
    (hx : t x+w.length ≤ T) (hy : t y+w.length ≤ T) :
    c (w.foldl d x) = c (w.foldl d y) := by
  induction w generalizing x y with
  | nil => exact e
  | cons a w ih =>
    simp only [List.length_cons] at hx hy
    rw [List.foldl_cons,List.foldl_cons]
    apply ih _ _ (hc x y (by omega) (by omega) e a)
    · rw [clock x (by omega)]
      omega
    · rw [clock y (by omega)]
      omega

def Kernel (d : V → U → V) (t : V → Nat) (T : Nat) (x y : V) : Prop :=
  ∀ w v : List U, w.length=v.length → t y+w.length ≤ T →
    (w.foldl d x = v.foldl d x ↔ w.foldl d y = v.foldl d y)

theorem forced {c : V → M} (clock : Calendar d t T) (hc : Coherent d t T c)
    (hf : Faithful t c) (x y : V) (order : t x < t y) (eq : c x=c y) :
    Kernel d t T x y := by
  intro w v lw hy
  have a : t x+w.length ≤ T := by omega
  have b : t x+v.length ≤ T := by omega
  have k : t y+v.length ≤ T := by omega
  have cw := common clock hc x y eq w a hy
  have cv := common clock hc x y eq v b k
  constructor
  · intro xeq
    apply hf
    · rw [end_date clock _ _ hy,end_date clock _ _ k,lw]
    · rw [← cw,← cv,xeq]
  · intro yeq
    apply hf
    · rw [end_date clock _ _ a,end_date clock _ _ b,lw]
    · rw [cw,cv,yeq]

def Comparable (R : V → V → Prop) (i j : V) : Prop :=
  ReflTransGen R i j ∨ ReflTransGen R j i

theorem descendants (one : ∀ a b c, R a b → R a c → b = c)
    {a b c : V} (ab : ReflTransGen R a b) (ac : ReflTransGen R a c) :
    Comparable R b c := by
  induction ab using ReflTransGen.head_induction_on generalizing c with
  | refl => exact Or.inl ac
  | @head a i ai ib ih =>
    rcases ac.cases_head with e|⟨j,aj,jc⟩
    · subst c
      exact Or.inr (ib.head ai)
    · rw [← one a i j ai aj] at jc
      exact ih jc

theorem ancestors (one : ∀ a b c, R b a → R c a → b = c)
    {a b c : V} (ba : ReflTransGen R b a) (ca : ReflTransGen R c a) :
    Comparable R b c := by
  induction ba generalizing c with
  | refl => exact Or.inr ca
  | @tail i a bi ia ih =>
    rcases ca.cases_tail with e|⟨j,cj,ja⟩
    · subst c
      exact Or.inl (bi.tail ia)
    · rw [← one a i j ia ja] at cj
      exact ih cj

theorem chains (forward : ∀ a b c, R a b → R a c → b = c)
    (backward : ∀ a b c, R b a → R c a → b = c) :
    Equivalence (Comparable R) := by
  refine ⟨fun _ => Or.inl .refl,fun h => Or.symm h,?_⟩
  intro a b c h k
  rcases h with ab|ba <;> rcases k with bc|cb
  · exact Or.inl (ab.trans bc)
  · exact ancestors backward ab cb
  · exact descendants forward ba bc
  · exact Or.inr (cb.trans ba)

theorem increasing (step : ∀ a b, R a b → t a < t b)
    {a b : V} (path : ReflTransGen R a b) : t a < t b ∨ a=b := by
  induction path with
  | refl => exact Or.inr rfl
  | @tail i j _ e ih =>
    rcases ih with h|h
    · exact Or.inl (Nat.lt_trans h (step i j e))
    · exact Or.inl (h ▸ step i j e)

theorem push_word (step : ∀ a b, R a b → t a < t b)
    (advance : ∀ a b, R a b → t b < T → ∀ u, R (d a u) (d b u))
    {a b : V} (path : ReflTransGen R a b) (h : t b < T) (u : U) :
    ReflTransGen R (d a u) (d b u) := by
  induction path with
  | refl => exact .refl
  | @tail i j _ e ih =>
    exact (ih (Nat.lt_trans (step i j e) h)).tail (advance i j e h u)

/-- Every same-length pair of suffixes has matching equality pattern iff a
single prescribed pair of distinct dates can be identified, with other
identifications free and width not yet bounded. -/
theorem single_fold (clock : Calendar d t T) (x y : V)
    (order : t x < t y) (legal : t y ≤ T) :
    Kernel d t T x y ↔ ∃ (s : Setoid V), let c := Quotient.mk s
      Faithful t c ∧ Coherent d t T c ∧ c x = c y := by
  constructor
  · intro h
    let E : V → V → Prop := fun a b =>
      ∃ w : List U, t y+w.length ≤ T ∧ w.foldl d x=a ∧ w.foldl d y=b
    have fwd : ∀ a b c, E a b → E a c → b=c := by
      rintro a b c ⟨w,hw,wx,rfl⟩ ⟨v,hv,vx,rfl⟩
      have eq := wx.trans vx.symm
      have k := congrArg t eq
      rw [end_date clock x w (by omega),end_date clock x v (by omega)] at k
      exact (h w v (by omega) hw).mp eq
    have bwd : ∀ a b c, E b a → E c a → b=c := by
      rintro a b c ⟨w,hw,rfl,wy⟩ ⟨v,hv,rfl,vy⟩
      have eq := wy.trans vy.symm
      have k := congrArg t eq
      rw [end_date clock y w hw,end_date clock y v hv] at k
      exact (h w v (by omega) hw).mpr eq
    have step : ∀ a b, E a b → t a<t b := by
      rintro a b ⟨w,hw,rfl,rfl⟩
      rw [end_date clock x w (by omega),end_date clock y w hw]
      omega
    have advance : ∀ a b, E a b → t b<T → ∀ u, E (d a u) (d b u) := by
      rintro a b ⟨w,hw,rfl,rfl⟩ hy u
      rw [end_date clock y w hw] at hy
      refine ⟨w++[u],?_,?_,?_⟩
      · simp; omega
      · simp [List.foldl_append]
      · simp [List.foldl_append]
    let s : Setoid V := ⟨Comparable E,chains fwd bwd⟩
    refine ⟨s,?_,?_,?_⟩
    · intro a b same eq
      have cc : Comparable E a b := Quotient.exact eq
      rcases cc with ab|ba
      · exact (increasing step ab).resolve_left (by omega)
      · exact ((increasing step ba).resolve_left (by omega)).symm
    · intro a b ha hb eq u
      have cc : Comparable E a b := Quotient.exact eq
      apply Quotient.sound
      rcases cc with ab|ba
      · exact Or.inl (push_word step advance ab hb u)
      · exact Or.inr (push_word step advance ba ha u)
    · exact Quotient.sound (show Comparable E x y from
        Or.inl (.single ⟨[],by simpa using legal,rfl,rfl⟩))
  · rintro ⟨s,hf,hc,eq⟩
    exact forced clock hc hf x y order eq


/-- The hard fixed trace in §3. A palette covered by the three distinct
date-3 colors must lead to a terminal color collision. -/
theorem trace_obstruction {A B C D E F G X Y Z : M} (f : M → Bool → M)
    (cover : ∀ m, m=E ∨ m=F ∨ m=G)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (rowA : f A false=B ∧ f A true=B)
    (rowB : f B false=C ∧ f B true=D)
    (rowC : f C false=E ∧ f C true=E)
    (rowD : f D false=F ∧ f D true=G)
    (rowE : f E false=X ∧ f E true=Y)
    (rowF : f F false=Z ∧ f F true=X)
    (rowG : f G false=Z ∧ f G true=Z) : False := by
  have constant (m : M) (h : f m false = f m true) : m=G := by
    rcases cover m with rfl|rfl|eq
    · exact (xy (rowE.1.symm.trans (h.trans rowE.2))).elim
    · exact (xz (rowF.2.symm.trans (h.symm.trans rowF.1))).elim
    · exact eq
  have ag := constant A (rowA.1.trans rowA.2.symm)
  have cg := constant C (rowC.1.trans rowC.2.symm)
  have bz : B=Z := by rw [← rowA.1, ag, rowG.1]
  have ez : E=Z := by rw [← rowC.1, cg, rowG.1]
  have be := bz.trans ez.symm
  have cx : C=X := by rw [← rowB.1, be, rowE.1]
  have dy : D=Y := by rw [← rowB.2, be, rowE.2]
  rcases cover D with de | df | dg
  · exact yz (dy.symm.trans (de.trans ez))
  · have fz : F=Z := by rw [← rowD.1, df, rowF.1]
    exact yz (dy.symm.trans (df.trans fz))
  · exact xy (cx.symm.trans (cg.trans (dg.symm.trans dy)))

#print axioms trace_obstruction

#print axioms update_iff
#print axioms end_date
#print axioms common
#print axioms forced
#print axioms descendants
#print axioms ancestors
#print axioms chains
#print axioms increasing
#print axioms push_word
#print axioms single_fold
end RoundFour.Tracks
