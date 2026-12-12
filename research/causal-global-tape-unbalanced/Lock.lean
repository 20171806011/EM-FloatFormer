import Align
namespace Separation
noncomputable section
open Letter
variable {U V : Type} {T j k : ℕ}
  {P : Script U} {d : Rule V} {s : V} {o : V → Bool}

def uniform (d : Rule U) (z : U) := ∀ x y, d z x=d z y

/-- A,B are the only uniform rows; the shortcut key distinguishes only c. -/
structure Lock (P : Script U) (A B c : U) : Prop where
  diff : A≠B
  fixedA : ∀ x, P.next A x=A
  fixedB : ∀ x, P.next B x=B
  uniformOnly : ∀ z, uniform P.next z → z=A ∨ z=B
  shortcut : P.next c S=A
  unique : ∀ z, z≠c → P.next z S=P.next z C
  early : P.head S=B
  bits : P.out A≠P.out B
  live : ∀ n, P.out (walk P.next (P.head C) (List.replicate n H))=P.out A

variable {A B c : U}

theorem constant_walk {z : U} (p : ∀ x, P.next z x=z) (x : Word) :
    walk P.next z x=z := by
  induction x with
  | nil => rfl
  | cons b x ih => rwa [walk,p]

theorem only_names {f g : U → V} (L : Lock P A B c)
    (bf : Function.Bijective f) (bg : Function.Bijective g)
    (fg : ∀ z b, d (f z) b=g (P.next z b)) (x : V) (u : uniform d x) :
    x=f A ∨ x=f B := by
  obtain ⟨z,rfl⟩ := bf.2 x
  have e : uniform P.next z := by
    intro k i
    exact bg.1 (by rw [←fg,←fg,u k i])
  rcases L.uniformOnly z e with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem two_steps {f g h : U → V} (L : Lock P A B c)
    (bf : Function.Bijective f) (bg : Function.Bijective g)
    (fg : ∀ z b, d (f z) b=g (P.next z b))
    (gh : ∀ z b, d (g z) b=h (P.next z b)) :
    d (d (g A) H) H=g A := by
  have a := only_names L bf bg fg (g A) (fun x y => by rw [gh,gh,L.fixedA,L.fixedA])
  have b := only_names L bf bg fg (g B) (fun x y => by rw [gh,gh,L.fixedB,L.fixedB])
  rcases a with a|a
  · have m : d (g A) H=g A := by rw [a,fg,L.fixedA,a]
    rw [m,m]
  · rcases b with b|b
    · have m : d (g A) H=g B := by rw [a,fg,L.fixedB]
      rw [m,b,fg,L.fixedA]
    · exact (L.diff (bg.1 (a.trans b.symm))).elim

theorem even_walk {z : V} (p : d (d z H) H=z) (m : ℕ) :
    walk d z (List.replicate (2*m) H)=z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,List.replicate_add,walk_join,ih]
    exact p

theorem init_diff (L : Lock P A B c) (sol : exactAt P T d s o) (pos : 0<T) :
    d s S ≠ d s C := by
  intro eq
  let w := List.replicate (T-1) H
  have l : (S::w).length=T := by simp [w]; omega
  have e := sol (S::w) l
  have f := sol (C::w) l
  rw [walk,eq] at e
  rw [walk] at f
  have diff := f.symm.trans e
  unfold target at diff
  rw [loc,loc,L.early,constant_walk L.fixedB,L.live] at diff
  exact L.bits diff

/-- Three consecutive saturated layers force the same early and late answer.
    No assumption on the labels, initial name or terminal decoder of the rival. -/
theorem lower [Fintype U] [Fintype V]
    (L : Lock P A B c) (pos : 0<j) (even : ∃ m, j=2*m)
    (len : j+(k+2)=T)
    (r0 : reaches P j) (r1 : reaches P (j+1)) (r2 : reaches P (j+2))
    (q0 : apart P (k+2)) (q1 : apart P (k+1)) (q2 : apart P k)
    (sol : exactAt P T d s o) : Fintype.card U < Fintype.card V := by
  by_contra! size
  obtain ⟨f,hf⟩ := align size sol pos len r0 q0
  obtain ⟨g,hg⟩ := align size sol (by omega) (by omega) r1 q1
  obtain ⟨h,hh⟩ := align size sol (by omega) (by omega) r2 q2
  have fg := intertwine pos r0 hf hg
  have gh := intertwine (by omega) r1 hg hh
  have start : s=f c := by
    obtain ⟨z,eq⟩ := hf.1.2 s
    have same : z=c := by
      by_contra bad
      exact init_diff L sol (by omega) (by rw [←eq,fg,fg,L.unique z bad])
    exact eq.symm.trans (congrArg f same)
  have into : d s S=g A := by rw [start,fg,L.shortcut]
  have two := two_steps L hf.1 hg.1 fg gh
  have cycle : walk d (g A) (List.replicate j H)=g A := by
    obtain ⟨m,e⟩ := even
    rw [e]
    exact even_walk two m
  let w := List.replicate (k+1) H
  have lw : w.length=k+1 := List.length_replicate ..
  have early := sol (S::(List.replicate j H++w)) (by simp [lw]; omega)
  rw [walk,into,walk_join,cycle] at early
  unfold target at early
  rw [loc,L.early,constant_walk L.fixedB] at early
  obtain ⟨x,lx,hx⟩ := r1 A
  have late := sol (x++w) (by simp [lx,lw]; omega)
  unfold target at late
  rw [walk_join,hg.2 x lx,loc_join P (by omega),hx,constant_walk L.fixedA] at late
  exact L.bits (late.symm.trans early)

#print axioms constant_walk
#print axioms only_names
#print axioms two_steps
#print axioms even_walk
#print axioms init_diff
#print axioms lower
end
end Separation
