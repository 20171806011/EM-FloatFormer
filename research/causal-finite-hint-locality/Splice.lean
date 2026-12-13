import Dialogue
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {S C : Book J} {b r t : ℕ} {x y : Actual C}
variable {tag : Bool → O} {d : Dialogue S O b r}
open scoped Classical

noncomputable def splice (C : Book J) (tag : Bool → O) (d : Dialogue S O b r) :
    Process C (Actual C) O where
  goal := Subtype.val
  signal x i :=
    if i=0 then tag (decide (x.val∈S))
    else if x.val∈S then
      if i<cutoff J then tag false else d.send x.val (i-cutoff J)
    else if h : i-1<Fintype.card J then tag (x.val ((Fintype.equivFin J).symm ⟨i-1,h⟩))
    else tag false
  inside x := x.property
  full w h := ⟨⟨w,h⟩,rfl⟩

theorem splice_hidden (a : x.val∈S) (c : y.val∈S) :
    same (splice C tag d) (cutoff J) x y := by
  intro i lt
  simp [splice,a,c,lt]

theorem splice_flag (inj : Function.Injective tag) (s : same (splice C tag d) t x y)
    (seen : 0<t) : x.val∈S ↔ y.val∈S := by
  have e := s 0 seen
  simp only [splice,ite_true] at e
  simpa using inj e

theorem splice_outside (inj : Function.Injective tag) (s : same (splice C tag d) t x y)
    (seen : warm J≤t) (no : x.val∉S) : x=y := by
  have ny : y.val∉S := fun h => no ((splice_flag inj s (by unfold warm at seen;omega)).mpr h)
  apply Subtype.ext
  funext j
  let i := Fintype.equivFin J j
  have e := s (i.val+1) (by unfold warm at seen;omega)
  have lt : i.val+1-1<Fintype.card J := by omega
  simp only [splice,Nat.succ_ne_zero,ite_false,no,ny,dite_eq_left lt] at e
  simpa [i] using inj e

theorem splice_inside (s : same (splice C tag d) t x y)
    (a : x.val∈S) (c : y.val∈S) :
    d.run x.val (t-cutoff J)=d.run y.val (t-cutoff J) := by
  apply d.causal _ _ a _ c
  intro i h
  have p : cutoff J≠0 := by unfold cutoff warm;omega
  simpa [splice,a,c,p] using s (cutoff J+i) (by omega)

theorem splice_deploy (pos : 0<b) (inj : Function.Injective tag)
    (d : Dialogue S O b r) (C : Book J) :
    ∃ q, EndB (splice C tag d) b (cutoff J+r) q := by
  let D := cutoff J
  let n := 2*Fintype.card J
  have times : D=warm J+n := rfl
  let A := fun x : Actual C => milestone S d.root x.val
  let u := fun x => route ∅ (A x) n
  have first (x : Actual C) : Walk ∅ (A x) n (u x) := by
    apply follows
    have lim := card_le_univ (A x)
    rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] at lim
    simpa [dist,n] using lim
  let q := fun (x : Actual C) t => if t≤D then u x (t-warm J)
    else milestone S (d.run x.val (t-D)) x.val
  have early (x : Actual C) (t : ℕ) (e : t≤D) : q x t=u x (t-warm J) := by simp [q,e]
  have late (x : Actual C) (t : ℕ) (h : D≤t) :
      q x t=milestone S (d.run x.val (t-D)) x.val := by
    by_cases same : D=t
    · subst t
      rw [early _ _ (le_refl _),show D-warm J=n by omega,(first x).finish,Nat.sub_self]
      by_cases m : x.val∈S
      · simp [A,milestone,m,d.init _ m]
      simp [A,milestone,m]
    simp [q,show ¬t≤D by omega]
  have idle (x : Actual C) (t : ℕ) (h : t≤warm J) : q x t=∅ := by
    rw [early _ _ (by omega),Nat.sub_eq_zero_of_le h,(first x).start]
  refine ⟨q,?_⟩
  constructor
  · intro t x y s
    by_cases free : t≤warm J
    · rw [idle _ _ free,idle _ _ free]
    by_cases a : x.val∈S
    · have c := (splice_flag inj s (by omega)).mp a
      by_cases e : t≤D
      · rw [early _ _ e,early _ _ e]
        simp [u,A,milestone,a,c]
      rw [late _ _ (by omega),late _ _ (by omega)]
      simp [milestone,a,c,D,splice_inside s a c]
    rw [splice_outside inj s (by omega) a]
  · exact fun x => idle x 0 (Nat.zero_le _)
  · intro x t time
    change t<D+r at time
    by_cases free : t<warm J
    · rw [idle _ _ free.le,idle _ _ free,self_dist];omega
    by_cases e : t<D
    · rw [early _ _ e.le,early _ _ e,show t+1-warm J=t-warm J+1 by omega]
      exact ((first x).step _ (by omega)).trans pos
    rw [late _ _ (by omega),late _ _ (by omega),show t+1-D=t-D+1 by omega]
    by_cases a : x.val∈S
    · simpa [milestone,a] using d.step _ a (t-D) (by omega)
    simp [milestone,a,self_dist]
  · intro x
    change q x (D+r)=ideal x.val
    rw [late _ _ (by omega),Nat.add_sub_cancel_left]
    by_cases a : x.val∈S
    · simp [milestone,a,d.done _ a]
    simp [milestone,a]

theorem splice_failure (pos : 0<b) (inj : Function.Injective tag)
    (sub : S⊆C) (bad : Threat S b O) : ¬FreeB C b O := by
  intro ok
  obtain ⟨⟨w,m⟩,r,⟨p⟩,short⟩ := bad
  let z : Actual C := ⟨w,sub m⟩
  have inc : S⊆cell (splice C tag p) z (cutoff J) := by
    intro v n
    exact compatible (splice C tag p) z ⟨v,sub n⟩ (splice_hidden m n)
  have sec := ok _ _ _ (splice_deploy pos inj p C)
  have g := (needed (show C.Nonempty from ⟨w,sub m⟩) sec).2 z (cutoff J) (by omega)
  rw [Nat.add_sub_cancel_left] at g
  exact short.not_ge ((width_mono inc).trans g)

theorem dynamic_test (pos : 0<b) (inj : Function.Injective tag) :
    FreeB C b O ↔ ∀ S, S⊆C → ¬Threat S b O := by
  constructor
  · exact fun ok _ sub bad => splice_failure pos inj sub bad ok
  rintro all X P T ⟨q,ok⟩
  by_cases live : C.Nonempty
  · apply achieves pos
    obtain ⟨w,m⟩ := live
    obtain ⟨x,h⟩ := P.full w m
    refine ⟨budget ok x,?_⟩
    intro y t time
    exact le_of_not_gt (fun short => all _ (filter_subset _ _)
      ⟨⟨_,member P y t⟩,T-t,recover ok y time,short⟩)
  exact ⟨q,ok,fun x _ _ => (live ⟨_,P.inside x⟩).elim⟩

#print axioms splice_hidden
#print axioms splice_flag
#print axioms splice_outside
#print axioms splice_inside
#print axioms splice_deploy
#print axioms splice_failure
#print axioms dynamic_test
end Reveal
