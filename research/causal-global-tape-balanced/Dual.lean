import Centers
import Machine
namespace Dimension
noncomputable section
variable {S A O : Type} {s : S} {o : Decoder S O} {F : Target A O}
  {T n j : ℕ} {a e : ℝ} {u v : Tape S A}

def leftRel (s : S) (u v : Tape S A) :=
  u.length=v.length ∧ ∀ x, x.length=u.length → run s u x=run s v x

def rightRel (o : Decoder S O) (u v : Tape S A) :=
  u.length=v.length ∧ ∀ z x, x.length=u.length →
    o (run z u.reverse x)=o (run z v.reverse x)

def leftView (s : S) : View (Row S A) where
  rel := leftRel s
  refl := fun _ => ⟨rfl,fun _ _ => rfl⟩
  symm := fun h => ⟨h.1.symm,fun _ l => (h.2 _ (l.trans h.1.symm)).symm⟩
  trans := fun h k => ⟨h.1.trans k.1,fun _ l => (h.2 _ l).trans (k.2 _ (l.trans h.1))⟩
  next := by
    intro u v h d
    refine ⟨by simp [h.1],fun x l => ?_⟩
    obtain ⟨p,q,lp,_,rfl⟩ := factor x u [d] l
    rw [split s u p lp,split s v p (lp.trans h.1),h.2 _ lp]

def rightView (o : Decoder S O) : View (Row S A) where
  rel := rightRel o
  refl := fun _ => ⟨rfl,fun _ _ _ => rfl⟩
  symm := fun h => ⟨h.1.symm,fun _ _ l => (h.2 _ _ (l.trans h.1.symm)).symm⟩
  trans := fun h k => ⟨h.1.trans k.1,fun _ _ l => (h.2 _ _ l).trans (k.2 _ _ (l.trans h.1))⟩
  next := by
    intro u v h d
    refine ⟨by simp [h.1],fun z x l => ?_⟩
    cases x with
    | nil => simp at l
    | cons b w =>
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,run]
      exact h.2 _ _ (by simpa using l)

variable {D : Type} [Fintype D] {ν : Law D} {P Q H : List D → Prop}

theorem either_bad (h : ∀ z, z.length=n → H z → P z → Q z → False) :
    mass ν n H ≤ mass ν n (fun v => ¬P v)+mass ν n (fun v => ¬Q v) := by
  apply sub_le_iff_le_add'.mp
  unfold mass
  rw [←minus]
  apply mono
  intro z l
  by_cases g : H z
  · rw [yes g]
    by_cases p : P z
    · have b : ¬Q z := h _ l g p
      norm_num [bit,p,b]
    · by_cases q : Q z <;> norm_num [bit,p,q]
  · rw [no g]
    by_cases p : P z <;> by_cases q : Q z <;> norm_num [bit,p,q]

theorem both_good (p : a≤mass ν n P) (q : a≤mass ν n Q) :
    2*a-1≤mass ν n (fun v => P v ∧ Q v) := by
  have b : mass ν n (fun v => ¬(P v ∧ Q v)) ≤
      mass ν n (fun v => ¬P v)+mass ν n (fun v => ¬Q v) :=
    either_bad (fun _ _ h x y => h ⟨x,y⟩)
  rw [error_mass,error_mass,error_mass] at b
  linarith

variable [Fintype (Row S A)] {μ : Law (Row S A)}

theorem guardL (amp : ∀ i, i≤j → a≤mass μ (T-i) (separate o)) :
    guard μ (allWords s o F) T j a (leftView s) := by
  intro u v len le neq
  unfold loss
  rw [←len]
  refine le_trans (amp _ le) (either_bad (P:=fun w => allWords s o F (u++w))
    (Q:=fun w => allWords s o F (v++w)) ?_)
  intro w _ full l r
  apply neq
  refine ⟨len,fun x lx => ?_⟩
  by_contra bad
  obtain ⟨y,ly,h⟩ := full _ _ bad
  exact h ((actual l x y lx ly).trans (actual r x y (lx.trans len) ly).symm)

theorem guardR (amp : ∀ i, i≤j → a≤mass μ (T-i) (reach s)) :
    guard μ (fun p => allWords s o F p.reverse) T j a (rightView o) := by
  intro u v len le neq
  unfold loss
  rw [←len]
  have revH : mass μ (T-u.length) (fun w => reach s w.reverse) =
      mass μ (T-u.length) (reach s) := rev μ _ (fun w => bit (reach s w))
  refine le_trans ((amp _ le).trans revH.ge) (either_bad
    (P:=fun w => allWords s o F (u++w).reverse)
    (Q:=fun w => allWords s o F (v++w).reverse) ?_)
  intro w _ full l r
  rw [List.reverse_append] at l r
  apply neq
  refine ⟨len,fun z y ly => ?_⟩
  obtain ⟨x,lx,rfl⟩ := full z
  exact (actual l x y lx (by simp [ly])).trans (actual r x y lx (by simp [ly,len])).symm

#print axioms either_bad
#print axioms both_good
#print axioms guardL
#print axioms guardR
end
end Dimension
