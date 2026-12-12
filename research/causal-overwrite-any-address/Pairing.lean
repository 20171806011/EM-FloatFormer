import PreRead
namespace Revise
open Finset
noncomputable section
variable {d r k W : ℕ}

/-- Each pair is a separate bit; k may be odd or zero. -/
abbrev Group (k : ℕ) := Fin ((k+1)/2)
def inPair (k : ℕ) (j : Group k) (i : Fin d) : Prop := i.val<k ∧ i.val/2=j.val
def nextTo (k : ℕ) (i l : Fin d) : Prop := l≠i ∧ l.val<k ∧ l.val/2=i.val/2

open scoped Classical in
def mate (k : ℕ) (i : Fin d) :=
  if h : ∃ l, nextTo k i l then Classical.choose h else i

theorem mate_unique (k : ℕ) (i l : Fin d) (h : nextTo k i l) : mate k i=l := by
  have ex : ∃ t, nextTo k i t := ⟨l,h⟩
  rw [mate,dite_eq_left ex]
  have g := Classical.choose_spec ex
  unfold nextTo at g h
  have uniq : ∀ a : Fin d, nextTo k i a → a=l := by
    intro a ha
    unfold nextTo at ha
    exact Fin.ext (by omega)
  exact uniq (Classical.choose ex) g

theorem mate_valid (k : ℕ) (i : Fin d) (h : mate k i≠i) : nextTo k i (mate k i) := by
  unfold mate at *
  split
  · exact Classical.choose_spec _
  · rename_i e
    rw [dite_eq_right e] at h
    contradiction

open scoped Classical in
def paired (k : ℕ) (X : Bits d) : Finset (Group k) :=
  univ.filter fun j => ∃ i∈X, inPair k j i

open scoped Classical in
def pairProbe (d k : ℕ) : Probe d (Finset (Group k)) where
  addr := fun _ i _ => mate k i
  next := fun z i b a => univ.filter fun j =>
    if inPair k j i then b=true ∨ (mate k i≠i ∧ a=true) else j∈z

theorem after_pair (k : ℕ) (X : Bits d) (i : Fin d) (b : Bool) :
    update (pairProbe d k) (paired k X) X i b=paired k (write X i b) := by
  classical
  ext j
  simp only [update,pairProbe,paired,mem_filter,mem_univ,true_and]
  by_cases c : inPair k j i
  · rw [ite_eq_left c]
    constructor
    · rintro (rfl|⟨a,v⟩)
      · exact ⟨i,by simp [write],c⟩
      · have value : mate k i∈X := of_decide_eq_true v
        obtain ⟨_,lt,eq⟩ := mate_valid k i a
        exact ⟨mate k i,by cases b <;> simp [write,a,value],lt,eq.trans c.2⟩
    · rintro ⟨l,v,lt,eq⟩
      by_cases e : l=i
      · subst l
        cases b <;> simp [write] at *
      · have a := mate_unique k i l ⟨e,lt,eq.trans c.2.symm⟩
        right
        refine ⟨by rw [a];exact e,decide_eq_true ?_⟩

        rw [a]
        cases b <;> simpa [write,e] using v
  · rw [ite_eq_right c]
    have unchanged : ∀ l, inPair k j l → (l∈write X i b ↔ l∈X) := by
      intro l m
      have h : l≠i := by rintro rfl;exact c m
      cases b <;> simp [write,h]
    constructor
    · rintro ⟨l,v,m⟩;exact ⟨l,(unchanged l m).mpr v,m⟩
    · rintro ⟨l,v,m⟩;exact ⟨l,(unchanged l m).mp v,m⟩

def rest (d k : ℕ) := (univ : Bits d).filter (fun i => k≤i.val)

theorem rest_size (h : k≤d) : (rest d k).card=d-k := by
  have e : rest d k=((univ : Bits k).map (Fin.castLEEmb h))ᶜ := by
    ext i
    simp only [rest,mem_filter,mem_univ,true_and,mem_compl,mem_map]
    constructor
    · intro lt
      rintro ⟨a,rfl⟩
      exact Nat.not_lt_of_le lt a.isLt
    · intro miss
      by_contra! lt
      exact miss ⟨⟨i.val,lt⟩,rfl⟩
  rw [e,card_compl,card_map,Fintype.card_fin,card_fin]

theorem paired_yes (k : ℕ) (X : Bits d) :
    (paired k X).Nonempty ↔ ((rest d k)ᶜ∩X).Nonempty := by
  simp only [paired,Finset.Nonempty,mem_filter,mem_univ,true_and,mem_inter,mem_compl,rest,
    not_le]
  constructor
  · rintro ⟨_,i,e,a,_⟩;exact ⟨i,a,e⟩
  · rintro ⟨i,a,e⟩;exact ⟨⟨i.val/2,by omega⟩,i,e,a,rfl⟩

def pairTree (d k : ℕ) (z : Finset (Group k)) : Tree d :=
  scan (decide z.Nonempty) (rest d k).toList

theorem paired_correct (k : ℕ) (X : Bits d) :
    soundP (pairProbe d k) (pairTree d k) (paired k X,X) := by
  apply invariantP _ _ _ (after_pair _)
  intro Y
  exact probe_rest _ _ _ (by simp [paired_yes])

theorem paired_upper (X : Bits d) (h : 2^((d-r+1)/2)≤W) : canProbe X r W := by
  refine ⟨Finset (Group (d-r)),inferInstance,pairProbe d (d-r),pairTree d (d-r),
    paired (d-r) X,?_,?_,paired_correct _ X⟩
  · simpa [Group,Fintype.card_finset] using h
  · intro u
    rw [pairTree,depth_scan,length_toList,rest_size (Nat.sub_le ..)]
    omega

theorem best_upper (X : Bits d)
    (h : min (d-r+1) (2^((d-r+1)/2))≤W) : canProbe X r W :=
  (min_le_iff.mp h).elim (addressed_upper X) (paired_upper X)

#print axioms mate_unique
#print axioms mate_valid
#print axioms after_pair
#print axioms rest_size
#print axioms paired_yes
#print axioms paired_correct
#print axioms paired_upper
#print axioms best_upper
end
end Revise
