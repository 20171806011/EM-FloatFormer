import TwoNames
namespace Revise
open Finset
noncomputable section
variable {d : ℕ} {U : Type} {F : Probe d U} {p : State d U}
  {u v : U} {X Y A : Bits d} {i j k : Fin d}

/-- On this region, empty and nonempty inputs cannot share a summary. -/
def quiet (F : Probe d U) (p : State d U) (A : Bits d) :=
  ∀ z, reaches F p z ∅ → forbidden F p z A

def apart (F : Probe d U) (p : State d U) (X Y : Bits d) :=
  ∀ z, reaches F p z X → reaches F p z Y → False

theorem erase_needs (x : reaches F p u X) (y : reaches F p u Y) (i k : Fin d)
    (same : ∀ l, l≠k → (l∈X ↔ l∈Y))
    (sep : apart F p (X.erase i) (Y.erase i)) : F.addr u i false=k := by
  by_contra miss
  obtain ⟨z,a,b⟩ := erase_same x y i (same _ miss)
  exact sep z a b

theorem only_diff (h : quiet F p A) (b : j∈A) (ne : j≠i)
    (s : reaches F p u {i}) (e : reaches F p u {i,j}) :
    F.addr u i false=j := by
  apply erase_needs s e i j
  · intro l m; simp [m]
  · rw [erase_singleton,del_pair ne]
    exact fun z x y => h z x {j} (by simpa using b) (by simp) y

theorem single_test (h : quiet F p A) (b : j∈A) (ne : j≠i)
    (x : reaches F p u {i}) (y : reaches F p u {j}) :
    F.addr u i false=i ∨ F.addr u i false=j := by
  by_contra! m
  obtain ⟨z,a,c⟩ := erase_same x y i (by simp [m.1,m.2])
  rw [erase_singleton] at a
  rw [erase_eq_of_notMem (by simp [Ne.symm ne] : i∉({j} : Bits d))] at c
  exact h z a {j} (by simpa using b) (by simp) c

theorem excludes_pair (h : quiet F p A) (b : j∈A) (c : k∈A)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (x : reaches F p u {i}) (y : reaches F p u {j}) :
    ¬reaches F p u {i,k} := by
  intro e
  have r := only_diff h c ik.symm x e
  rcases single_test h b ij.symm x y with a|a
  · exact ik (a.symm.trans r)
  · exact jk (a.symm.trans r)

theorem excludes_vertex (h : quiet F p A) (b : j∈A) (c : k∈A)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (e : reaches F p v {i,j}) (g : reaches F p v {i,k}) :
    ¬reaches F p v {i} := by
  intro x
  exact jk ((only_diff h b ij.symm x e).symm.trans (only_diff h c ik.symm x g))

theorem excludes_triple (h : quiet F p A) (b : j∈A) (c : k∈A)
    (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (x : reaches F p u {i}) (y : reaches F p u {j}) (z : reaches F p u {k}) :
    ¬reaches F p u {i,j,k} := by
  intro e
  have test : F.addr u i false=i := by
    rcases single_test h b ij.symm x y with l|l
    · exact l
    · rcases single_test h c ik.symm x z with g|g
      · exact g
      · exact (jk (l.symm.trans g)).elim
  obtain ⟨t,a,diff⟩ := erase_same x e i (by simp [test])
  rw [erase_singleton] at a
  have del : ({i,j,k} : Bits d).erase i={j,k} := by ext m;simp;grind
  rw [del] at diff
  exact h t a {j,k} (by intro m g;simp at g;rcases g with rfl|rfl <;> assumption)
    (by simp) diff

def coverPos (F : Probe d U) (p : State d U) (A : Bits d) (u v : U) :=
  ∀ X : Bits d, X⊆A → X.Nonempty → ∀ z, reaches F p z X → z=u ∨ z=v

theorem pos_other (all : coverPos F p A u v) (s : X⊆A) (n : X.Nonempty)
    (bad : ¬reaches F p u X) : reaches F p v X := by
  obtain ⟨z,x⟩ := any_raw F p X
  rcases all X s n z x with rfl|rfl
  · exact (bad x).elim
  · exact x

theorem edge_needs (all : coverPos F p A u v) (b : j∈A)
    (ij : i≠j) (ik : i≠k) (e : reaches F p v {i,j}) (g : reaches F p v {i,j,k})
    (single : ¬reaches F p v {j}) (edge : ¬reaches F p u {j,k}) :
    F.addr v i false=k := by
  apply erase_needs e g i k
  · intro l m;simp [m]
  · have del : ({i,j,k} : Bits d).erase i={j,k} := by ext m;simp;grind
    rw [del_pair ij.symm,del]
    intro z x y
    rcases all {j} (by simpa using b) (by simp) z x with rfl|rfl
    · exact edge y
    · exact single x

/-- Two positive names cannot process three hidden positions, even when the
same raw vector may have more than one reachable name. -/
theorem triangle (h : quiet F p A) (all : coverPos F p A u v)
    (a : i∈A) (b : j∈A) (c : k∈A) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (x : reaches F p u {i}) (y : reaches F p u {j}) : False := by
  have noik := excludes_pair h b c ij ik jk x y
  have nojk := excludes_pair h a c ij.symm jk ik y x
  have sub : ∀ s t, s∈A → t∈A → ({s,t} : Bits d)⊆A := by
    intro s t l m w p
    simp at p;rcases p with rfl|rfl <;> assumption
  have eik := pos_other all (sub i k a c) (by simp) noik
  have ejk := pos_other all (sub j k b c) (by simp) nojk
  have nvk := excludes_vertex h a b ik.symm jk.symm ij
    (v:=v) (by rwa [pair_comm]) (by rwa [pair_comm])
  have rev : coverPos F p A v u := fun X s n z g => (all X s n z g).symm
  have z := pos_other rev (show ({k} : Bits d)⊆A by simpa using c) (by simp) nvk
  have noij := excludes_pair h c b ik ij jk.symm x z
  have eij := pos_other all (sub i j a b) (by simp) noij
  have nvj := excludes_vertex h a c ij.symm jk ik
    (v:=v) (by rwa [pair_comm]) ejk
  have noAll := excludes_triple h b c ij ik jk x y z
  have sAll : ({i,j,k} : Bits d)⊆A := by
    intro t m;simp at m;rcases m with rfl|rfl|rfl <;> assumption
  have big := pos_other all sAll (by simp) noAll
  have left := edge_needs all b ij ik eij big nvj nojk
  have right := edge_needs all c ik ij eik (by rwa [pair_comm k j]) nvk
    (by rwa [pair_comm])
  exact jk (right.symm.trans left)

#print axioms erase_needs
#print axioms only_diff
#print axioms single_test
#print axioms excludes_pair
#print axioms excludes_vertex
#print axioms excludes_triple
#print axioms pos_other
#print axioms edge_needs
#print axioms triangle
end
end Revise
