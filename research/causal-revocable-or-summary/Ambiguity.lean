import Visible
namespace Revise
open Finset
noncomputable section
variable {d r : ℕ} {U : Type} {F : Driver d U} {f : Blind d U} {p : State d U}
  {q : U → Tree d} {S X Y Z : Bits d} {s : U}

/-- All raw subpatterns of S occur with one shared label; histories need not coincide. -/
def cube (F : Driver d U) (p : State d U) (S : Bits d) :=
  ∃ u, ∀ X⊆S, seen F p (u,X)

theorem base_cube (F : Driver d U) (p : State d U) : cube F p ∅ := by
  obtain ⟨u,q⟩ := to_empty F p
  exact ⟨u,fun X h => by rwa [subset_empty.mp h]⟩

theorem queried (ok : correct F q p) (cap : budget q r) (full : cube F p S) : S.card≤r := by
  obtain ⟨u,h⟩ := full
  have sub : S⊆zeroPath (q u) := by
    intro i m
    by_contra miss
    apply separated ok (h _ (empty_subset _)) (h _ (singleton_subset_iff.mpr m))
      (singleton_nonempty _)
    simpa using miss
  exact (card_le_card sub).trans ((path_bound _).trans (cap _))

theorem blank (f : Blind d U) (s : U) (X Y : Bits d) (w : Edits d) :
    (run (forget f) (s,X) w).1=(run (forget f) (s,Y) w).1 := by
  induction w generalizing s X Y with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    exact ih (f s i b) (write X i b) (write Y i b)

theorem reflect (full : cube F p S) (h : Y⊆Sᶜ) :
    ∃ u, ∀ X⊆S, seen F p (u,X∪Y) := by
  obtain ⟨v,all⟩ := full
  obtain ⟨u,q⟩ := from_empty F v Y
  refine ⟨u,?_⟩
  intro X sub
  have vq := transport q (Y:=X) (fun i a b => mem_compl.mp (h b) (sub a))
  simp only [extra,empty_union] at vq
  rw [union_comm]
  exact after (all _ sub) vq

theorem restrict_to (f : Blind d U) (s : U) (B : Bits d) :
    ∃ u, ∀ Y, seen (forget f) p (s,Y) → seen (forget f) p (u,Y ∩ B) := by
  let z := paint Bᶜ false
  refine ⟨(run (forget f) (s,∅) z).1,?_⟩
  intro Y h
  refine after h (S:=Bᶜ) ⟨z,in_paint _ _,?_⟩
  refine Prod.ext (blank ..) ?_
  unfold z
  rw [painted]
  ext i
  simp

theorem grow_at (a : Y⊆Sᶜ) (b : Z⊆Sᶜ)
    (u : ∀ X⊆S, seen (forget f) p (s,X∪Y)) (v : ∀ X⊆S, seen (forget f) p (s,X∪Z))
    (i : Fin d) (yes : i∈Y) (no : i∉Z) : cube (forget f) p (insert i S) := by
  obtain ⟨t,use⟩ := restrict_to (p:=p) f s (insert i S)
  refine ⟨t,?_⟩
  intro X h
  have sub : X.erase i⊆S := by
    intro j m
    have g := mem_erase.mp m
    exact (mem_insert.mp (h g.2)).resolve_left g.1
  let B := if i∈X then Y else Z
  have out : B⊆Sᶜ := by unfold B;split;exact a;exact b
  have only : i∈B ↔ i∈X := by by_cases l : i∈X <;> simp [B,l,yes,no]
  have hit : seen (forget f) p (s,X.erase i∪B) := by
    unfold B;split
    · exact u _ sub
    · exact v _ sub
  have eq : (X.erase i∪B) ∩ insert i S = X := by
    ext j
    by_cases e : j=i
    · subst j;simp [only]
    have g : j∈X → j∈S := fun m => (mem_insert.mp (h m)).resolve_left e
    have o : j∈B → j∉S := fun m => mem_compl.mp (out m)
    simp [e];tauto
  exact eq ▸ use _ hit

theorem grow [Fintype U] (full : cube (forget f) p S)
    (small : Fintype.card U<2^(d-S.card)) :
    ∃ i, i∉S ∧ cube (forget f) p (insert i S) := by
  let C := (Sᶜ).powerset
  have row (v : ↥C) : ∃ u, ∀ X⊆S, seen (forget f) p (u,X∪v.val) :=
    reflect full (mem_powerset.mp v.property)
  choose h g using row
  have many : Fintype.card U<Fintype.card (↥C) := by
    rw [Fintype.card_coe,show C=(Sᶜ).powerset from rfl,card_powerset,card_compl,Fintype.card_fin]
    exact small
  obtain ⟨y,z,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt h many
  have a := mem_powerset.mp y.property
  have b := mem_powerset.mp z.property
  have gy := g y
  have gz := g z
  rw [eq] at gy
  by_cases sub : y.val⊆z.val
  · have m : ¬ z.val⊆y.val := fun m => ne (Subtype.ext (Subset.antisymm sub m))
    obtain ⟨i,yes,no⟩ := not_subset.mp m
    exact ⟨i,mem_compl.mp (b yes),grow_at b a gz gy i yes no⟩
  · obtain ⟨i,yes,no⟩ := not_subset.mp sub
    exact ⟨i,mem_compl.mp (a yes),grow_at a b gy gz i yes no⟩

theorem blind_lower [Fintype U] (ok : correct (forget f) q p) (cap : budget q r) :
    2^(d-r)≤Fintype.card U := by
  classical
  let C := univ.filter (cube (forget f) p)
  have h : C.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,base_cube _ _⟩⟩
  obtain ⟨S,a,best⟩ := exists_max_image C card h
  have full := (mem_filter.mp a).2
  have len := queried ok cap full
  by_contra! small
  have more := Nat.pow_le_pow_right (n:=2) (by decide) (show d-r≤d-S.card by omega)
  obtain ⟨i,hole,q⟩ := grow full (lt_of_lt_of_le small more)
  have v := best (insert i S) (mem_filter.mpr ⟨mem_univ _,q⟩)
  rw [card_insert_of_notMem hole] at v
  omega

#print axioms base_cube
#print axioms queried
#print axioms blank
#print axioms reflect
#print axioms restrict_to
#print axioms grow_at
#print axioms grow
#print axioms blind_lower
end
end Revise
