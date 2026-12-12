import Bundle
noncomputable section
namespace Recovery

variable {H G I B M : Type} [Fintype H] [Fintype I] [Fintype M] [DecidableEq M] [DecidableEq I]


omit [Fintype I] in
theorem total_cost {b : ℕ} {f : H → I} {g : H → G} {E : H → M}
    (d : ∀ h k, g h=g k → f h=f k → h=k) (p : fits b f g E) :
    Fintype.card H ≤ b * Fintype.card M := by
  rw [← Finset.card_univ,← Finset.card_univ]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=E) (fun _ _ => Finset.mem_univ _)
  intro m _
  have e : Set.InjOn f (↑(group E m) : Set H) := by
    intro h u k v q
    exact d h k (p.1 h k (by
      have a := (Finset.mem_filter.mp u).2
      have t := (Finset.mem_filter.mp v).2
      exact a.trans t.symm)) q
  have z := p.2 m
  rw [omitted,Finset.card_image_iff.mpr e] at z
  exact z

omit [Fintype I] [Fintype M] in
theorem bounded {b : ℕ} {E : H → M} {f : H → I} (m : M)
    (D : Finset I) (c : D.card ≤ b) (p : ∀ h, E h=m → f h ∈ D) :
    (omitted f E m).card ≤ b := by
  apply le_trans (Finset.card_le_card (show omitted f E m ⊆ D from ?_)) c
  intro i t
  obtain ⟨h,y,rfl⟩ := omitted_mem.mp t
  exact p h y

variable [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]

abbrev Dense (G B : Type) := G × G × B
abbrev Sparse (G B : Type) := G × B

def block (g : G) : Finset (G × B) := Finset.univ.image (fun b => (g,b))

omit [Fintype G] in
theorem block_count (g : G) : (block g (B:=B)).card ≤ Fintype.card B :=
  Finset.card_image_le.trans_eq Finset.card_univ

omit [Fintype G] in
theorem in_block (g : G) (b : B) : (g,b) ∈ block g :=
  Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

theorem dense_upper :
    fits (Fintype.card B) Prod.snd Prod.fst (fun h : Dense G B => (h.1,h.2.1)) := by
  refine ⟨fun _ _ e => congrArg (fun x : G × G => x.1) e,?_⟩
  rintro ⟨m,g⟩
  apply bounded _ (block g (B:=B)) (block_count _)
  rintro ⟨x,y,b⟩ e
  have t : y=g := congrArg (fun x : G × G => x.2) e
  subst y; exact in_block g b

theorem sparse_upper :
    fits (Fintype.card B) id Prod.fst (fun h : Sparse G B => h.1) := by
  refine ⟨fun _ _ e => e,?_⟩
  intro g
  apply bounded _ (block g (B:=B)) (block_count _)
  rintro ⟨x,b⟩ e
  change x=g at e
  subst x
  exact in_block _ _

variable [Nonempty B]

theorem dense_lower {E : Dense G B → M}
    (p : fits (Fintype.card B) Prod.snd Prod.fst E) :
    Fintype.card G*Fintype.card G ≤ Fintype.card M := by
  have z := total_cost (fun _ _ u v => Prod.ext u v) p
  rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc,mul_comm (Fintype.card B)] at z
  exact Nat.le_of_mul_le_mul_right z Fintype.card_pos

theorem sparse_lower {E : Sparse G B → M}
    (p : fits (Fintype.card B) id Prod.fst E) :
    Fintype.card G ≤ Fintype.card M := by
  let b := Classical.arbitrary B
  exact Fintype.card_le_of_injective (fun g : G => E (g,b))
    (fun _ _ e => p.1 _ _ e)

end Recovery

#print axioms Recovery.total_cost
#print axioms Recovery.bounded
#print axioms Recovery.block_count
#print axioms Recovery.in_block
#print axioms Recovery.dense_upper
#print axioms Recovery.sparse_upper
#print axioms Recovery.dense_lower
#print axioms Recovery.sparse_lower
