import Archive
noncomputable section
namespace Recovery

variable {G B M : Type} [Fintype G] [Fintype B] [DecidableEq G] [DecidableEq B]
  [Nonempty G] [Nonempty B]


variable (c : Codes G)

def densePlant : Plant (Dense G B) (ProofRule (G × B)) :=
  archive c Prod.fst Prod.snd (Fintype.card_pos (α:=B))

def sparsePlant : Plant (Sparse G B) (ProofRule (G × B)) :=
  archive c Prod.fst id (Fintype.card_pos (α:=B))

theorem live_upper :
    works (fun h : Dense G B => (h.1,h.2.1)) (long (densePlant c)) ∧
    works (fun h : Sparse G B => h.1) (long (sparsePlant c)) :=
  ⟨(exact_after _ _ _ _ _).mpr dense_upper,(exact_after _ _ _ _ _).mpr sparse_upper⟩

theorem old_upper :
    works (fun h : Dense G B => h.2.1) (short (densePlant c)) ∧
    works (fun h : Sparse G B => h.1) (short (sparsePlant c)) := by
  refine ⟨(exact_before _ _ _ _ _).mpr ?_,(exact_before _ _ _ _ _).mpr sparse_upper.2⟩
  intro g
  apply bounded _ (block g (B:=B)) (block_count _)
  rintro ⟨_,y,b⟩ e
  change y=g at e
  subst y
  exact in_block _ _

variable [Fintype M] [DecidableEq M]

theorem live_dense {E : Dense G B → M} (u : works E (long (densePlant c))) :
    Fintype.card G*Fintype.card G ≤ Fintype.card M :=
  dense_lower ((exact_after _ _ _ _ _).mp u)

theorem live_sparse {E : Sparse G B → M} (u : works E (long (sparsePlant c))) :
    Fintype.card G ≤ Fintype.card M :=
  sparse_lower ((exact_after _ _ _ _ _).mp u)

omit [Nonempty G] in
theorem old_count (F : Sparse G B → M)
    (z : ∀ m, (omitted id F m).card ≤ Fintype.card B) :
    Fintype.card G ≤ Fintype.card M := by
  have q : fits (Fintype.card B) id (fun _ : Sparse G B => ()) F :=
    ⟨fun _ _ _ => rfl,z⟩
  have v := total_cost (fun _ _ _ e => e) q
  rw [Fintype.card_prod,mul_comm (Fintype.card B)] at v
  exact Nat.le_of_mul_le_mul_right v Fintype.card_pos

theorem old_sparse {E : Sparse G B → M} (u : works E (short (sparsePlant c))) :
    Fintype.card G ≤ Fintype.card M := old_count E ((exact_before _ _ _ _ _).mp u)

theorem old_dense {E : Dense G B → M} (u : works E (short (densePlant c))) :
    Fintype.card G ≤ Fintype.card M := by
  let g := Classical.arbitrary G
  apply old_count (fun i : Sparse G B => E (g,i))
  intro m
  have z := (exact_before _ _ _ _ _).mp u m
  apply le_trans _ z
  apply Finset.card_le_card
  intro i p
  obtain ⟨j,a,rfl⟩ := omitted_mem.mp p
  exact omitted_mem.mpr ⟨(g,j),a,rfl⟩

end Recovery

#print axioms Recovery.live_upper
#print axioms Recovery.old_upper
#print axioms Recovery.live_dense
#print axioms Recovery.live_sparse
#print axioms Recovery.old_count
#print axioms Recovery.old_sparse
#print axioms Recovery.old_dense
