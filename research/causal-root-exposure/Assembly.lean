import Transport
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


theorem compile_halt (h : H) (P : Tariff A O)
    {d : ℝ} {v : W} (p : d=(desk t).p h) (q : (desk t).valid h v)
    (z : gain h t P=0) :
    wins h t P (fun _ => ⟨none,d,v⟩) := by
  refine ⟨?_,?_⟩
  · cases t <;> exact q
  rw [opt,z,sub_zero]
  cases t <;> exact (strict_score _ _ _).mpr p

theorem compile_trial (h : H) (P : Tariff A O) (a : A) (v : W)
    (tail : O → Policy A O W)
    (p : bid r l n h P a=gain h (.ask r l n) P)
    (q : ∀ o, wins h (n a o) (child P a o) (tail o)) :
    wins h (.ask r l n) P (stitch ⟨some a,0,v⟩ (fun _ => tail)) := by
  refine ⟨fun o => (q o).1,?_⟩
  change price P a+(∑ o, l.q h a o * loss h (n a o) (child P a o) (tail o))=_
  rw [opt,desk,← p,bid,amount]
  simp only [fun o => (q o).2,opt]
  ring

theorem assemble_node (z : ∀ h, 0 < w h) (v : joined r l n s b w) :
    contract s b w (.ask r l n) := by
  have u (h : H) (P : Tariff A O) := observed_equal r l n z v P h s
  refine ⟨u,?_⟩
  intro P c
  rcases lt_or_eq_of_le (seen_le b (z s) (.ask r l n) P) with e|e
  · obtain ⟨a,d⟩ := purchase_if r l n (z s) e
    have y := d.trans_lt e
    obtain ⟨g,f⟩ := activate r l n z v y
    choose π q using fun o => (v.2.2 a o g).2 (child P a o) (f s o)
    obtain ⟨v₀,_⟩ := r.possible s
    refine ⟨stitch ⟨some a,0,v₀⟩ (fun _ => π),?_⟩
    intro h
    have i := ((move_transfer r l n z v y h).trans d).trans (u h P).symm
    exact compile_trial _ _ _ h P a v₀ π
      (exposed_move r l n (z h) i ((u h P).trans_lt c)) (fun o => q o h)
  obtain ⟨d,j,q⟩ := v.1.2.2 (e.symm.trans_lt c)
  refine ⟨fun _ => ⟨none,d,j⟩,?_⟩
  intro h
  exact compile_halt h P (q h).1 (q h).2
    (tie_stop (z h) ((u h P).trans_lt c) (((u h P).trans e).trans (v.1.1 h).symm))

theorem assemble_leaf (p : 0 < b)
    (u : visible s b w (.endAt r : Tree H A O W)) :
    contract s b w (.endAt r : Tree H A O W) := by
  have z (h : H) (P : Tariff A O) :
      seen b w h (.endAt r) P=stopCost b w h (.endAt r : Tree H A O W) := by
    simp only [seen,stopCost,shift,gain,sub_zero]
  have y : stopCost b w s (.endAt r : Tree H A O W)<b := by
    simpa [stopCost,gain] using p
  obtain ⟨d,i,g⟩ := u.2.2 y
  exact ⟨fun h P => (z h P).trans ((u.1 h).trans (z s P).symm),
    fun P _ => ⟨fun _ => ⟨none,d,i⟩,fun h => compile_halt h P (g h).1 (g h).2 rfl⟩⟩

theorem assembly (p : 0 < b) (z : ∀ h, 0 < w h) (u : test s t b w) :
    contract s b w t := by
  induction t generalizing b w with
  | endAt d => exact assemble_leaf d p u
  | ask d q m ih => exact assemble_node d q m z ⟨u.1,u.2.1,fun a o e =>
      ih a o e (edge_pos q z a o) (u.2.2 a o e)⟩

theorem exact_frame (p : 0 < b) (z : ∀ h, 0 < w h) :
    contract s b w t ↔ test s t b w :=
  ⟨descent p z,assembly p z⟩

end Recovery

#print axioms Recovery.compile_halt
#print axioms Recovery.compile_trial
#print axioms Recovery.assemble_node
#print axioms Recovery.assemble_leaf
#print axioms Recovery.assembly
#print axioms Recovery.exact_frame
