import Interface
noncomputable section
namespace Revision

variable {n r : ℕ}

abbrev Rows (n r : ℕ) := Σ i : Ix n, Fin (if r < i.val then i.val else 0)

def toRow (x : Slot n r) : Rows n r :=
  ⟨x.val.1,⟨x.val.2.val,by rw [ite_eq_left x.property.1]; exact x.property.2⟩⟩

def fromRow (x : Rows n r) : Slot n r := by
  obtain ⟨i,⟨j,hj⟩⟩ := x
  have p : r < i.val := by
    by_contra h
    have v := hj
    rw [ite_eq_right h] at v
    omega
  have t : j < i.val := by
    have v := hj
    rw [ite_eq_left p] at v
    exact v
  exact ⟨(i,⟨j,by omega⟩),p,t⟩

def rowEquiv : Slot n r ≃ Rows n r where
  toFun := toRow
  invFun := fromRow
  left_inv := by rintro ⟨⟨i,j⟩,u⟩; rfl
  right_inv := by rintro ⟨i,j⟩; rfl

theorem depth_triangle (p : r ≤ n) :
    depth n r + (r+1)*r/2 = (n+1)*n/2 := by
  have h : depth n r=∑ i ∈ Finset.range (n+1), if r < i then i else 0 := by
    rw [depth,Fintype.card_congr rowEquiv,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun i => if r < i then i else 0) _
  have y : (Finset.range (n+1)).filter (fun i => r < i) = Finset.Ico (r+1) (n+1) := by
    ext i; simp; omega
  rw [h,← Finset.sum_filter,y,add_comm]
  have z := Finset.sum_range_add_sum_Ico (fun k => k) (Nat.succ_le_succ p)
  rw [Finset.sum_range_id,Finset.sum_range_id] at z
  exact z

theorem depth_positive (p : r < n) : 0 < depth n r := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨(⟨n,by omega⟩,0),p,show 0 < n by omega⟩⟩

def key (u : Slot n r) := (n-u.val.1.val)*(n+1)+u.val.2.val

theorem key_order {x y : Slot n r} (t : x.val.1 < y.val.1) : key y < key x := by
  have v := y.val.1.isLt
  have w : x.val.1.val < y.val.1.val := t
  have h : n-y.val.1.val+1 ≤ n-x.val.1.val := by omega
  have a := Nat.mul_le_mul_right (n+1) h
  rw [Nat.add_mul,one_mul] at a
  have := y.val.2.isLt
  unfold key; omega

theorem key_inj : Function.Injective (key (n:=n) (r:=r)) := by
  intro x y h
  have i : x.val.1=y.val.1 := by
    rcases lt_trichotomy x.val.1 y.val.1 with t|t|t
    · exact False.elim ((key_order t).ne h.symm)
    · exact t
    exact False.elim ((key_order t).ne h)
  unfold key at h
  rw [i] at h
  exact Subtype.ext (Prod.ext i (Fin.ext (Nat.add_left_cancel h)))

def schedule (n r : ℕ) : Fin (depth n r) ≃ Slot n r :=
  letI := LinearOrder.lift' (key (n:=n) (r:=r)) key_inj
  (Fintype.orderIsoFinOfCardEq (Slot n r) (show Fintype.card (Slot n r) = depth n r from rfl)).toEquiv

theorem before {i j : Fin (depth n r)} (e : i < j) :
    key (schedule n r i) < key (schedule n r j) := by
  have sorted {X : Type} [Fintype X] (f : X → ℕ) (p : Function.Injective f)
      (h : Fintype.card X = depth n r) :
      letI := LinearOrder.lift' f p
      let z := Fintype.orderIsoFinOfCardEq X h
      f (z i) < f (z j) := by
    let inst := LinearOrder.lift' f p
    exact (Fintype.orderIsoFinOfCardEq X h).strictMono e
  exact sorted key key_inj (show Fintype.card (Slot n r) = depth n r from rfl)

theorem first_slot (p : r < n) :
    (schedule n r ⟨0,depth_positive p⟩).val=(⟨n,by omega⟩,0) := by
  let h : Slot n r := ⟨(⟨n,by omega⟩,0),p,show 0 < n by omega⟩
  obtain ⟨j,e⟩ := (schedule n r).surjective h
  have z : j=⟨0,depth_positive p⟩ := by
    by_contra q
    have f := before (show (⟨0,depth_positive p⟩ : Fin (depth n r)) < j by change 0 < j.val; by_contra! t; exact q (Fin.ext (by simpa using t)))
    rw [e] at f
    have k : key h=0 := by simp [key,h]
    omega
  rw [← z,e]

end Revision

#print axioms Revision.depth_triangle
#print axioms Revision.depth_positive
#print axioms Revision.key_order
#print axioms Revision.key_inj
#print axioms Revision.before
#print axioms Revision.first_slot
