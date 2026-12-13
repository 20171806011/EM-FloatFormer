import CarryOmit

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {M : Type} [Fintype M]
variable {n r : ℕ} [NeZero n] {x : ℝ} {p : Law (Fin n)} {h : M → Fin n}

omit [Fintype M] in
/-- If an interval is missed, only ranks strictly below the interval
can pay for the requested prefix. -/
theorem must_hit (u : Hits (geometricRow n) p fare 0 h)
    (i j : Fin n) (k : before (geometricRow n) j <
      cdf p i) : ∃ m, j ≤ h m ∧ h m ≤ i := by
  obtain ⟨m,a,b⟩ := u i ((before_nn _ _).trans_lt k)
  refine ⟨m,le_of_not_gt fun t => k.not_ge (b.trans (cdf_before _ t)),?_⟩
  exact Nat.le_of_succ_le_succ (fare_rank.mp a)

theorem double_omission (l : 0 ≤ x) (i j : Fin n) (w : j.val+1 = i.val) :
    firstMass n ≤ (1/3+x)*cdf (geometricRow n) i-(2/3+x)*before (geometricRow n) j := by
  have b : (1:ℝ)/3*firstMass n ≤ omitPrice n x i.val := by
    unfold omitPrice
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mass_pos n).le
  have a : firstMass n ≤ (geometricRow n).p j := by
    rw [geometric_before]
    exact le_add_of_nonneg_left (before_nn _ _)
  have z := missing_charge x i
  have u := prefix_previous (geometricRow n) j i w
  rw [← u,cdf_add (geometricRow n) j, mul_add (2/3+x)] at z
  have g := mul_le_mul (show (2:ℝ)/3 ≤ 2/3+x by linarith) a (mass_pos n).le
    (show 0 ≤ 2/3+x by linarith)
  linarith only [z,g,b]

def requiredSlot (r : ℕ) (j y : ℕ) :=
  (j < r-1 ∧ 2*j ≤ y ∧ y ≤ 2*j+1) ∨ (r-1 ≤ j ∧ y = j+r-1)

theorem disjoint_slots {j i y : ℕ} (a : 1 ≤ r)
    (u : requiredSlot r i y) (v : requiredSlot r j y) : i = j := by
  unfold requiredSlot at *
  omega

omit [Fintype M] in
theorem slot_witness (a : 1 ≤ r) (b : 2*r ≤ n) (l : 0 ≤ x)
    (small : breakCost n r x ≤ firstMass n)
    (u : Hits (geometricRow n) p fare 0 h)
    (below : ∀ i, (1/3+x)*cdf (geometricRow n) i-(2/3+x)*cdf p i < breakCost n r x)
    (k : Fin (n-r+1)) : ∃ m, requiredSlot r k.val (h m).val := by
  have step (i j : Fin n)
      (v : breakCost n r x ≤ (1/3+x)*cdf (geometricRow n) i-(2/3+x)*before (geometricRow n) j) :
      ∃ m, j ≤ h m ∧ h m ≤ i := by
    apply must_hit u
    by_contra! bad
    have m := mul_le_mul_of_nonneg_left bad (show 0 ≤ 2/3+x by linarith)
    linarith only [m,below i,v]
  rcases lt_or_ge k.val (r-1) with z|z
  · let i : Fin n := ⟨2*k.val+1,by omega⟩
    let j : Fin n := ⟨2*k.val,by omega⟩
    obtain ⟨m,left,right⟩ := step i j (small.trans (double_omission l i j rfl))
    exact ⟨m,Or.inl ⟨z,left,right⟩⟩
  let i : Fin n := ⟨k.val+r-1,by omega⟩
  have v : breakCost n r x ≤ omitPrice n x i.val := omit_mono n l (by unfold i;dsimp;omega)
  obtain ⟨m,left,right⟩ := step i i (v.trans_eq (missing_charge x i).symm)
  exact ⟨m,Or.inr ⟨z,congrArg Fin.val (le_antisymm right left)⟩⟩

theorem omission_forced (a : 1 ≤ r) (b : 2*r ≤ n) (l : 0 ≤ x) (v : x < 1/3)
    (small : breakCost n r x ≤ firstMass n)
    (size : Fintype.card M ≤ n-r) (u : Hits (geometricRow n) p fare 0 h) :
    breakCost n r x ≤ premium (⟨p,geometricRow n⟩ : Pair _) (shifted x l v) := by
  by_contra! bad
  have below (i : Fin n) :
      (1/3+x)*cdf (geometricRow n) i-(2/3+x)*cdf p i < breakCost n r x :=
    (shift_forces l v le_rfl i).trans_lt bad
  let f := fun i : Fin (n-r+1) => (slot_witness a b l small u below i).choose
  have t (i : Fin (n-r+1)) : requiredSlot r i.val (h (f i)).val :=
    (slot_witness a b l small u below i).choose_spec
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (disjoint_slots a (t i) (eq.symm ▸ t j))
  have z := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at z
  omega


end Carry

#print axioms Carry.must_hit
#print axioms Carry.double_omission
#print axioms Carry.disjoint_slots
#print axioms Carry.slot_witness
#print axioms Carry.omission_forced
