import Line
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

/-- Degree with name multiplicities: m=1 for a marked singleton,
m=2 for the number of available incident two-miss edges. -/
def deg (m : ℕ) (v : U → Bool) (b : U → I → Slot) (x : World I) (i : I) :=
  ∑ u, flag ℕ (v u=x.1 ∧ (missed (b u) x).card=m ∧ i∈missed (b u) x)

theorem degrees (h : tight r v b) (free : vacant v b x) (i : I) :
    r * deg 1 v b x i + deg 2 v b x i = r := by
  refine Eq.trans ?_ (balance h free i)
  rw [deg,deg,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases w : i∈missed (b u) x
  · have e : 0<(missed (b u) x).card := card_pos.mpr ⟨i,w⟩
    have one : (missed (b u) x).card-1=0 ↔ (missed (b u) x).card=1 := by omega
    have two : (missed (b u) x).card-1=1 ↔ (missed (b u) x).card=2 := by omega
    by_cases sign : v u=x.1
    · simp only [expense,weight,w,coeff,flag,sign,true_and,and_true,one,two,
        ite_true]
      split_ifs <;> omega
    · simp [flag,expense,weight,sign]
  · simp [flag,expense,w]

theorem regular (hr : 0<r) (h : tight r v b) (free : vacant v b x) (i : I) :
    (deg 1 v b x i=1 ∧ deg 2 v b x i=0) ∨
      (deg 1 v b x i=0 ∧ deg 2 v b x i=r) := by
  have d := degrees h free i
  have low : deg 1 v b x i≤1 := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [Nat.mul_one]
    exact (Nat.le_add_right ..).trans_eq d
  by_cases e : deg 1 v b x i=1
  · rw [e,Nat.mul_one] at d
    exact Or.inl ⟨e,by omega⟩
  · have z : deg 1 v b x i=0 := by omega
    rw [z,Nat.mul_zero,zero_add] at d
    exact Or.inr ⟨z,d⟩

theorem marked_count (h : tight r v b) (free : vacant v b x) :
    ∑ i, deg 1 v b x i = r := by
  rw [←h x]
  unfold deg
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  by_cases sign : v u=x.1
  · have e : 0<(missed (b u) x).card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr fun a => free u (empty_box.mpr ⟨sign,a⟩))
    by_cases c : (missed (b u) x).card=1
    · obtain ⟨j,g⟩ := card_eq_one.mp c
      simp [count,sign,flag,g,coeff]
    · simp [count,sign,flag,coeff,c,Nat.ne_of_gt e]
  · simp [count,flag,sign]

theorem slot_intersection :
    ∀ p : Point, ∀ A B : Slot,
      (p∈A.val ↔ p∈B.val) → ∃ q, q∈A.val ∧ q∈B.val := by decide

theorem collision (hr : 0<r) (h : tight r v b) {u z : U}
    (same : v u=v z) (m : missed (b u) x=missed (b z) x) : u=z := by
  have both (i : I) : x.2 i∈(b u i).val ↔ x.2 i∈(b z i).val := by
    apply not_iff_not.mp
    rw [←missed_mem,m,missed_mem]
  choose y hy using fun i => slot_intersection _ _ _ (both i)
  let X : World I := (v u,y)
  have su : count r v b X u=r := by
    have c := (empty_box.mp (show inside (v u) (b u) X from ⟨rfl,fun i => (hy i).1⟩)).2
    simp [count,c,coeff,X]
  have sz : count r v b X z=r := by
    have c := (empty_box.mp (show inside (v z) (b z) X from ⟨same.symm,fun i => (hy i).2⟩)).2
    have eq : v z=X.1 := same.symm
    simp [count,c,coeff,eq]
  by_contra ne
  have g := sum_le_sum_of_subset (f:=count r v b X) (subset_univ ({u,z} : Finset U))
  rw [sum_pair ne,su,sz,h X] at g
  omega

#print axioms degrees
#print axioms regular
#print axioms marked_count
#print axioms slot_intersection
#print axioms collision
end
end Sealed.Rate.Face
