import Holes
namespace Revise
open Finset

def side (S : Finset Five) (p : Bool) : Finset Row := univ.filter fun x => point p x∈S

def dominates (S : Finset Five) := ∀ x : Five, ∃ y∈S, d5 x y≤1

def phase : Five ≃ Five where
  toFun x := point x.1 x.2
  invFun x := point x.1 x.2
  left_inv := fun x => unwind x.1 x.2
  right_inv := fun x => unwind x.1 x.2

theorem counts (S : Finset Five) : (side S true).card+(side S false).card=S.card := by
  have g := phase.sum_comp (fun u => if u∈S then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at g
  simp only [←card_filter,filter_mem_eq_inter,univ_inter] at g
  exact g

theorem cross {S : Finset Five} (h : dominates S) (p : Bool) :
    reaches (side S p) (side S (!p)) := by
  intro x
  obtain ⟨u,mem,d⟩ := h (point p x)
  let q := u.1 ^^ odd u.2
  have hq : point q u.2=u := unwind _ _
  have a : u.2∈side S q := mem_filter.mpr ⟨mem_univ _,hq.symm ▸ mem⟩
  have b := (at_most_one p q x u.2).mp (by rw [hq];exact d)
  by_cases eq : p=q
  · rw [ite_eq_left eq] at b
    exact Or.inl (by rw [b,eq];exact a)
  · rw [ite_eq_right eq] at b
    have g : (!p)=q := by clear_value q;cases p <;> cases q <;> simp_all
    exact Or.inr ⟨u.2,by rw [g];exact a,b⟩

theorem capacity {A B : Finset Row} (h : reaches A B) :
    16 ≤ A.card+B.card*5 := by
  have sub : univ⊆A∪B.biUnion ball := by
    intro x _
    rcases h x with m|⟨y,mem,n⟩
    · exact mem_union_left _ m
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem,mem_filter.mpr ⟨mem_univ _,n⟩⟩)
  have c := (card_le_card sub).trans (card_union_le ..)
  have e : (B.biUnion ball).card≤B.card*5 := by
    apply le_trans card_biUnion_le
    simp [five_points]
  exact c.trans (Nat.add_le_add_left e _)

theorem translated {A B : Finset Row} (h : reaches A B) (a : Row) :
    reaches (A.image (shift a)) (B.image (shift a)) := by
  intro x
  rcases h (shift a x) with y|⟨z,m,g⟩
  · exact Or.inl (mem_image.mpr ⟨_,y,cancel a x⟩)
  · right
    refine ⟨_,mem_image.mpr ⟨_,m,rfl⟩,?_⟩
    simpa only [cancel] using (carries a (shift a x) z).trans g

theorem no_six (S : Finset Five) (h : dominates S) : 7≤S.card := by
  by_contra! small
  have ab := cross h true
  have ba := cross h false
  simp only [Bool.not_true, Bool.not_false] at ab ba
  have ac := capacity ab
  have bc := capacity ba
  have total := counts S
  have a3 : (side S true).card=3 := by omega
  have b3 : (side S false).card=3 := by omega
  obtain ⟨x,y,z,_,_,_,eq⟩ := card_eq_three.mp a3
  have g := translated ab x
  have k := translated ba x
  rw [eq,image_insert,image_insert,image_singleton,self] at g k
  exact opposite_blocked _ _ _ (card_image_le.trans_eq b3) g k

#print axioms counts
#print axioms cross
#print axioms capacity
#print axioms translated
#print axioms no_six
end Revise
