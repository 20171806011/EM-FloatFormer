import CellBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
open Finset
noncomputable section
namespace Cal
open scoped Classical

abbrev Cube (m : ℕ) := Word (Fin m)
variable {m : ℕ}

def plus (x y : Cube m) : Cube m := fun k => x k ^^ y k
def stepMask (j : ℕ) : Cube m := fun i => decide (i.val < j)

theorem cancel (x y : Cube m) : plus (plus x y) y = x := by
  funext i
  simp [plus]

theorem median_two (c : Cube m) (i j k : Fin m) (hij : i ≤ j) (hjk : j ≤ k) :
    ∃ (v : Bool → Fin m) (D : Pair → Triple), ∀ n : ℕ,
      let x := plus c (stepMask n)
      D (x j, x (v (x j))) = triple i j k x := by
  let v := fun b => if b ^^ c j then k else i
  let D := fun r : Pair =>
    if r.1 ^^ c j then ((!(c i),r.1),r.2) else ((r.2,r.1),c k)
  refine ⟨v,D,?_⟩
  intro n
  by_cases hj : j.val < n
  · have hi : i.val < n := by omega
    cases hc : c j <;> simp [v,D,triple,paired,plus,stepMask,hc,hj,hi]
  · have hk : ¬ k.val < n := by omega
    cases hc : c j <;> simp [v,D,triple,paired,plus,stepMask,hc,hj,hk]

variable {H : Type} [AddCommGroup H]

structure Labels (m : ℕ) (H : Type) [AddCommGroup H] where
  f : ℕ → H
  zero : f 0 = 0
  order2 : ∀ a : H, a + a = 0
  enum : Function.Bijective (fun j : Fin (m+1) => f j.val)

namespace Labels
variable (p : Labels m H)

def syn (x : Cube m) : H :=
  ∑ i : Fin m, if x i then p.f (i.val + 1) - p.f i.val else 0

theorem syn_plus (x y : Cube m) : p.syn (plus x y) = p.syn x + p.syn y := by
  unfold syn
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [plus,hx,hy,p.order2]

theorem syn_step (j : Fin (m+1)) : p.syn (stepMask j.val) = p.f j.val := by
  change (∑ i : Fin m, if decide (i.val < j.val) then p.f (i.val+1)-p.f i.val else 0) = _
  simp only [decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val then p.f (i+1)-p.f i else 0)]
  rw [← sum_filter]
  have sub : (range m).filter (fun i => i < j.val) = range j.val := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [sub,sum_range_sub,p.zero,sub_zero]

def pos (x : Cube m) : Fin (m+1) := Classical.choose (p.enum.2 (p.syn x))

theorem pos_syn (x : Cube m) : p.f (p.pos x).val = p.syn x :=
  Classical.choose_spec (p.enum.2 (p.syn x))

abbrev Base := {c : Cube m // p.syn c = 0}

def norm (x : Cube m) : p.Base :=
  ⟨plus x (stepMask (p.pos x).val),by rw [p.syn_plus,p.syn_step,p.pos_syn,p.order2]⟩

theorem pos_chain (c : p.Base) (j : Fin (m+1)) :
    p.pos (plus c.val (stepMask j.val)) = j := by
  apply p.enum.1
  change p.f (p.pos (plus c.val (stepMask j.val))).val = p.f j.val
  rw [p.pos_syn,p.syn_plus,c.property,p.syn_step,zero_add]

theorem norm_chain (c : p.Base) (j : Fin (m+1)) :
    p.norm (plus c.val (stepMask j.val)) = c := by
  apply Subtype.ext
  change plus _ (stepMask (p.pos _).val) = c.val
  rw [p.pos_chain,cancel]

def tile : Cube m ≃ p.Base × Fin (m+1) where
  toFun x := (p.norm x,p.pos x)
  invFun u := plus u.1.val (stepMask u.2.val)
  left_inv x := cancel x _
  right_inv _ := Prod.ext (p.norm_chain _ _) (p.pos_chain _ _)

instance baseFintype : Fintype p.Base := inferInstanceAs (Fintype {c : Cube m // p.syn c = 0})

theorem tile_count : Fintype.card p.Base * (m+1) = 2^m := by
  have h := Fintype.card_congr p.tile
  simp only [Cube,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] at h
  exact h.symm

/-- Fixing the high syndrome leaves the two adjacent endpoints of one edge. -/
theorem skip_slot (i : Fin m) (x y : Cube m)
    (near : p.pos x = i.castSucc ∨ p.pos x = i.succ)
    (agree : ∀ j, j ≠ i → y j = x j) : p.norm x = p.norm y := by
  by_cases h : y i = x i
  · have he : y = x := funext fun j => by
      by_cases hj : j = i
      · rwa [hj]
      · exact agree j hj
    rw [he]
  let c := p.norm x
  have swap (j k : Fin (m+1)) (hj : p.pos x = j)
      (hd : (j.val = i.val ∧ k.val = i.val + 1) ∨
           (j.val = i.val + 1 ∧ k.val = i.val)) :
      plus c.val (stepMask k.val) = y := by
    funext t
    change ((x t ^^ decide (t.val < (p.pos x).val)) ^^ decide (t.val < k.val)) = y t
    rw [hj]
    by_cases hh : t = i
    · subst t
      rcases hd with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] <;>
        cases a : x i <;> cases b : y i <;> simp_all
    · have eq : (t.val < j.val) ↔ (t.val < k.val) := by omega
      simp [agree t hh,eq]
  rcases near with hj | hj
  · have he := p.norm_chain c i.succ
    rw [swap i.castSucc i.succ hj (Or.inl ⟨rfl,rfl⟩)] at he
    exact he.symm
  · have he := p.norm_chain c i.castSucc
    rw [swap i.succ i.castSucc hj (Or.inr ⟨rfl,rfl⟩)] at he
    exact he.symm



/-- Zero-based indexing: first read odd indices, the even-numbered physical slots. -/
theorem high_position {J : Type} [AddCommGroup J] (P : H →+ J)
    (paired : ∀ i j : Fin (m+1),
      P (p.f i.val) = P (p.f j.val) ↔ i.val / 2 = j.val / 2)
    (x y : Cube m) (agree : ∀ i, i.val % 2 = 1 → x i = y i) :
    (p.pos x).val / 2 = (p.pos y).val / 2 := by
  rw [← paired,p.pos_syn,p.pos_syn,syn,syn,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val % 2 = 1
  · rw [agree i hi]
  have he : P (p.f (i.val+1)) = P (p.f i.val) :=
    (paired i.succ i.castSucc).mpr (by simp; omega)
  cases hx : x i <;> cases hy : y i <;> simp [map_sub,he]

theorem choose_skip {J : Type} [AddCommGroup J] (P : H →+ J)
    (paired : ∀ i j : Fin (m+1),
      P (p.f i.val) = P (p.f j.val) ↔ i.val / 2 = j.val / 2)
    (odd : m % 2 = 1) (x partialWord : Cube m)
    (h : ∀ i, i.val % 2 = 1 → x i = partialWord i) :
    ∃ i : Fin m, i.val = 2 * ((p.pos partialWord).val / 2) ∧
      ∀ y : Cube m, (∀ j, j ≠ i → y j = x j) → p.norm x = p.norm y := by
  have hp := p.high_position P paired x partialWord h
  let i : Fin m := ⟨2 * ((p.pos partialWord).val / 2),by omega⟩
  refine ⟨i,rfl,?_⟩
  intro y he
  apply p.skip_slot i x y _ he
  by_cases hj : (p.pos x).val % 2 = 0
  · left; apply Fin.ext; simp [i]; omega
  · right; apply Fin.ext; simp [i]; omega

end Labels
end Cal

#print axioms Cal.cancel
#print axioms Cal.median_two
#print axioms Cal.Labels.syn_plus
#print axioms Cal.Labels.syn_step
#print axioms Cal.Labels.pos_syn
#print axioms Cal.Labels.pos_chain
#print axioms Cal.Labels.norm_chain
#print axioms Cal.Labels.tile_count
#print axioms Cal.Labels.skip_slot
#print axioms Cal.Labels.high_position
#print axioms Cal.Labels.choose_skip
