import PrivateCode
import Slice
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {δ : R}

variable {k : ℕ}

def bitTable (k r : ℕ) (u : Name k r) (i : Index k r) := bool (u.2.val i)

theorem repetition_budget (k : ℕ) (hr : 0<r) :
    census (Index k r) (Name k r) r := by
  have g := length_ge k hr
  have eq : target k r*2^k=2*2^length k r := by
    rw [target,←pow_add,Nat.sub_add_cancel (by omega),pow_succ,Nat.mul_comm]
  unfold census
  rw [index_size,target_size k hr,sum_size,←eq]
  ring

theorem repetition_static (hk : 0<k) (hr : 0<r) (edge : δ*↑(r*2^k)=2) :
    works (direct Prod.fst (upright (bitTable k r))) δ := by
  let _ : Nonempty (Toss k r) := ⟨⟨⟨0,hr⟩,0⟩⟩
  let a := Classical.choice (index_nonempty hk hr)
  exact ⟨_,inferInstance,uniform _ _,store a,code_risk a δ edge.ge⟩

theorem slice_gap (hk : 0<k) (hr : 0<r) (edge : δ*↑(r*2^k)=2) (small : δ+δ<1) :
    (∀ B, tight r Prod.fst (atBits (flipBook (bitTable k r)) B) ∧
      works (direct Prod.fst (atBits (flipBook (bitTable k r)) B)) δ) ∧
      ¬works (adapting Prod.fst (flipBook (bitTable k r))) δ := by
  let _ := index_nonempty hk hr
  have key : δ*↑(Fintype.card (Index k r)+r)=2 := by
    rw [index_size,sum_size];exact edge
  have g := static_necessary hr key (repetition_budget k hr) (repetition_static hk hr edge)
  exact ⟨fun B => ⟨all_slices g B,paid_upper hr key (all_slices g B)⟩,incompatible _ _ small⟩

theorem seven :
    Fintype.card (Index 3 1)=7 ∧ Fintype.card (Name 3 1)=32 ∧
    (∀ B, tight 1 Prod.fst (atBits (flipBook (bitTable 3 1)) B) ∧
      works (direct Prod.fst (atBits (flipBook (bitTable 3 1)) B)) ((1:R)/4)) ∧
      ¬works (adapting Prod.fst (flipBook (bitTable 3 1))) ((1:R)/4) := by
  refine ⟨?_,?_,slice_gap (by decide) (by decide) ?_ ?_⟩
  · rw [index_size];decide
  · rw [target_size _ (by decide)];decide
  · norm_num
  · norm_num

#print axioms repetition_budget
#print axioms repetition_static
#print axioms slice_gap
#print axioms seven
end
end Sealed.Rate.Face
