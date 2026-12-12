import CarryPanels

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M T : Type} [Fintype I] [LinearOrder I] [Fintype M]
variable {ε : ℝ} {q : Law I} {c : I → ℝ} {S : Finset I}

def outside (S : Finset I) (i : I) : ℝ := if i ∈ S then 0 else 1

def Heavy (q : Law I) (S : Finset I) (ε : ℝ) :=
  (∀ i ∈ S, ε < q.p i) ∧ value q (outside S) ≤ ε

theorem make_heavy (a : 0 < ε) (b : (S.card:ℝ)*ε < 1)
    (s : S.Nonempty) : ∃ q : Law I, (∀ x, 0 < q.p x) ∧ Heavy q S ε := by
  obtain ⟨i,u⟩ := s
  let _ : Nonempty I := ⟨i⟩
  have n : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  let α := min ε ((1-S.card*ε)/2)
  have small : α ≤ ε := min_le_left _ _
  have d : 0 < 1 - S.card*ε - α := by
    have r : α ≤ (1-S.card*ε)/2 := min_le_right _ _
    linarith
  have pos : 0 < α := lt_min a (by linarith)
  have tiny : 0 < α / Fintype.card I := div_pos pos n
  let q : Law I := {
    p x := α/Fintype.card I + (if x ∈ S then ε else 0) +
      (if x = i then 1 - S.card*ε - α else 0)
    nn _ := by split <;> split <;> linarith
    total := by
      have w : (univ.filter fun x => x ∈ S) = S := by ext; simp
      rw [sum_add_distrib,sum_add_distrib,← sum_filter,w]
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ n.ne',
        sum_ite_eq',mem_univ,ite_true]
      ring }
  refine ⟨q,?_,?_,?_⟩
  · intro x
    simp only [q]
    split <;> split <;> linarith
  · intro x v
    simp only [q,v,ite_true]
    split <;> linarith
  · have w : ∑ _x : I, α/(Fintype.card I:ℝ) = α := by
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ n.ne']
    apply le_trans _ (w.le.trans small)
    apply sum_le_sum
    intro x _
    by_cases r : x ∈ S
    · simpa [outside,r] using tiny.le
    · have t : x ≠ i := fun e => r (e.symm ▸ u)
      simp [outside,r,t,q]

theorem heavy_named (o : StrictMono c)
    {F : Channel I M} {G : Channel M I} {h : M → I}
    (ends : ∀ x m, 0 < (F x).p m → x ≤ h m ∧ 0 < (F (h m)).p m)
    (s : Safe c 0 F G) (v : tv (⟨outputLaw q F G,q⟩ : Pair I) ≤ ε)
    {i : I} (p : ε < q.p i) : ∃ m, h m = i := by
  let r := outputLaw q F G
  have w := (reward_le (⟨r,q⟩ : Pair I) 1 1 (high i) (high_range i)).trans v
  change 1*value r (high i) - 1*value q (high i) ≤ ε at w
  rw [high_value,high_value,cdf_add q] at w
  have u : before q i < cdf r i := by linarith
  obtain ⟨x,d,y,e,t⟩ := last_sender q (follow F G) i ((before_nn _ _).trans_lt u)
  obtain ⟨m,l,z⟩ := (mix_pos _ _ _).mp t
  have g := ends x m l
  have k : h m ≤ y := o.le_iff_le.mp (by simpa using s _ _ _ g.2 z)
  exact ⟨m,le_antisymm (k.trans e) (le_of_not_gt fun a =>
    u.not_ge (d.trans (cdf_before q (lt_of_le_of_lt g.1 a))))⟩

theorem collapse_tv (g : Heavy q S ε) (f : I → M) (d : M → I)
    (h : ∀ i ∈ S, d (f i) = i) :
    tv (⟨outputLaw q (pureLaw ∘ f) (pureLaw ∘ d),q⟩ : Pair I) ≤ ε := by
  let A : Pair I := ⟨outputLaw q (pureLaw ∘ f) (pureLaw ∘ d),q⟩
  let z := reject A 1 1
  change tail A 1 1 ≤ ε
  rw [← reward_eq,one_mul,one_mul]
  change value (mix q (follow (pureLaw ∘ f) (pureLaw ∘ d))) z - value q z ≤ ε
  rw [mix_test,← val_sub]
  apply le_trans _ g.2
  apply val_mono
  intro i
  simp only [follow,Function.comp_apply,pure_mix,pure_test]
  by_cases a : i ∈ S
  · simp [h i a,outside,a]
  · simp only [outside,a,ite_false]
    exact (sub_le_self _ (reject_range A 1 1 i).1).trans (reject_range A 1 1 (d (f i))).2

end Carry

#print axioms Carry.make_heavy
#print axioms Carry.heavy_named
#print axioms Carry.collapse_tv
