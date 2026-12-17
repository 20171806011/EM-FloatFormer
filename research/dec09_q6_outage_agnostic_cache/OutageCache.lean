import Std

namespace OutageCache

abbrev Word (p : Nat) := Fin p → Bool

def zero {p : Nat} : Word p := fun _ => false

def mix {p : Nat} (base m v : Word p) (t a : Bool) : Word p :=
  fun i => Bool.xor (base i) (Bool.xor (t && m i) (a && v i))

theorem change_first_mask :
    ∀ (b l v a t u : Bool), t≠u →
      Bool.xor b (Bool.xor (t && l) (a && v)) =
      Bool.xor b (Bool.xor (u && l) (a && v)) → l=false := by decide

theorem change_second_mask :
    ∀ (b l v t a z : Bool), a≠z →
      Bool.xor b (Bool.xor (t && l) (a && v)) =
      Bool.xor b (Bool.xor (t && l) (z && v)) → v=false := by decide

theorem change_both_masks :
    ∀ (b l v t u a z : Bool), t≠u → a≠z →
      Bool.xor b (Bool.xor (t && l) (a && v)) =
      Bool.xor b (Bool.xor (u && l) (z && v)) → l=v := by decide

theorem recover_with_fixed_root {p : Nat} (base m v : Word p)
    (h : m≠zero) (t u a : Bool) (same : mix base m v t a=mix base m v u a) :
    t=u := by
  by_cases hh : t=u
  · exact hh
  · exfalso
    apply h
    funext i
    exact change_first_mask (base i) (m i) (v i) a t u hh (congrFun same i)

theorem other_component_known_mask {p : Nat} (base v : Word p)
    (h : v≠zero) (t u a z k : Bool) (same : mix base zero v t a=mix base zero v u z)
    (read : Bool.xor (Bool.xor t a) k = Bool.xor (Bool.xor u z) k) :
    t=u ∧ a=z := by
  have az : a=z := by
    by_cases hh : a=z
    · exact hh
    · exfalso
      apply h
      funext i
      have r : mix base zero v t a i = mix base zero v t z i := by
        simpa only [mix,zero,Bool.and_false] using congrFun same i
      exact change_second_mask (base i) false (v i) t a z hh r
  subst z
  have tu : t=u := by cases t <;> cases u <;> cases a <;> cases k <;> simp_all
  exact ⟨tu,rfl⟩

theorem independent_masks_need_no_anchor {p : Nat} (base m v : Word p)
    (h₁ : m≠zero) (h₂ : v≠zero) (h₃ : m≠v)
    (t u a z : Bool) (same : mix base m v t a=mix base m v u z) :
    t=u ∧ a=z := by
  by_cases ht : t=u
  · subst u
    refine ⟨rfl,?_⟩
    by_cases ha : a=z
    · exact ha
    · exfalso
      apply h₂
      funext i
      exact change_second_mask (base i) (m i) (v i) t a z ha (congrFun same i)
  · by_cases ha : a=z
    · subst z
      exact False.elim (ht (recover_with_fixed_root base m v h₁ t u a same))
    · exfalso
      apply h₃
      funext i
      exact change_both_masks (base i) (m i) (v i) t u a z ht ha (congrFun same i)

theorem same_label_sites_root_and_other {p : Nat} (base v : Word p)
    (h : v≠zero) (t u a : Bool) (same : mix base v v t a=mix base v v u a) :
    t=u := recover_with_fixed_root base v v h t u a same

theorem triangle_any_pair_shares_one_bridge :
    ∀ (a b c x y z : Bool),
      Bool.xor a b=Bool.xor x y ∨ Bool.xor b c=Bool.xor y z ∨
      Bool.xor c a=Bool.xor z x := by decide

theorem gauge_flip_invisibility :
    ∀ (a b : Bool), Bool.xor (!a) (!b)=Bool.xor a b := by decide

theorem even_missing_pair_claim :
    ∀ (a b c d : Bool), Bool.xor a b=Bool.xor c d →
      (a=c ∧ b=d) ∨ (a= !c ∧ b= !d) := by decide

theorem one_binary_read_collides :
    ∀ (a b c d : Bool), a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by decide

theorem crossing_one_outage_changes_other_node :
    ∀ (a t k : Bool), Bool.xor (Bool.xor (!t) a) k =
      !(Bool.xor (Bool.xor t a) k) := by decide

#print axioms change_first_mask
#print axioms change_second_mask
#print axioms change_both_masks
#print axioms recover_with_fixed_root
#print axioms other_component_known_mask
#print axioms independent_masks_need_no_anchor
#print axioms same_label_sites_root_and_other
#print axioms triangle_any_pair_shares_one_bridge
#print axioms gauge_flip_invisibility
#print axioms even_missing_pair_claim
#print axioms one_binary_read_collides
#print axioms crossing_one_outage_changes_other_node

end OutageCache
