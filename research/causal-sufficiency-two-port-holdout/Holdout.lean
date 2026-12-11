import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LateReadHoldout

def dist1 (a b : Fin 4) : Prop := (a.val ^^^ b.val) ≠ 3
instance (a b : Fin 4) : Decidable (dist1 a b) := inferInstanceAs (Decidable (_ ≠ _))

def V (a b : Fin 3) : Fin 4 :=
  (![![0,1,2],![1,3,0],![2,0,3]] : Fin 3 → Fin 3 → Fin 4) a b
def mid (a : Fin 3) : Fin 4 := ![0,1,2] a

theorem loading : ∀ a, dist1 0 (mid a) := by decide
theorem allowed : ∀ a b, dist1 (mid a) (V a b) := by decide
theorem valid_rows : ∀ a b c, V a b = V a c → b = c := by decide
theorem valid_cols : ∀ a b c, V b a = V c a → b = c := by decide
theorem no_spare_terminal : ∀ s : Fin 4, ∃ a b, V a b = s := by decide

theorem cross_conflict {X Y S : Type} {f : X → S} {g : S → Y → S}
    (decodeX : S → Y → X)
    (ok : ∀ x y, decodeX (g (f x) y) y = x) (y₀ : Y) :
    Function.Injective f := by
  intro a b h
  have h1 := ok a y₀
  have h2 := ok b y₀
  rw [h] at h1
  exact h1.symm.trans h2

theorem row_inj {X Y S : Type} {f : X → S} {g : S → Y → S}
    (decodeY : S → X → Y)
    (ok : ∀ x y, decodeY (g (f x) y) x = y) (a : X) :
    Function.Injective (g (f a)) := by
  intro b c h
  have hb := ok a b
  have hc := ok a c
  rw [h] at hb
  exact hb.symm.trans hc

-- The complement of the center is the only forbidden codeword in Q₂.
def opp (a : Fin 4) : Fin 4 := ⟨3-a.val, by omega⟩

theorem opp_inj : ∀ a b, opp a = opp b → a = b := by decide
theorem legal_iff_not_opp : ∀ a b, dist1 a b ↔ b ≠ opp a := by decide

theorem exhaust_neighborhood :
    ∀ a u v w t : Fin 4,
      (u ≠ v ∧ u ≠ w ∧ v ≠ w) →
      (dist1 a u ∧ dist1 a v ∧ dist1 a w) →
      dist1 a t → (t = u ∨ t = v ∨ t = w) := by decide

theorem every_terminal {f : Fin 3 → Fin 4} {g : Fin 4 → Fin 3 → Fin 4}
    (hf : Function.Injective f)
    (hg : ∀ a, Function.Injective (g (f a)))
    (hlegal : ∀ a b, dist1 (f a) (g (f a) b)) :
    ∀ t, ∃ a b, g (f a) b = t := by
  intro t
  have aux (a : Fin 3) (h : dist1 (f a) t) : ∃ b, g (f a) b = t := by
    rcases exhaust_neighborhood (f a) (g (f a) 0) (g (f a) 1) (g (f a) 2) t
      ⟨fun e => (by decide : (0:Fin 3) ≠ 1) (hg a e),
       fun e => (by decide : (0:Fin 3) ≠ 2) (hg a e),
       fun e => (by decide : (1:Fin 3) ≠ 2) (hg a e)⟩
      ⟨hlegal a 0,hlegal a 1,hlegal a 2⟩ h with h0 | h1 | h2
    · exact ⟨0,h0.symm⟩
    · exact ⟨1,h1.symm⟩
    · exact ⟨2,h2.symm⟩
  by_cases h : dist1 (f 0) t
  · obtain ⟨b,hb⟩ := aux 0 h
    exact ⟨0,b,hb⟩
  · have h0 := Classical.not_not.mp (fun hne => h ((legal_iff_not_opp ..).mpr hne))
    have h1 : t ≠ opp (f 1) := by
      intro h'
      exact (by decide : (0:Fin 3) ≠ 1) (hf (opp_inj _ _ (h0.symm.trans h')))
    obtain ⟨b,hb⟩ := aux 1 ((legal_iff_not_opp ..).mpr h1)
    exact ⟨1,b,hb⟩

theorem band_identification {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {x y z : R} (e₁ : |x-z| ≤ 1/16) (e₂ : |y-z| ≤ 1/16)
    (sep : 1/8 < |x-y|) : False := by
  have h := abs_add_le (x-z) (z-y)
  have he : |z-y| ≤ 1/16 := by rwa [abs_sub_comm]
  have h' : x - z + (z-y) = x-y := by ring
  rw [h'] at h
  linarith

theorem saturate {A S : Type} [Fintype A] [DecidableEq S]
    (r : A → S) (n : Finset S)
    (hi : Function.Injective r) (hr : ∀ a, r a ∈ n)
    (hn : n.card = Fintype.card A) :
    Finset.univ.image r = n := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    exact hr a
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, hn]

theorem two_stage_saturates {A S : Type} [Fintype A] [DecidableEq S]
    (f : A → S) (g : S → A → S)
    (n : S → Finset S) (start : S)
    (hcard : ∀ x, (n x).card = Fintype.card A)
    (hf : Function.Injective f) (hg : ∀ x, Function.Injective (g (f x)))
    (hload : ∀ x, f x ∈ n start) (hnext : ∀ x y, g (f x) y ∈ n (f x)) :
    ∀ t, (∃ x ∈ n start, t ∈ n x) ↔ ∃ a b, g (f a) b = t := by
  intro t
  constructor
  · rintro ⟨x,hx,ht⟩
    rw [← saturate f (n start) hf hload (hcard start)] at hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    rw [← saturate (g (f a)) (n (f a)) (hg a) (hnext a) (hcard (f a))] at ht
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp ht
    exact ⟨a,b,hb⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨f a,hload a,hnext a b⟩

theorem additive_rows {G : Type} [AddGroup G] (a : G) :
    Function.Injective (fun b : G => a+b) :=
  fun _ _ h => add_left_cancel h

theorem additive_cols {G : Type} [AddGroup G] (b : G) :
    Function.Injective (fun a : G => a+b) :=
  fun _ _ h => add_right_cancel h

theorem additive_reach {G : Type} [AddGroup G] (a b : G) :
    (a+b)-a = a+b+(-a) ∧ -a+(a+b) = b := by
  constructor
  · exact sub_eq_add_neg _ _
  · rw [← add_assoc, neg_add_cancel, zero_add]

#print axioms loading
#print axioms allowed
#print axioms valid_rows
#print axioms valid_cols
#print axioms no_spare_terminal
#print axioms cross_conflict
#print axioms row_inj
#print axioms opp_inj
#print axioms legal_iff_not_opp
#print axioms exhaust_neighborhood
#print axioms every_terminal
#print axioms band_identification
#print axioms saturate
#print axioms two_stage_saturates
#print axioms additive_rows
#print axioms additive_cols
#print axioms additive_reach
end LateReadHoldout
