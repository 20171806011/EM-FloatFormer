import Incidence
import Weighted
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {P : Finset A} {N : Finset B} {Y : Family A B} {s h i t M : ℕ}

/-- For any subfamily, its fraction of the ith input layer cannot
exceed its fraction of the tth available receipt layer when t ≤ i. -/
theorem expansion (sub : Y⊆layer P N s) (ok : t≤h) (down : t≤i) :
    (bands Y i).card*P.card.choose t≤demand P.card N.card s i*(pieces (shadow Y h) t).card := by
  by_cases live : i≤s
  · rw [demand,ite_eq_left live]
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos down)
    calc
      _ = ((bands Y i).card*i.choose t)*P.card.choose t := by ac_rfl
      _ ≤ ((pieces (shadow Y h) t).card*((P.card-t).choose (i-t)*
          N.card.choose (s-i)))*P.card.choose t :=
        Nat.mul_le_mul_right _ (flags sub ok i)
      _ = (P.card.choose t*(P.card-t).choose (i-t))*
          N.card.choose (s-i)*(pieces (shadow Y h) t).card := by ac_rfl
      _ = _ := by rw [←Nat.choose_mul down];ac_rfl
  have e := band_le sub i
  rw [demand,ite_eq_right live] at e
  rw [Nat.eq_zero_of_le_zero e,Nat.zero_mul]
  exact Nat.zero_le _

def Cuts (p n s h M : ℕ) := Prefix (range (p+1)) (demand p n s) (slots p h M)

theorem sufficient (cuts : Cuts P.card N.card s h M) : Hall (layer P N s) h M := by
  intro Y sub
  let x := fun t => M*(pieces (shadow Y h) t).card
  let y := fun i => (bands Y i).card
  have z : ∀ i∈range (P.card+1),∀ t∈range (P.card+1),t≤i →
      y i*slots P.card h M t≤demand P.card N.card s i*x t := by
    intro i _ t _ down
    rw [slots]
    split
    · rename_i ok
      unfold x y
      rw [Nat.mul_left_comm _ M,Nat.mul_left_comm (demand _ _ _ _) M]
      exact Nat.mul_le_mul_left _ (expansion sub ok down)
    simp
  have g := weighted cuts (fun i _ => band_le sub i) z
  change (∑ i∈range (P.card+1),(bands Y i).card)≤
      (∑ t∈range (P.card+1),M*(pieces (shadow Y h) t).card) at g
  rwa [sum_bands sub,←dist_left,sum_pieces (shadow_sub sub h)] at g

#print axioms expansion
#print axioms sufficient
end Rescan
