import Relax
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Book J} {b T P : ℕ}
open scoped Classical

abbrev Trace (S : Book J) := {w // w ∈ S}

/-- P identical observations; the next symbol identifies the whole word.
As elsewhere, parameter t of signal denotes the (t+1)st receipt. -/
def flash (S : Book J) (P : ℕ) : Process S (Trace S) (Truth J) where
  goal := Subtype.val
  signal x t := if t<P then fun _ => true else x.val
  inside x := x.property
  full w h := ⟨⟨w,h⟩,rfl⟩

omit [Fintype J] [DecidableEq J] in
theorem before_flash (u v : Trace S) {t : ℕ} (le : t≤P) :
    same (flash S P) t u v := fun _ h => by simp [flash,h.trans_le le]

omit [Fintype J] [DecidableEq J] in
theorem after_flash {u v : Trace S} {t : ℕ} (time : P<t)
    (s : same (flash S P) t u v) : u=v := by
  apply Subtype.ext
  simpa [flash] using s P time

theorem flash_lower (live : S.Nonempty) {q}
    (ok : EndB (flash S P) b T q) : radius S≤b*(T-P) := by
  obtain ⟨w,m⟩ := live
  let u : Trace S := ⟨w,m⟩
  apply optimal (Q:=q u (min T P))
  intro z hit
  let v : Trace S := ⟨z,hit⟩
  have g := travel ok v (min_le_left T P)
  rw [ok.causal _ _ _ (before_flash u v (min_le_right T P))]
  rw [show T-min T P=T-P by omega] at g
  exact g

omit [Fintype J] [DecidableEq J] in
theorem realizes {X O : Type} {A : Process S X O} {t : ℕ} {x : X} {w : Truth J}
    (h : w∈cell A x t) : ∃ y, same A t x y ∧ A.goal y=w := (mem_filter.mp h).2

theorem flash_safe (pos : 0<b) (enough : Fintype.card J≤b*(T-P)) :
    Secure (flash S P) b T := by
  apply achieves pos
  refine ⟨enough.trans (Nat.mul_le_mul_left b (Nat.sub_le _ _)),?_⟩
  intro u t _
  by_cases e : t≤P
  · exact (Nat.sub_le _ _).trans (enough.trans (Nat.mul_le_mul_left b (Nat.sub_le_sub_left e _)))
  have single : Fits (cell (flash S P) u t) (ideal u.val) 0 := by
    intro w hit
    obtain ⟨v,s,rfl⟩ := realizes hit
    have eq := after_flash (by omega) s
    subst v
    exact (self_dist _).le
  rw [zero_center ⟨_,member _ _ _⟩ single]
  exact Nat.zero_le _

omit [DecidableEq J] in
theorem flash_soft_lower (live : S.Nonempty) {q : Trace S → ℕ → J → K}
    (ok : SoftEnd (flash S P) b T q) :
    ∃ x : J → K, softFits S x ((b*(T-P) : ℕ) : K) := by
  obtain ⟨w,m⟩ := live
  let u : Trace S := ⟨w,m⟩
  refine ⟨q u (min T P),ok.within u _ (min_le_left _ _),?_⟩
  intro z hit
  let v : Trace S := ⟨z,hit⟩
  have g := soft_travel ok v _ (min_le_left T P)
  rw [ok.causal _ _ _ (before_flash u v (min_le_right T P))]
  rw [show T-min T P=T-P by omega] at g
  exact g

#print axioms before_flash
#print axioms after_flash
#print axioms flash_lower
#print axioms realizes
#print axioms flash_safe
#print axioms flash_soft_lower
end Reveal
