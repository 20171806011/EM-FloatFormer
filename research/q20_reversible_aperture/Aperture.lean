import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

namespace Q20Aperture

def template (k i : Nat) : ℤ := if (i/k)%2=0 then 1 else -1

def hprod (offset : Nat) : List ℤ :=
  (List.range 128).map (fun i => template 4 (offset+i) * template 8 (offset+i))

set_option maxRecDepth 4096 in
theorem halfOrthogonality : (hprod 0).sum = 0 ∧ (hprod 128).sum = 0 := by decide

theorem addScaledList (l : List (ℤ × ℤ)) (d : ℤ) :
    (l.map (fun (x,y) => x+d*y)).sum =
      (l.map Prod.fst).sum + d*(l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨a,b⟩ := head
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem orthogonalEdit (l : List (ℤ × ℤ)) (d : ℤ)
    (orth : (l.map Prod.snd).sum = 0) :
    (l.map (fun (x,y) => x+d*y)).sum = (l.map Prod.fst).sum := by
  rw [addScaledList,orth,mul_zero,add_zero]

theorem pcmDifference (x : ℤ) (lo : -65535 ≤ x) (hi : x ≤ 65535) :
    ∃ a b : ℤ, -32768 ≤ a ∧ a ≤ 32767 ∧ -32768 ≤ b ∧ b ≤ 32767 ∧ a-b=x := by
  by_cases h : x ≥ 0
  · use 32767, 32767-x
    omega
  · use -32768, -32768-x
    omega

theorem everyPairSum (n : Nat) (x : ℤ)
    (lo : -65535*(n:ℤ) ≤ x) (hi : x ≤ 65535*(n:ℤ)) :
    ∃ l : List ℤ, l.length=n ∧ l.sum=x ∧ ∀ v∈l, -65535≤v ∧ v≤65535 := by
  induction n generalizing x with
  | zero =>
    refine ⟨[], rfl, ?_, by simp⟩
    simp only [Nat.cast_zero,mul_zero] at lo hi
    simpa using le_antisymm lo hi
  | succ n ih =>
    let v : ℤ := max (-65535) (min 65535 x)
    have hv1 : -65535 ≤ v := by exact le_max_left _ _
    have hv2 : v ≤ 65535 := max_le (by decide) (min_le_left _ _)
    have hx : -65535*(n:ℤ) ≤ x-v ∧ x-v ≤ 65535*(n:ℤ) := by
      have hlo0 : -65535*(n:ℤ)-65535 ≤ x := by
        rw [Nat.cast_succ] at lo
        omega
      have hhi0 : x ≤ 65535*(n:ℤ)+65535 := by
        rw [Nat.cast_succ] at hi
        omega
      dsimp [v]
      by_cases p : x≤65535
      · rw [min_eq_right p]
        by_cases q : x≤ -65535
        · rw [max_eq_left q]
          omega
        · rw [max_eq_right (by omega)]
          omega
      · rw [min_eq_left (by omega),max_eq_right (by decide : (-65535:ℤ)≤65535)]
        omega
    obtain ⟨l,hl,hs,hmem⟩ := ih (x-v) hx.1 hx.2
    refine ⟨v::l, by simp [hl], by simp [hs], ?_⟩
    intro y hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hv1,hv2⟩
    · exact hmem y hm

theorem signedWidths :
    (65535:ℤ)*32 < 2^21 ∧ (65535:ℤ)*64 < 2^22 ∧ (65535:ℤ)*128 < 2^23 ∧
    (2:ℕ)^22 < 2*(65535*64)+1 := by decide

theorem splitRecovery (s l r : ℤ) (h : l+r=s) : s-l=r := by omega

theorem zeroTotalCollision (k : ℤ) : k+(-k)=0 := by omega

theorem waitReleased (w : ℕ) : (272+4096)*w = (272+23)*w+4073*w := by ring
theorem waitMandatory (w : ℕ) : (272+4096+23)*w = (272+4096)*w+23*w := by ring

#print axioms halfOrthogonality
#print axioms addScaledList
#print axioms orthogonalEdit
#print axioms pcmDifference
#print axioms everyPairSum
#print axioms signedWidths
#print axioms splitRecovery
#print axioms zeroTotalCollision
#print axioms waitReleased
#print axioms waitMandatory

end Q20Aperture
