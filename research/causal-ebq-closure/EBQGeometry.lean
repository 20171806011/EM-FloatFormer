import EBQCross
namespace EBQ

def mark (p i : Nat) := if i + 1 = p then 0 else i + 1

theorem mark_basic {i p : Nat} (hp : 3 ≤ p) (hi : i < p) :
    mark p i < p ∧ mark p i ≠ i := by unfold mark; split <;> omega

theorem different_mark {i j p : Nat} (ne : i ≠ j) :
    mark p i ≠ mark p j := by unfold mark; split <;> split <;> omega

theorem no_pair_cycle {i j p : Nat} (hp : 3 ≤ p)
    (h : mark p i = j) : mark p j ≠ i := by
  unfold mark at *; split at h <;> split <;> omega

def onSkew (p i : Nat) (x : Nat → Site) : Prop :=
  ∀ j, j < p → j ≠ i → x j = if j = mark p i then .o else .z

def point (p i : Nat) (a : Site) (j : Nat) : Site :=
  if j = i then a else if j = mark p i then .o else .z

theorem in_line (p i : Nat) (a : Site) :
    onSkew p i (point p i a) ∧ point p i a i = a := by
  exact ⟨fun j _ hj => by simp [point,hj], by simp [point]⟩

theorem necessary_crossing {p i j : Nat} (hp : 3 ≤ p) (hi : i < p)
    (ne : i ≠ j) {x : Nat → Site} (u : onSkew p i x) (v : onSkew p j x) :
    mark p i = j := by
  apply Decidable.byContradiction; intro h
  obtain ⟨hm,hn⟩ := mark_basic hp hi
  have a := u _ hm hn
  have b := v _ hm h
  rw [ite_eq_left rfl] at a
  rw [ite_eq_right (different_mark ne)] at b
  rw [a] at b; contradiction

theorem disjoint_skew {p i j : Nat} (hp : 3 ≤ p) (hi : i < p) (hj : j < p)
    (ne : i ≠ j) {x : Nat → Site} (u : onSkew p i x) (v : onSkew p j x) : False := by
  exact no_pair_cycle hp (necessary_crossing hp hi ne u v)
    (necessary_crossing hp hj (Ne.symm ne) v u)

def square (r c : Nat) := 3*r + (3-r)*c

theorem square_overlap {r c : Nat} (hr : r ≤ 3) :
    square r c + r*c = 3*(r+c) := by
  rw [square, Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr, Nat.mul_add]

theorem square_mono {r c R C : Nat} (hr : r ≤ R) (hc : c ≤ C)
    (hu : R ≤ 3) (hv : C ≤ 3) : square r c ≤ square R C := by
  have flip : ∀ a b, a ≤ 3 → b ≤ 3 → square a b = square b a := by
    intro a b ha hb
    have x := @square_overlap a b ha
    have y := @square_overlap b a hb
    rw [Nat.mul_comm b a, Nat.add_comm b a] at y
    omega
  have h₁ : square r c ≤ square r C := Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
  have h₂ : square C r ≤ square C R := Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _
  rw [flip C r hv (Nat.le_trans hr hu),flip C R hv hu] at h₂
  exact Nat.le_trans h₁ h₂

theorem two_axis_losses : square 1 1 = 5 ∧ square 3 3 = 9 := by decide

end EBQ

#print axioms EBQ.mark_basic
#print axioms EBQ.different_mark
#print axioms EBQ.no_pair_cycle
#print axioms EBQ.in_line
#print axioms EBQ.necessary_crossing
#print axioms EBQ.disjoint_skew
#print axioms EBQ.square_overlap
#print axioms EBQ.square_mono
#print axioms EBQ.two_axis_losses
