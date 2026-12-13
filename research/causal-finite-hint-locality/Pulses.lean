import TightSignal
namespace Reveal
open Finset
variable {O : Type} {N R b i t : ℕ}
variable {tag : Bool → O} {S : Book (Fin N)}
open scoped Classical

/-- One common tape rule for every restriction of the same unit book.
Only two symbols are needed. Row labels are sent low digit first. -/
noncomputable def rowIndex (N : ℕ) : Truth (Fin N) → ℕ :=
  Function.extend unitWord Fin.val (fun _ => 0)

theorem row_index (x : Fin N) : rowIndex N (unitWord x)=x.val :=
  units_inj.extend_apply _ _ _

theorem index_bound (sub : S⊆spokes (Fin N)) {w : Truth (Fin N)} (m : w∈S) :
    rowIndex N w<N := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sub m)
  rw [row_index]
  exact j.isLt

theorem index_unique (sub : S⊆spokes (Fin N)) {u v : Truth (Fin N)}
    (m : u∈S) (n : v∈S) (eq : rowIndex N u=rowIndex N v) : u=v := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp (sub m)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (sub n)
  rw [row_index,row_index] at eq
  exact congrArg unitWord (Fin.ext eq)

noncomputable def pulse (tag : Bool → O) (S : Book (Fin N)) : Process S (Actual S) O where
  goal := Subtype.val
  signal x t := if t<N then tag false
      else tag (decide (rowIndex N x.val/2^(t-N)%2=1))
  inside x := x.property
  full w h := ⟨⟨w,h⟩,rfl⟩

theorem pulse_blank (x y : Actual S) : same (pulse tag S) N x y := by
  intro t h
  simp [pulse,h]

theorem digit_agrees (inj : Function.Injective tag) {x y : Actual S}
    (eq : same (pulse tag S) t x y) (seen : N+i≤t) :
    rowIndex N x.val%2^i=rowIndex N y.val%2^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have d := eq (N+j) (by omega)
    simp only [pulse,show ¬N+j<N by omega,ite_false,Nat.add_sub_cancel_left] at d
    have a : rowIndex N x.val/2^j%2=1 ↔ rowIndex N y.val/2^j%2=1 := by simpa using inj d
    have e : rowIndex N x.val/2^j%2=rowIndex N y.val/2^j%2 := by omega
    rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=rowIndex N y.val),e,ih (by omega)]

theorem pulse_unique (inj : Function.Injective tag) (sub : S⊆spokes (Fin N))
    (room : N≤2^R) {x y : Actual S} (eq : same (pulse tag S) t x y)
    (seen : N+R≤t) : x=y := by
  have agree := digit_agrees inj eq seen
  rw [Nat.mod_eq_of_lt ((index_bound sub x.property).trans_le room),
      Nat.mod_eq_of_lt ((index_bound sub y.property).trans_le room)] at agree
  exact Subtype.ext (index_unique sub x.property y.property agree)

theorem binary_capacity (batch : 2≤b) (many : 2*b+1≤R) : b*R+1≤2^R := by
  have sq := power_grows (i:=R) (by decide : 2≤2) (by omega)
  have lo := Nat.mul_lt_mul_of_pos_right (show b<R by omega) (show 0<R by omega)
  omega

theorem residue_room (batch : 2≤b) (long : 3≤R) (pos : 1≤i) (lt : i<R) :
    b*R+1≤b*(R-i)*2^i := by
  have aux : R+1≤(R-i)*2^i := by
    induction i,pos using Nat.le_induction with
    | base => rw [pow_one];omega
    | succ i _ ih =>
      have start := ih (by omega)
      have e := Nat.mul_le_mul_right (2^i) (show R-i≤(R-(i+1))*2 by omega)
      rw [pow_succ,mul_comm (2^i) 2,←mul_assoc]
      exact start.trans e
  have factor := Nat.mul_le_mul_left b aux
  rw [←Nat.mul_assoc,Nat.mul_succ] at factor
  omega

theorem cell_cases {Y α : Type} {B : Book α} {P : Process B Y O}
    {x : Y} {w : Truth α} {i : ℕ} (a : w∈cell P x i) :
    w∈B ∧ ∃ y, same P i x y ∧ P.goal y=w := mem_filter.mp a

theorem pulse_size (inj : Function.Injective tag) (sub : S⊆spokes (Fin N))
    (x : Actual S) (room : N≤b*(R-i)*2^i) :
    (cell (pulse tag S) x (N+i)).card≤b*(R-i) := by
  let A := cell (pulse tag S) x (N+i)
  have below : A⊆S := fun _ m => (cell_cases m).1
  have rem (w : Truth (Fin N)) (m : w∈A) : rowIndex N x.val%2^i=rowIndex N w%2^i := by
    obtain ⟨y,s,rfl⟩ := (cell_cases m).2
    exact digit_agrees inj s (le_refl _)
  let g := fun w => rowIndex N w/2^i
  have maps : Set.MapsTo g (↑A : Set _) ↑(range (b*(R-i))) := by
    intro w m
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (show 0<2^i from Nat.pow_pos (by decide))).mpr
      ((index_bound sub (below m)).trans_le room))
  have unique : Set.InjOn g (↑A : Set _) := by
    intro u m v n e
    apply index_unique sub (below m) (below n)
    have a := Nat.mod_add_div (rowIndex N u) (2^i)
    have c := Nat.mod_add_div (rowIndex N v) (2^i)
    unfold g at e
    rw [←rem u m,e] at a
    rw [←rem v n] at c
    exact a.symm.trans c
  simpa using card_le_card_of_injOn g maps unique

#print axioms row_index
#print axioms index_bound
#print axioms index_unique
#print axioms pulse_blank
#print axioms digit_agrees
#print axioms pulse_unique
#print axioms binary_capacity
#print axioms residue_room
#print axioms cell_cases
#print axioms pulse_size
end Reveal
