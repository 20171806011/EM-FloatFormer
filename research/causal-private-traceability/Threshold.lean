import PrivateCode
namespace Sealed.Rate
open Finset
noncomputable section
variable {k r W : ℕ} {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem price_identity (k : ℕ) (hr : 0<r) :
    target k r * 2^k=2*2^length k r := by
  have g := length_ge k hr
  rw [target,←pow_add,Nat.sub_add_cancel (by omega),pow_succ,mul_comm]

theorem strict_count (hk : 0<k) (hr : 0<r) :
    target k r * (length k r+(r+1)) < (r+1)*(2*2^length k r) := by
  have big : 1<2^k := lt_of_le_of_lt hk Nat.lt_two_pow_self
  have pos : 0<target k r := Nat.pow_pos (by decide)
  rw [←price_identity k hr,←Nat.add_assoc,sum_size]
  have high := Nat.mul_lt_mul_of_pos_left big pos
  calc
    _ = target k r * (r*2^k) + target k r*1 := by ring
    _ < target k r * (r*2^k) + target k r*2^k := Nat.add_lt_add_left high _
    _ = _ := by ring

theorem exact_threshold (hk : 0<k) (hr : 0<r) (δ : R) (nn : 0≤δ) :
    feasible (Index k r) δ (target k r) ↔ 2≤δ*↑(r*2^k) := by
  constructor
  · intro ok
    by_contra! small
    let _ : Nonempty (Index k r) := index_nonempty hk hr
    have c := incidence ok (r+1) nn
      (by rw [index_size,←Nat.add_assoc,Nat.add_sub_cancel,sum_size];exact small)
    rw [index_size] at c
    exact not_lt_of_ge c (strict_count hk hr)
  · exact private_upper hk hr δ

/-- At the threshold itself, the exact label count (not only the installed bits)
is necessary. No such assertion for larger failure budgets is made here. -/
theorem target_lower (hk : 0<k) (hr : 0<r) (δ : R) (nn : 0≤δ)
    (atMost : δ*↑(r*2^k)≤2) (ok : feasible (Index k r) δ W) :
    target k r≤W := by
  let _ : Nonempty (Index k r) := index_nonempty hk hr
  have c : δ*↑(Fintype.card (Index k r)+r-1)<(2:R) := by
    rw [index_size,sum_size]
    by_cases z : δ=0
    · simp [z]
    have a : 0<r*2^k := Nat.mul_pos hr (Nat.pow_pos (by decide))
    have lt : ((r*2^k-1 : ℕ):R)<↑(r*2^k) := Nat.cast_lt.mpr (by omega)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left lt (lt_of_le_of_ne nn (Ne.symm z))) atMost
  have q := incidence ok r nn c
  rw [index_size,←price_identity k hr,sum_size,
    show r*(target k r*2^k)=target k r*(r*2^k) by ring] at q
  exact Nat.le_of_mul_le_mul_right q (Nat.mul_pos hr (Nat.pow_pos (by decide)))

theorem critical (hk : 0<k) (hr : 0<r) (δ : R) (nn : 0≤δ) (edge : δ*↑(r*2^k)=2) :
    feasible (Index k r) δ (target k r) ∧
      ∀ W, feasible (Index k r) δ W → target k r≤W :=
  ⟨private_upper hk hr δ edge.ge,fun _ ok => target_lower hk hr δ nn edge.le ok⟩

theorem parity_edge (hr : 0<r) (δ : R) (nn : 0≤δ) :
    feasible (Index 1 r) δ (2^r) ↔ 1≤δ*(r:R) := by
  have t := exact_threshold (by decide : 0<1) hr δ nn
  have e : target 1 r=2^r := by simp [target,length]
  rw [e] at t
  rw [t]
  push_cast
  constructor <;> intro g <;> linarith

theorem strict_full {I : Type} [Fintype I] [Nonempty I]
    (δ : R) (low : δ*Fintype.card I<1)
    (ok : feasible I δ W) : 2*2^Fintype.card I≤W := by
  obtain ⟨U,fin,c,Ω,wt,μ,E,D,h⟩ := ok
  let a := Classical.choice ‹Nonempty I›
  have cover : covers (unrestricted I) (sign D a) (pick D) := by
    intro θ x _
    let y : World I := (θ,x)
    obtain ⟨w,e⟩ := radius h y 0 (by simpa using low)
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
    exact ⟨message (E w) y,empty_box.mpr ⟨knows_sign (h.1 w) y a,empty⟩⟩
  exact (projection_bound (id : I → I) (fun z => ⟨z,trivial,fun _ => rfl⟩)
    _ _ cover).trans c

#print axioms price_identity
#print axioms strict_count
#print axioms exact_threshold
#print axioms target_lower
#print axioms critical
#print axioms parity_edge
#print axioms strict_full
end
end Sealed.Rate
