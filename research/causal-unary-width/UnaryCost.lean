import Realize
namespace OrbitU
open Rolling Bridge Rotor

variable {b t p n : Nat} {α : Type} {x : Nat → α}

theorem physical_sufficient (h : Canonical x t p) (cap : t+torsion p≤2^b) :
    OneWrite 1 (demand x) b := by
  obtain ⟨a,e,_⟩ := adjusted_len h.pos
  obtain ⟨_,u⟩ := place a e cap
  exact implement u a (adjusted h)

theorem ordinary_iff (h : Canonical x t p) :
    Ordinary 1 (demand x) b ↔ t+p≤2^b :=
  ⟨ord_necessary h,ord_sufficient h.pos h.runs⟩

theorem physical_iff (h : Canonical x t p) :
    OneWrite 1 (demand x) b ↔ t+torsion p≤2^b :=
  ⟨physical_necessary h,physical_sufficient h⟩

theorem unary_finite (x : Nat → α) : (∃ b, OneWrite 1 (demand x) b) ↔
    ∃ t p, 0<p ∧ Repeats x t p := by
  constructor
  · rintro ⟨_,q⟩
    obtain ⟨t,p,h⟩ := necessity_finite (ordinary_lower q)
    exact ⟨t,p,h.pos,h.runs⟩
  · intro h
    obtain ⟨t,p,u⟩ := canonical_exists h
    exact ⟨t+torsion p,physical_sufficient u (Nat.le_of_lt Nat.lt_two_pow_self)⟩

def bits (n : Nat) := if n≤1 then 0 else (n-1).log2+1

theorem bits_fit (n b : Nat) : bits n≤b ↔ n≤2^b := by
  unfold bits
  split
  · have := Nat.two_pow_pos b
    omega
  · rw [Nat.succ_le_iff,Nat.log2_lt (by omega)]
    omega

theorem capacity_best {G : Nat → Prop} (h : ∀ b, G b ↔ n≤2^b) : Best G (bits n) :=
  ⟨(h _).mpr ((bits_fit n _).mp (Nat.le_refl _)),fun i g => (bits_fit _ i).mpr ((h i).mp g)⟩

theorem exact_widths (h : Canonical x t p) :
    Best (Ordinary 1 (demand x)) (bits (t+p)) ∧
    Best (OneWrite 1 (demand x)) (bits (t+torsion p)) :=
  ⟨capacity_best (fun _ => ordinary_iff h),capacity_best (fun _ => physical_iff h)⟩

theorem overhead (t : Nat) (a : 0<p) :
    bits (t+p)≤bits (t+torsion p) ∧ bits (t+torsion p)≤bits (t+p)+1 := by
  obtain ⟨_,_,l,h⟩ := adjusted_len a
  have u := (bits_fit (t+p) _).mp (Nat.le_refl _)
  have v := (bits_fit (t+torsion p) _).mp (Nat.le_refl _)
  rw [bits_fit,bits_fit,Nat.two_pow_succ]
  omega

theorem extra_iff (t : Nat) (a : 0<p) :
    bits (t+torsion p)=bits (t+p)+1 ↔
    1<p ∧ p%2=1 ∧ 2^bits (t+p)<t+2*p := by
  have h := overhead t a
  have z := bits_fit (t+torsion p) (bits (t+p))
  unfold torsion at *
  by_cases g : p=1 ∨ p%2=0
  · simp only [ite_eq_left g] at *; omega
  · simp only [ite_eq_right g] at *; omega

theorem cost_examples :
    bits (0+1)=0 ∧ bits (0+torsion 1)=0 ∧ bits (0+torsion 2)=1 ∧
    bits (0+3)=2 ∧ bits (0+torsion 3)=3 ∧ bits (2+3)=3 ∧ bits (2+torsion 3)=3 := by
  decide

end OrbitU

#print axioms OrbitU.physical_sufficient
#print axioms OrbitU.ordinary_iff
#print axioms OrbitU.physical_iff
#print axioms OrbitU.unary_finite
#print axioms OrbitU.bits_fit
#print axioms OrbitU.capacity_best
#print axioms OrbitU.exact_widths
#print axioms OrbitU.overhead
#print axioms OrbitU.extra_iff
#print axioms OrbitU.cost_examples
