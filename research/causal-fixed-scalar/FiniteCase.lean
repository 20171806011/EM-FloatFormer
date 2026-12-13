import Boundary
namespace Beacon
open Rolling

theorem example_size : Fit 17 3855 131072 :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,by decide⟩

theorem exact_integer {b : Nat} (h : 131072*3855*(1024-1)^1024≤b*1024^1024) :
    185792266≤b := by
  apply Classical.byContradiction
  intro g
  have l : b≤185792265 := by omega
  have u := Nat.le_trans h (Nat.mul_le_mul_right _ l)
  have clash : ¬(131072*3855*(1024-1)^1024≤185792265*1024^1024) := by decide +kernel
  exact clash u

theorem finite_witness (e : Rat) (lo : 0≤e) (hi : e<1/8) :
    (∀ b, Works 131072 (hy 17 3855) e b ↔ 131071≤b) ∧
    Works 131072 (hx 17 3855 131072) e 505278705 ∧
    (∀ b, Works 131072 (hx 17 3855 131072) e b → 185792266≤b ∧ 1417*131071<b) := by
  refine ⟨y_exact example_size lo hi,(physical_bounds example_size lo hi _).1 (by decide),?_⟩
  intro b h
  have j := ((physical_bounds example_size lo hi b).2.1 h).2.2 1024 (by decide)
  have z := exact_integer j
  exact ⟨z,by omega⟩

end Beacon

#print axioms Beacon.example_size
#print axioms Beacon.exact_integer
#print axioms Beacon.finite_witness
