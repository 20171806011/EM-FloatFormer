import Edges
namespace Rolling

variable {d r k b t : Nat}

namespace Path

variable (m : Path r k d b)

noncomputable def liveMass (t : Nat) :=
  cube (m.label []) b (fun p => hit (m.live t p))

theorem fits (t : Nat) : m.liveMass t ≤ 2^b := by
  rw [←cube_const (m.label []) b]
  exact cube_le _ _ (fun _ => hit_le_one _)

theorem start : 1≤m.liveMass 0 := by
  have h : m.live 0 (m.label []) := ⟨[],trivial,rfl,rfl⟩
  have q := cube_floor (m.label []) b (fun p => hit (m.live 0 p))
  rw [hits h] at q
  exact q

theorem balance (t : Nat) :
    (d-1)*m.liveMass t + d*m.liveMass (t+1) ≤ (b+1)*m.liveMass (t+1) := by
  have low := cube_le (m.label []) b (m.debt_lower t)
  have high := cube_le (m.label []) b (m.debt_upper t)
  rw [cube_scale] at low
  rw [cube_add,cube_scale,cube_scale,cube_reverse _ (fun p i => hit (m.debt t p i))] at high
  exact Nat.le_trans (Nat.add_le_add_right low _) high

theorem strict_growth (small : b<2*(d-1)) (t : Nat) (h : 0<m.liveMass t) :
    m.liveMass t < m.liveMass (t+1) := by
  have e := m.balance t
  have gd := big m.size
  have p := Nat.mul_pos (show 0<d-1 by omega) h
  have nz : 0<m.liveMass (t+1) := by
    by_cases u : m.liveMass (t+1)=0
    · rw [u,Nat.mul_zero,Nat.mul_zero] at e; omega
    · omega
  have u := Nat.mul_lt_mul_of_pos_right (show b+1<d-1+d by omega) nz
  rw [Nat.add_mul (d-1) d] at u
  exact Nat.lt_of_mul_lt_mul_left (show (d-1)*m.liveMass t < (d-1)*m.liveMass (t+1) by omega)

theorem persistent_width (m : Path r k d b) : 2*(d-1)≤b := by
  by_cases tiny : b<2*(d-1)
  · have grows (n : Nat) : n+1 ≤ m.liveMass n := by
      induction n with
      | zero => exact m.start
      | succ n ih =>
        have := m.strict_growth tiny n (by omega)
        omega
    have x := grows (2^b)
    have y := m.fits (2^b)
    omega
  · omega

end Path

theorem two_lower (s : Size r k d) (a : Weak d (X d k) b) : 2*(d-1)≤b := by
  obtain ⟨tag,sep,mob⟩ := a
  exact Path.persistent_width ⟨s,tag,sep,mob⟩

end Rolling

#print axioms Rolling.Path.fits
#print axioms Rolling.Path.start
#print axioms Rolling.Path.balance
#print axioms Rolling.Path.strict_growth
#print axioms Rolling.Path.persistent_width
#print axioms Rolling.two_lower
