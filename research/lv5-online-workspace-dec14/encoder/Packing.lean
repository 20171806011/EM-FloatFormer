import Width

/-! Scale-dependent packing, including the two-dimensional diagonal exception. -/
namespace Late
set_option maxHeartbeats 3000000

theorem triangle (x y z : Nat) : gap x z ≤ gap x y + gap y z := by unfold gap; omega

theorem far_end (x z u b c e R : Nat)
    (h1 : gap x u * gap b e ≤ R) (h2 : gap z u * gap c e ≤ R) :
    (gap x z * gap b e ≤ 2*R) ∨ (gap x z * gap c e ≤ 2*R) := by
  have h := triangle x u z
  have hg : gap u z = gap z u := by unfold gap; omega
  by_cases he : gap x z ≤ 2 * gap x u
  · left
    have := Nat.mul_le_mul_right (gap b e) he; grind
  · right
    have h' : gap x z ≤ 2*gap z u := by omega
    have := Nat.mul_le_mul_right (gap c e) h'; grind

theorem diameter_product (x z u v b c e f R : Nat)
    (h0 : gap x z * gap b c ≤ R)
    (h1 : gap x u * gap b e ≤ R) (h2 : gap z u * gap c e ≤ R)
    (h3 : gap x v * gap b f ≤ R) (h4 : gap z v * gap c f ≤ R) :
    gap x z * gap e f ≤ 5*R := by
  have h5 : gap e f ≤ gap b e + gap b f := by unfold gap; omega
  have h6 : gap e f ≤ gap c e + gap c f := by unfold gap; omega
  have h7 : gap e f ≤ gap b e + gap b c + gap c f := by unfold gap; omega
  have h8 : gap e f ≤ gap c e + gap b c + gap b f := by unfold gap; omega
  have p := Nat.mul_le_mul_left (gap x z) h5
  have p' := Nat.mul_le_mul_left (gap x z) h6
  have t := Nat.mul_le_mul_left (gap x z) h7
  have t' := Nat.mul_le_mul_left (gap x z) h8
  simp only [Nat.mul_add] at p p' t t'
  rcases far_end _ _ _ _ _ _ _ h1 h2 with hx|hx <;>
    rcases far_end _ _ _ _ _ _ _ h3 h4 with hz|hz <;> omega

theorem parity_volume (A B C r : Nat) (hr : 1 ≤ r)
    (ha : A ≤ r^2) (hb : B ≤ A) (hc : C ≤ B) (hab : A*B ≤ 5*r^2) :
    (A+1)*(B+1)*(C+1) ≤ 32*r^3 := by
  have hone : 1 ≤ r^2 := Nat.one_le_pow 2 r hr
  have hv : (A+1)*(B+1) ≤ 8*r^2 := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]; omega
  have hb' : B ≤ 3*r := by
    apply Classical.byContradiction
    intro h
    have h1 : 3*r ≤ B := by omega
    have h2 := Nat.mul_le_mul (Nat.le_trans h1 hb) h1
    have he : 3*r*(3*r) = 9*r^2 := by grind
    omega
  have hc' : C+1 ≤ 4*r := by omega
  have := Nat.mul_le_mul hv hc'
  grind

theorem rigid_width (q d r w : Nat) (hd : 16*d=q) (h : q ≤ r^2)
    (hw : d*w ≤ r^2) : q*(w+1) ≤ 17*r^2 := by
  have h' : q*(w+1) = 16*(d*w)+q := by rw [← hd]; grind
  omega

theorem two_edges_volume (q A B C r : Nat) (hq : 0 < q) (h : r ≤ q)
    (ha : q*A ≤ 17*r^2) (hb : q*B ≤ 17*r^2) (hc : C ≤ q) :
    A*B*C ≤ 289*r^3 := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  have h2 := Nat.mul_le_mul_right (289*r^3*q) h
  apply Nat.le_of_mul_le_mul_left (c:=q*q) _ (Nat.mul_pos hq hq)
  grind

theorem diag_bin_jump {x y i j r : Nat}
    (hx : x < (i+1)*r) (hy : j*r ≤ y) (he : i+2 ≤ j) :
    r < y - x := by
  have hh := Nat.mul_le_mul_right r he
  rw [Nat.add_mul, Nat.one_mul] at hx
  rw [Nat.add_mul] at hh; omega

def diagCode (N i j : Nat) := (i+N-j, i%2)

theorem diag_bin_sep (N i j k l : Nat) (hj : j<N) (hl : l<N)
    (h : diagCode N i j = diagCode N k l) :
    (i=k ∧ j=l) ∨ (i+2≤k ∧ j+2≤l) ∨ (k+2≤i ∧ l+2≤j) := by
  simp [diagCode] at h; omega

theorem diag_volume (q A N r : Nat) (hq : 0 < q)
    (ha : q*A ≤ 17*r^2) (hn : N*r ≤ 2*q) :
    A*(4*N)*r*r ≤ 136*r^3 := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul ha hn) (Nat.le_refl r)
  have h2 : q*A*(N*r)*r ≤ 17*r^2*(2*q)*r := h1
  apply Nat.le_of_mul_le_mul_left (c:=q) _ hq
  grind

theorem scaled_cut (q d r K cost : Nat) (hd : 16*d=q)
    (hk : 1200*K*r^3 ≤ q^3)
    (hi : 2*q^3 ≤ 3*(q-2*d)^3)
    (h : d*r^2*(q-2*d)^3 ≤ 2*cost + d*r^2*(K*(289*r^3))) :
    r^2*q^4 ≤ 128*cost := by
  have hw : K*(289*r^3)*4 ≤ q^3 := by grind
  have hz : q^3 + 4*(K*(289*r^3)) ≤ 4*(q-2*d)^3 := by omega
  have hh := Nat.mul_le_mul_left (d*r^2) hz
  have hs : r^2*q^4 = 16*d*r^2*q^3 := by rw [hd]; grind
  grind

end Late
