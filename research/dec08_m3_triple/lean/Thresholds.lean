import Std

namespace M3Thresholds

/-- Closed integer choice for the radius and the local degree threshold.
The high-density hypotheses are precisely E/A ≥ 32 and (E/A)^3 ≥ 512 E. -/
theorem graph_budget (i j E m : Nat) (hA : 0 < i+j)
    (dense : 32*(i+j) ≤ E) (cubic : 512*(i+j)^3 ≤ E^2) :
    let A := i+j
    let k := E / (16*A)
    let S := (1024*m*A^3) / E^2
    0 < k ∧
    2 * (A*(2*k*k) + (j^2+i^2)*(2*(m/(S+1))+1)) ≤ k*E := by
  let A := i+j
  let k := E / (16*A)
  let S := (1024*m*A^3) / E^2
  let q := m/(S+1)
  change 0 < k ∧ 2*(A*(2*k*k)+(j^2+i^2)*(2*q+1)) ≤ k*E
  change 32*A ≤ E at dense
  change 0 < A at hA
  change 512*A^3 ≤ E^2 at cubic
  have hi : 0 < 16*A := by omega
  have hE : 0 < E := by omega
  have hE2 : 0 < E^2 := Nat.pow_pos hE
  have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le hi).2 (by omega)
  have hkhi : k*(16*A) ≤ E := Nat.div_mul_le_self _ _
  have hklt : E < (k+1)*(16*A) := by rw [Nat.mul_comm (k+1) (16*A)]; exact Nat.lt_mul_div_succ E hi
  have khalf := Nat.mul_le_mul_right (16*A) (show k+1 ≤ 2*k by omega)
  have hklo : E ≤ 32*A*k := by grind
  have heest : E^2 ≤ 32*A*k*E := by
    simpa [Nat.pow_two] using Nat.mul_le_mul_right E hklo
  have divide (B : Nat) (h : (32*A)*B ≤ 32*A*k*E) : B ≤ k*E := by
    rw [Nat.mul_assoc (32*A) k E] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have baseline : 16*A^2 ≤ k*E := by
    apply divide
    grind
  have qcap : q*(S+1) ≤ m := Nat.div_mul_le_self _ _
  have sc : 1024*m*A^3 < (S+1)*E^2 := by rw [Nat.mul_comm (S+1) (E^2)]; exact Nat.lt_mul_div_succ (1024*m*A^3) hE2
  have mcap := Nat.mul_le_mul_right (1024*A^3) qcap
  have hc : (S+1)*(1024*q*A^3) ≤ (S+1)*E^2 := by grind
  have hc' := Nat.le_of_mul_le_mul_left hc (Nat.succ_pos S)
  have longcap : 32*A^2*q ≤ k*E := by
    apply divide
    grind
  have low := Nat.mul_le_mul_right k hkhi
  have shortcap : 8*(A*(2*k*k)) ≤ k*E := by grind
  have side : j^2+i^2 ≤ A^2 := by dsimp [A]; grind
  have side' := Nat.mul_le_mul_right (2*q+1) side
  constructor
  · omega
  · have ex : A^2*(2*q+1) = 2*(A^2*q) + A^2 := by grind
    rw [ex] at side'
    rw [Nat.mul_assoc 32 (A^2) q] at longcap
    omega


/-- Ceiling density of a finite nonempty graph. -/
def den (E A : Nat) := (E+A-1)/A

theorem den_spec (E A : Nat) (ha : 0<A) :
    E ≤ den E A*A ∧ den E A*A < E+A := by
  have upper : den E A*A ≤ E+A-1 := Nat.div_mul_le_self _ _
  have low := Nat.lt_mul_div_succ (E+A-1) ha
  change E+A-1 < A*(den E A+1) at low
  rw [Nat.mul_add, Nat.mul_comm A (den E A)] at low
  omega

private theorem old_bounds (E A : Nat) (ha : 0<A) (dense : 32*A≤E) :
    E ≤ 32*(E/(16*A))*A ∧ den E A*A ≤ 2*E := by
  let k := E/(16*A)
  have hi : 0<16*A := by omega
  have hk : 2≤ k := (Nat.le_div_iff_mul_le hi).2 (by omega)
  have h := Nat.lt_mul_div_succ E hi
  change E < 16*A*(k+1) at h
  have h' := Nat.mul_le_mul_left (16*A) (show k+1 ≤ 2*k by omega)
  have hround := den_spec E A ha
  change E ≤ 32*k*A ∧ _
  grind

/-- Vertex charging in the chosen nonempty child gives exact integer
density retention, allowing the two graphs to have different supports. -/
theorem child_density (E A e a : Nat) (ha : 0<A) (ha' : 0<a)
    (dense : 32*A≤E) (charge : (E/(16*A))*a ≤ 36*e) :
    den E A ≤ 2304*den e a := by
  let k := E/(16*A)
  have h := old_bounds E A ha dense
  have h₁ := Nat.le_of_mul_le_mul_right (c:=A)
       (show den E A*A ≤ 64*k*A by change E ≤ 32*k*A ∧ _ at h; grind) ha
  have h₂ := Nat.mul_le_mul_left 36 (den_spec e a ha').1
  have h₃ := Nat.le_of_mul_le_mul_right (c:=a)
      (show k*a ≤ 36*(den e a)*a by change k*a ≤ 36*e at charge; grind) ha'
  omega

/-- The complementary cases for the two explicit high-density tests. -/
theorem stop_or_dense (E A B : Nat) (hA : 0<A) (hB : 0<B)
    (global : E≤B) :
    den E A ^3 ≤ 32768*B ∨ (32*A ≤ E ∧ 512*A^3 ≤ E^2) := by
  by_cases dense : 32*A ≤ E
  · by_cases cubic : 512*A^3 ≤ E^2
    · exact Or.inr ⟨dense,cubic⟩
    · apply Or.inl
      have hold := (old_bounds E A hA dense).2
      have hold3 := Nat.pow_le_pow_left hold 3
      have hcur := Nat.mul_le_mul_right (8*E) (show E^2 ≤ 512*A^3 by omega)
      have hmain : den E A ^3 * A^3 ≤ (4096*E)*A^3 := by grind
      have hmain' := Nat.le_of_mul_le_mul_right hmain (Nat.pow_pos hA)
      omega
  · apply Or.inl
    have spec := den_spec E A hA
    have hb : den E A ≤ 32 := by
      apply Classical.byContradiction
      intro hg
      have hh := Nat.mul_le_mul_right A (show 33 ≤ den E A by omega)
      omega
    have p := Nat.pow_le_pow_left hb 3
    omega

/-- A positive-width tile has an area bound E' m ≤ B w, while a one-cell
tile has at most one edge; the floor in the explicit width is harmless in
both cases. B simultaneously bounds the parent edge count. -/
theorem child_mass (E A m B e : Nat) (hA : 0<A)
    (dense : 32*A≤E) (global : E≤B) (simple : E≤A^2) :
    let S := 1024*m*A^3/E^2
    e*m≤B*(S+1) → (S=0 → e≤1) →
    e*(den E A)^3 ≤ (32768*B)*E := by
  let S := 1024*m*A^3/E^2
  dsimp only
  intro win cell
  change e*m ≤ B*(S+1) at win
  change S=0 → e≤1 at cell
  have hold := (old_bounds E A hA dense).2
  have hold3 := Nat.pow_le_pow_left hold 3
  have he : e*E^2 ≤ 2048*B*A^3 := by
    by_cases hz : S=0
    · have hcell := cell hz
      have hE2 := Nat.mul_le_mul global simple
      have hA2 := Nat.pow_le_pow_right hA (show 2≤3 by decide)
      have hA3 := Nat.mul_le_mul_left B hA2
      have hin := Nat.mul_le_mul_right (E^2) hcell
      grind
    · have hm : 0<m := by
        by_cases hm : m=0
        · simp [S,hm] at hz
        · omega
      have hw := Nat.div_mul_le_self (1024*m*A^3) (E^2)
      change S*E^2 ≤ 1024*m*A^3 at hw
      have hs := Nat.mul_le_mul_right (E^2) (show S+1≤2*S by omega)
      have hsq : (S+1)*E^2 ≤ 2048*m*A^3 := by grind
      have hin := Nat.mul_le_mul_right (E^2) win
      have hout := Nat.mul_le_mul_left B hsq
      have bound : (e*E^2)*m ≤ (2048*B*A^3)*m := by grind
      exact Nat.le_of_mul_le_mul_right bound hm
  have h₁ := Nat.mul_le_mul_left e hold3
  have h₂ := Nat.mul_le_mul_right (8*E) he
  have h₃ : (e*den E A^3)*A^3 ≤ ((16384*B)*E)*A^3 := by grind
  have res := Nat.le_of_mul_le_mul_right h₃ (Nat.pow_pos hA)
  grind

/-- Numeric half of the graph descent. In the high-density branch the
returned scales both certify the tile theorem's loss budget and convert
every tile it may return into the iteration's two inequalities. -/
theorem step_arithmetic (i j E m B : Nat) (hA : 0<i+j) (hB : 0<B)
    (global : E≤B) (simple : E≤(i+j)^2) :
    den E (i+j)^3 ≤ 32768*B ∨ (
      let A := i+j
      let k := E/(16*A)
      let S := 1024*m*A^3/E^2
      0<k ∧ 2*(A*(2*k*k)+(j^2+i^2)*(2*(m/(S+1))+1))≤k*E ∧
      ∀ e a : Nat, 0<a → k*a ≤ 36*e → e*m ≤ B*(S+1) → (S=0 → e≤1) →
        den E A ≤ 2304*den e a ∧ e*(den E A)^3 ≤ (32768*B)*E) := by
  rcases stop_or_dense E (i+j) B hA hB global with stop | ⟨dense,cubic⟩
  · exact Or.inl stop
  · apply Or.inr
    have budget := graph_budget i j E m hA dense cubic
    refine ⟨budget.1,budget.2,?_⟩
    intro e a ha charge win cell
    exact ⟨child_density E (i+j) e a hA ha dense charge,
      child_mass E (i+j) m B e hA dense global simple win cell⟩

#print axioms graph_budget
#print axioms den_spec
#print axioms child_density
#print axioms stop_or_dense
#print axioms child_mass
#print axioms step_arithmetic
end M3Thresholds
