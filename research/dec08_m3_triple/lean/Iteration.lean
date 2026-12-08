import Std

/-! An integer moment formulation of finite tile descent. A state is any
nonempty subgraph for which the geometric estimates are inherited. Density
can be the floor of E/A. No infinite descent, choice function, or exhaustion
assumption is needed. One may stop early below the cubic threshold. -/
namespace M3Iteration

/-- At a fixed target depth, one of two alternatives is sufficient at each
state: its density cube is already small, or a child retains density up to
factor C and contracts the edge count in inverse proportion to density cubed. -/
theorem tile_moment {G : Type} (D E : G → Nat) (M C : Nat)
    (hC : 1 ≤ C) (positive : ∀ x, 1 ≤ E x)
    (advance : ∀ x, D x ^ 3 ≤ M ∨
      ∃ y, D x ≤ C * D y ∧ E y * D x ^ 3 ≤ M * E x)
    (k : Nat) (x : G) :
    D x ^ (3*k) ≤ E x * M^k * C^(3*k*k) := by
  induction k generalizing x with
  | zero => simpa using positive x
  | succ k ih =>
    have hpow : D x ^ (3*(k+1)) = D x^3 * D x^(3*k) := by
      rw [show 3*(k+1) = 3+(3*k) by omega, Nat.pow_add]
    rcases advance x with hs | ⟨y, hd, he⟩
    · rw [show 3*(k+1)=3*(k+1) by rfl, Nat.pow_mul]
      have h₁ := Nat.pow_le_pow_left hs (k+1)
      have h₂ := Nat.mul_le_mul_right (M^(k+1)) (positive x)
      have h₃ : 1 ≤ C^(3*(k+1)*(k+1)) := Nat.one_le_pow _ _ hC
      have h₄ := Nat.mul_le_mul_left (E x*M^(k+1)) h₃
      grind
    · rw [hpow]
      have hg := Nat.pow_le_pow_left hd (3*k)
      rw [Nat.mul_pow] at hg
      have hi := Nat.mul_le_mul_left (C^(3*k)) (ih y)
      have hl := Nat.mul_le_mul_left (D x^3) (Nat.le_trans hg hi)
      have hr := Nat.mul_le_mul_right (C^(3*k)*M^k*C^(3*k*k)) he
      have h₁ : D x^3*D x^(3*k) ≤ (M*E x)*(C^(3*k)*M^k*C^(3*k*k)) := by grind
      have h₂ : C^(3*k)*C^(3*k*k) ≤ C^(3*(k+1)*(k+1)) := by
        rw [← Nat.pow_add]
        apply Nat.pow_le_pow_right hC
        grind
      have h₃ := Nat.mul_le_mul_left (E x * M^(k+1)) h₂
      rw [Nat.pow_succ] at h₃ ⊢
      grind

/-- Insert an O(n) initial edge cap and an O(n) cubic threshold into the
finite descent. All constants remain explicit. -/
theorem density_moment {G : Type} (D E : G → Nat) (n a b C : Nat)
    (hC : 1 ≤ C) (positive : ∀ x, 1 ≤ E x)
    (advance : ∀ x, D x ^ 3 ≤ a*n ∨
      ∃ y, D x ≤ C*D y ∧ E y * D x ^ 3 ≤ (a*n) * E x)
    (x : G) (cap : E x ≤ b*n) (k : Nat) :
    D x ^ (3*k) ≤ (b*a^k*C^(3*k*k))*n^(k+1) := by
  have h := tile_moment D E (a*n) C hC positive advance k x
  have h₁ := Nat.mul_le_mul_right ((a*n)^k*C^(3*k*k)) cap
  rw [Nat.mul_pow] at h h₁
  rw [Nat.pow_succ]
  grind

/-- Transfer the integral density moment to the memory count N. The
parameter L is any uniform constant giving n^4 ≤ L N D after summing
height bands, messages and seeds. This statement avoids fractional powers
and logarithms. For every fixed k≥1 it gives exponent (11k-1)/(12k)
in the variable 1/epsilon=n^4. -/
theorem memory_moment (n N D k L K : Nat) (hn : 0<n) (hk : 0<k)
    (mass : n^4 ≤ L*N*D) (moment : D^(3*k) ≤ K*n^(k+1)) :
    n^(11*k-1) ≤ L^(3*k)*K*N^(3*k) := by
  have hp := Nat.pow_le_pow_left mass (3*k)
  rw [← Nat.pow_mul, Nat.mul_pow,Nat.mul_pow] at hp
  have h₁ := Nat.mul_le_mul_left (L^(3*k)*N^(3*k)) moment
  apply Nat.le_of_mul_le_mul_right (c := n^(k+1)) _ (Nat.pow_pos hn)
  rw [← Nat.pow_add]
  have hpow : 11*k-1+(k+1) = 4*(3*k) := by omega
  rw [hpow]
  grind

/-- Exact rational-cutoff form of the liminf statement. Every exponent
p/q < 11/12 is eventually bounded below in the sense n^(4p) ≤ K N^q.
The graph and its vertex type may vary with n. Constants in the finite
selection and in the mass bridge are uniform. The conclusion quantifies
over every scale, with K allowed to depend on p/q only (and on the fixed
model constants). -/
theorem rational_lower (G : Nat → Type) (N : Nat → Nat)
    (D E : (n : Nat) → G n → Nat) (a b C L : Nat) (hc : 1 ≤ C)
    (positive : ∀ n x, 1 ≤ E n x)
    (advance : ∀ n x, D n x ^ 3 ≤ a*n ∨
      ∃ y, D n x ≤ C*D n y ∧ E n y * D n x ^ 3 ≤ (a*n) * E n x)
    (worst : ∀ n, 0<n → ∃ x, E n x ≤ b*n ∧ n^4 ≤ L*N n*D n x)
    (p q : Nat) (hq : 0<q) (strict : 12*p < 11*q) :
    ∃ K : Nat, ∀ n, 0<n → n^(4*p) ≤ K*N n^q := by
  let K := 1 + L^(3*q)*(b*a^q*C^(3*q*q))
  refine ⟨K,?_⟩
  intro n hn
  obtain ⟨x,cap,mass⟩ := worst n hn
  have h := density_moment (D n) (E n) n a b C hc (positive n)
    (advance n) x cap q
  have mem := memory_moment n (N n) (D n x) q L _ hn hq mass h
  have small := Nat.pow_le_pow_right (show 1 ≤ n by omega)
      (show 4*p*3 ≤ 11*q-1 by omega)
  have hk : L^(3*q)*(b*a^q*C^(3*q*q)) ≤ K := by dsimp [K]; omega
  have hbound := Nat.mul_le_mul_right (N n^(3*q)) hk
  have hK : K ≤ K^3 := by
    have hk1 : 1 ≤ K := by dsimp [K]; omega
    have hK' := Nat.pow_le_pow_right hk1 (show 1 ≤ 3 by decide)
    simpa using hK'
  have hK3 := Nat.mul_le_mul_right (N n^(3*q)) hK
  have key := Nat.le_trans small (Nat.le_trans mem (Nat.le_trans hbound hK3))
  by_cases final : n^(4*p) ≤ K*N n^q
  · exact final
  · have contra := Nat.pow_lt_pow_left (show K*N n^q < n^(4*p) by omega) (by decide : (3:Nat) ≠ 0)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at contra
    have ex : q*3=3*q := by omega
    rw [ex] at contra
    omega

#print axioms rational_lower
#print axioms tile_moment
#print axioms density_moment
#print axioms memory_moment
end M3Iteration
