import Testing
noncomputable section
namespace Marginal.Horizon

variable {M : Type} [Fintype M] {p N m : ℕ} {δ : ℝ}

def loadRatio (p : ℕ) (δ : ℝ) (N : ℕ) := (p:ℝ)*δ/phi p N
def bandWidth (p : ℕ) (δ : ℝ) (N : ℕ) := ⌈8*loadRatio p δ N*N⌉₊
def deletion (p : ℕ) (δ : ℝ) (m : ℕ) := 64*loadRatio p δ (64*m) + 8/((64*m:ℕ):ℝ)

theorem width_bounds (hp : 0 < p) (hd : 0 < δ) (hn : 64 ≤ N)
    (small : loadRatio p δ N ≤ 1/256) :
    0 < bandWidth p δ N ∧ bandWidth p δ N ≤ N ∧
    (bandWidth p δ N:ℝ) ≤ 8*loadRatio p δ N*N + 1 ∧
    3*δ < phi p N-phi p (N+bandWidth p δ N) := by
  have n : (64:ℝ) ≤ N := by exact_mod_cast hn
  have n0 : (0:ℝ) < N := by linarith
  have d := phi_pos p N
  have f : 0 < loadRatio p δ N := div_pos (by positivity) d
  let W := bandWidth p δ N
  have a : 8*loadRatio p δ N*N ≤ W := Nat.le_ceil _
  have b : (W:ℝ) ≤ 8*loadRatio p δ N*N+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have wu : (W:ℝ) ≤ N := by linarith [mul_le_mul_of_nonneg_right small n0.le]
  have wp : (0:ℝ) < W := lt_of_lt_of_le (by positivity) a
  refine ⟨by exact_mod_cast wp,by exact_mod_cast wu,b,?_⟩
  have z : (W:ℝ)*phi p N ≤ (p:ℝ)*(N+W)*(phi p N-phi p (N+W)) := by
    simpa only [add_sub_cancel_left] using age_delta hp n0
      (show (N:ℝ) ≤ (N:ℝ)+W by linarith)
  have c := mul_le_mul_of_nonneg_right a d.le
  have v : 8*loadRatio p δ N*N*phi p N = 8*p*δ*N := by
    unfold loadRatio
    field_simp
  rw [v] at c
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (p:ℝ)*(N+W) by positivity)
  change (p:ℝ)*(N+W)*(3*δ) < (p:ℝ)*(N+W)*(phi p N-phi p (N+W))
  linarith [mul_le_mul_of_nonneg_left wu (show 0 ≤ (p:ℝ)*δ by positivity),
    show 0 < (p:ℝ)*δ*N by positivity]

theorem parameters (hp : 0 < p) (hd : 0 < δ) (hm : 0 < m)
    (small : loadRatio p δ (64*m) ≤ 1/256) :
    ∃ I : TestWindow, ∃ E : Rate, E.e=deletion p δ m ∧ E.e ≤ 1/2 ∧
      1+endTime I ≤ 128*m ∧ splitBand p δ I ∧
      6*(I.W:ℝ) ≤ E.e*((I.L-m:ℕ):ℝ) := by
  let N := 64*m
  have h : 64 ≤ N := by unfold N; omega
  have n : (64:ℝ) ≤ N := by exact_mod_cast h
  have n0 : (0:ℝ) < N := by linarith
  obtain ⟨a,b,c,d⟩ := width_bounds hp hd h small
  let I := TestWindow.mk (N-1) (bandWidth p δ N) a
  have f : 0 < loadRatio p δ N := div_pos (by positivity) (phi_pos _ _)
  have e0 : 0 < deletion p δ m := by
    change 0 < 64*loadRatio p δ N+8/N
    positivity
  have e1 : deletion p δ m ≤ 1/2 := by
    change 64*loadRatio p δ N + 8/N ≤ 1/2
    have j : 8/(N:ℝ) ≤ 1/8 := (div_le_iff₀ n0).mpr (by linarith)
    change loadRatio p δ N ≤ 1/256 at small
    linarith
  refine ⟨I,⟨_,e0.le,show deletion p δ m < 1 by linarith⟩,rfl,e1,?_,?_,?_⟩
  · unfold endTime
    change 1+(N-1+bandWidth p δ N) ≤ 128*m
    have : N=64*m := rfl
    omega
  · have t : (I.L:ℝ)+1=N := by exact_mod_cast (show N-1+1=N by omega)
    unfold splitBand
    rw [t]; exact d
  have v : 3*(N:ℝ) ≤ 4*((I.L-m:ℕ):ℝ) := by
    exact_mod_cast (show 3*N ≤ 4*(I.L-m) by unfold I N; dsimp; omega)
  have k := mul_le_mul_of_nonneg_left v e0.le
  have e : deletion p δ m*N = 64*loadRatio p δ N*N + 8 := by
    change (64*loadRatio p δ N+8/(N:ℝ))*N = _
    rw [add_mul,div_mul_cancel₀ _ n0.ne']
  change 6*(bandWidth p δ N:ℝ) ≤ deletion p δ m*((I.L-m:ℕ):ℝ)
  linarith

/-- A single repeated deterministic load/idle block, valid for every starting
    or transition law of at most m names. Length at most 128m per block. -/
theorem repeated_clock (hp : 0 < p) (hd : 0 < δ) (hm : 0 < m)
    (small : loadRatio p δ (64*m) ≤ 1/256) :
    ∃ H : ℕ, 1+H ≤ 128*m ∧ deletion p δ m ≤ 1/2 ∧
      ∀ C : Private M, Fintype.card M ≤ m → ∀ n : ℕ,
        commonPass C p δ H n ≤ (1-(1-deletion p δ m^2)^m/16)^n := by
  obtain ⟨I,E,e,l,s,g,v⟩ := parameters hp hd hm small
  refine ⟨endTime I,s,e ▸ l,?_⟩
  intro C card n
  have z := block_obstruction C I hp hd g card v n
  rw [survive,tailCost,e] at z
  exact z

end Marginal.Horizon
#print axioms Marginal.Horizon.width_bounds
#print axioms Marginal.Horizon.parameters
#print axioms Marginal.Horizon.repeated_clock
