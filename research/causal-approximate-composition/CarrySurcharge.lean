import CarryExtra

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n m k b : ℕ} {d : ℝ} [NeZero n]

theorem no_surcharge (h : 2 ≤ b) (e : 0 ≤ d) (M : Type) [Fintype M]
    (large : b ≤ ⌊n*((b+1:ℝ)*d)⌋₊ ∨ ⌊n*((b+1:ℝ)*d)⌋₊ ≤ ⌊n*(b*d)⌋₊) :
    ForOne n h d M ↔ ForEvery n h d M := by
  refine ⟨?_,one_needed h e M⟩
  intro f
  have g := (fixed_budget (n := n) (M := M) h e).mp f
  apply (context_budget (n := n) (M := M) h e).mpr
  let F := ⌊n*((b+1:ℝ)*d)⌋₊
  let W := ⌊n*(b*d)⌋₊
  have a : b ≤ F ∨ F ≤ W := large
  rcases cap_exception h (cap_round n b e) with z|z
  · obtain ⟨l,r,_,w⟩ := parts (show 1 ≤ b by omega) F
    change firstPart b F ≤ W+1 ∧ lastPart b F ≤ b+W at z
    refine ⟨firstPart b F-1,lastPart b F-b,?_,?_,?_,?_⟩
    · change _ ≤ W; omega
    · change _ ≤ W; omega
    · change _ ≤ F; omega
    · rw [Nat.sub_add_cancel l,Nat.add_sub_of_le r]; exact g
  · change firstPart b F = W+2 ∧ lastPart b F = b ∧ F = W+1 at z
    unfold firstPart at z
    omega

theorem two_stretch (k : ℕ) : stretch 2 1 0 k + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ i ih => rw [stretch,pow_succ,← ih];omega

theorem small_tolerance (n : ℕ) [NeZero n] :
    let d := 1/(3*(n:ℝ))
    0 ≤ d ∧ ⌊n*((2+1:ℝ)*d)⌋₊ = 1 ∧ ⌊n*(2*d)⌋₊ = 0 := by
  intro d
  have y := n_real n
  have f : (n:ℝ)*((2+1:ℝ)*d) = 1 := by unfold d; field_simp; ring
  have g : (n:ℝ)*(2*d) = 2/3 := by unfold d; field_simp
  rw [f,g]
  exact ⟨by unfold d; positivity,by norm_num,Nat.floor_eq_zero.mpr (by norm_num)⟩

theorem boundary_fit (n k : ℕ) (a : 0 < k) (w : n = 4*(2^k - 1)) :
    FitsAt n 2 2 2 n 0 (2*k) ∧ ¬ SidePlan n 2 1 0 (2*k) := by
  have u : 2*2^(k-1:ℕ) = 2^k := by
    rw [← pow_succ',Nat.sub_add_cancel a]
  have j : 0 < 2^(k-1:ℕ) := by positivity
  have p : Supports 2 2 (2^k) k := ⟨Or.inr u.le,by omega⟩
  have t := two_stretch k
  have l := stretch_linear 2 2 k
  constructor
  · apply reach_price (by decide) p p (by omega)
    rw [show k+k=2*k by omega]
    omega
  rintro ⟨U,V,y,z,_,r⟩
  have g := r k 0 k (by omega)
  rw [show U=0 by omega,show V=0 by omega,zero_add,add_zero,zero_mul] at g
  omega

/-- An unbounded family where the extra name is actually necessary,
even when encoder and decoder are allowed arbitrary randomization. -/
theorem extra_is_sharp (a : 0 < k) (w : n = 4*(2^k - 1)) (M : Type) [Fintype M] :
    let d := 1/(3*(n:ℝ))
    (ForOne n (le_refl 2) d M ↔ 2*k ≤ Fintype.card M) ∧
    (ForEvery n (le_refl 2) d M ↔ 2*k+1 ≤ Fintype.card M) := by
  intro d
  obtain ⟨e,u,v⟩ := small_tolerance n
  obtain ⟨p,q⟩ := boundary_fit n k a w
  unfold ForOne ForEvery
  rw [show Feasible (uniform n) fare 0
      (fun s => premium (⟨s,uniform n⟩ : Pair _) (symmetricBox (le_refl 2)) ≤ d) M ↔
      FitsAt n 2 2 2 n 0 (Fintype.card M) by
        have z := fixed_budget (n := n) (M := M) (le_refl 2) e
        dsimp only at z
        push_cast at z
        rw [u] at z; exact z]
  have y := context_budget (n := n) (M := M) (le_refl 2) e
  dsimp only at y
  push_cast at y
  rw [u,v] at y
  rw [y]
  constructor
  · refine ⟨?_,fun t => fits_extend (by decide) p t⟩
    intro g
    by_contra! r
    obtain ⟨x,z,i,j,l,t⟩ := allowance_fit (F := 1) (W := 0) (by decide : 2 ≤ (2:ℕ))
      (by decide) g
    exact q ⟨x,z,i,j,l,fits_extend (by decide) t (by omega)⟩
  constructor
  · rintro ⟨x,z,i,j,l,t⟩
    by_contra! r
    exact q ⟨x,z,i,j,l,fits_extend (by decide) t (by omega)⟩
  intro r
  obtain ⟨x,z,i,j,l,t⟩ := allowance_fit (F := 1) (W := 0) (by decide : 2 ≤ (2:ℕ))
    (by decide) p
  exact ⟨x,z,i,j,l,fits_extend (by decide) t r⟩

end Carry

#print axioms Carry.no_surcharge
#print axioms Carry.two_stretch
#print axioms Carry.small_tolerance
#print axioms Carry.boundary_fit
#print axioms Carry.extra_is_sharp
