import Hoffman
/- Remove one whole feasible schedule while leaving a feasible residual.
   No approximation, seed frequencies and per-edge counts agree exactly. -/
namespace Interface
set_option maxHeartbeats 2000000

theorem strip_bounds (L U z k : Int) (hk : 0 ≤ k)
    (h : (k+1)*L ≤ z ∧ z ≤ (k+1)*U) :
    (k+1) * max L (z-k*U) ≤ z ∧ z ≤ (k+1) * min U (z-k*L) := by
  have hu := Int.mul_le_mul_of_nonneg_left h.2 hk
  have hl := Int.mul_le_mul_of_nonneg_left h.1 hk
  have hu' : (k+1)*(z-k*U) ≤ z := by grind
  have hl' : z ≤ (k+1)*(z-k*L) := by grind
  by_cases h1 : z-k*U ≤ L <;> by_cases h2 : U ≤ z-k*L
  · rw [Int.max_eq_left h1,Int.min_eq_left h2]; exact h
  · rw [Int.max_eq_left h1,Int.min_eq_right (by omega)];exact ⟨h.1,hl'⟩
  · rw [Int.max_eq_right (by omega),Int.min_eq_left h2];exact ⟨hu',h.2⟩
  · rw [Int.max_eq_right (by omega),Int.min_eq_right (by omega)];exact ⟨hu',hl'⟩

variable {V E : Type} [DecidableEq V] [DecidableEq E]

theorem peel (G : Net V E) (l u F : E → Int) (k : Int) (hk : 0 ≤ k)
    (hb : bounds (fun e => (k+1)*l e) (fun e => (k+1)*u e) F)
    (hf : balanced G F) :
    ∃ g, (bounds l u g ∧ balanced G g) ∧
      bounds (fun e => k*l e) (fun e => k*u e) (fun e => F e - g e) ∧
      balanced G (fun e => F e - g e) := by
  let L := fun e => max (l e) (F e - k*u e)
  let U := fun e => min (u e) (F e - k*l e)
  have hc : bounds (fun e => (k+1)*L e) (fun e => (k+1)*U e) F :=
    fun e => strip_bounds _ _ _ _ hk (hb e)
  have hp : 0 < k+1 := by omega
  have hl : ∀ e, L e ≤ U e := fun e =>
    Int.le_of_mul_le_mul_left (Int.le_trans (hc e).1 (hc e).2) hp
  obtain ⟨g,hg,hg'⟩ := integer_circulation G L U hl (scaled_cuts G L U F _ hp hc hf)
  refine ⟨g,⟨?_,hg'⟩,?_,?_⟩
  · intro e;have h := hg e;unfold L U at h;omega
  · intro e;have h := hg e;unfold L U at h;dsimp;omega
  · intro v;rw [net_sub,hf v,hg' v];omega

theorem integral_layers (G : Net V E) (l u : E → Int) (D : Nat) (F : E → Int)
    (hb : bounds (fun e => D*l e) (fun e => D*u e) F)
    (hf : balanced G F) :
    ∃ plans : List (E → Int), plans.length = D ∧
      (∀ g ∈ plans, bounds l u g ∧ balanced G g) ∧
      ∀ e, tally plans (fun g => g e) = F e := by
  induction D generalizing F with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    intro e;have h := hb e;simpa [tally] using (show 0=F e by simp at h;omega)
  | succ k ih =>
    have hk : 0 ≤ (k:Int) := by omega
    obtain ⟨g,hg,hr,hs⟩ := peel G l u F k hk (by simpa using hb) hf
    obtain ⟨ps,hp,hp',he⟩ := ih _ hr hs
    refine ⟨g::ps,by simp [hp],?_,?_⟩
    · intro j hj;rcases List.mem_cons.mp hj with e|e
      · subst j;exact hg
      · exact hp' j e
    · intro e;rw [tally_cons,he];omega

end Interface
