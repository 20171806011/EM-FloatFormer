import Receipt
noncomputable section
namespace Revision

variable {n r m s k : ℕ} {M : Type}

def odds (s : ℕ) (c : Fin m) : ℝ := (s+1:ℝ)^c.val
def passive (s : ℕ) (c : Fin m) := bias (odds s c)
def live (x : Fin m × Fin s) := bias (odds s x.1*multiplier x.2)
def keyNumber (x : Fin m × Fin s) := (s+1)^x.1.val*(x.2.val+1)

theorem odds_pos (s : ℕ) (c : Fin m) : 0 < odds s c := by unfold odds; positivity

theorem odds_inj (p : 0 < s) : Function.Injective (odds (m:=m) s) := by
  intro x y e
  apply Fin.ext
  exact (pow_right_strictMono₀ (show (1:ℝ) < s+1 by simp [p])).injective e

theorem key_smaller {x y : Fin m × Fin s} (h : x.1.val < y.1.val) :
    keyNumber x < keyNumber y := by
  have a := x.2.isLt
  have q : (s+1)^(x.1.val+1) ≤ (s+1)^y.1.val := pow_le_pow_right₀ (by omega) h
  rw [pow_succ] at q
  unfold keyNumber
  exact (Nat.mul_lt_mul_of_pos_left (show x.2.val+1 < s+1 by omega) (by positivity)).trans_le
    (q.trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem key_unique : Function.Injective (keyNumber (m:=m) (s:=s)) := by
  intro x y e
  have t : x.1.val=y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with h|h|h
    · exact False.elim ((key_smaller h).ne e)
    · exact h
    exact False.elim ((key_smaller h).ne e.symm)
  unfold keyNumber at e
  rw [t] at e
  have q := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (s+1)^y.1.val) e
  exact Prod.ext (Fin.ext t) (Fin.ext (by omega))

theorem live_inj : Function.Injective (live (m:=m) (s:=s)) := by
  intro x y e
  have u := bias_inj (mul_pos (odds_pos s x.1) (multiplier_pos x.2))
    (mul_pos (odds_pos s y.1) (multiplier_pos y.2)) e
  unfold odds multiplier at u
  field_simp at u
  apply key_unique
  unfold keyNumber
  exact_mod_cast (show (s+1:ℝ)^x.1.val*(x.2.val+1)=(s+1:ℝ)^y.1.val*(y.2.val+1) by linarith)

theorem passive_inj (p : 0 < s) : Function.Injective (passive (m:=m) s) :=
  fun _ _ e => odds_inj p (bias_inj (odds_pos s _) (odds_pos s _) e)

variable (g : 0 < r ∧ r < n)

theorem live_valid (x : Fin m × Fin s) : Valid (line g 0 (live x)) :=
  valid_start g (mul_pos (odds_pos _ _) (multiplier_pos _))

theorem passive_valid (s : ℕ) (c : Fin m) : Valid (line g 0 (passive s c)) :=
  valid_start g (odds_pos _ _)

theorem live_width [Fintype M] (l : depth n r ≤ k) {E : Fin m × Fin s → M}
    (u : Covers g live E k) : m*s ≤ Fintype.card M := by
  simpa using width g (live_valid g) live_inj l u

theorem passive_width [Fintype M] (p : 0 < s) (l : depth n r ≤ k) {E : Fin m → M}
    (u : Covers g (passive s) E k) : m ≤ Fintype.card M := by
  simpa using width g (passive_valid g s) (passive_inj p) l u

theorem retain_all (k : ℕ) {X : Type} (t : X → ℝ) : Covers g t id k :=
  ⟨fun x => outcome g (t x),fun _ _ _ _ _ => rfl⟩

theorem early_one (p : 0 < m) (q : 0 < s) (e : k < depth n r) :
    Covers g live (fun _ : Fin m × Fin s => ()) k := by
  have inst : Nonempty (Fin m × Fin s) := ⟨(⟨0,p⟩,⟨0,q⟩)⟩
  exact early g (live_valid g) e

theorem stale_fails (p : 0 < m) (q : 2 ≤ s) (e : depth n r ≤ k)
    (E : Fin m → M) : ¬Covers g live (fun x : Fin m × Fin s => E x.1) k := by
  intro h
  let c : Fin m := ⟨0,p⟩
  let a : Fin s := ⟨0,by omega⟩
  let b : Fin s := ⟨1,q⟩
  have x := (late g (live_valid g) e).mp h (c,a) (c,b) rfl
  have y : a=b := congrArg Prod.snd (live_inj x)
  exact Nat.zero_ne_one (congrArg Fin.val y)

theorem static_match (s : ℕ) (x : Fin m × Fin s)
    (w : List (Observation n r)) (l : w.length < depth n r) (i : Ix n) (a : i.val ≤ r) :
    outcome g (live x) w i=outcome g (passive s x.1) w i :=
  (exact_time g (live_valid g x) (passive_valid g s x.1)).1 w l i a

end Revision

#print axioms Revision.odds_pos
#print axioms Revision.odds_inj
#print axioms Revision.key_smaller
#print axioms Revision.key_unique
#print axioms Revision.live_inj
#print axioms Revision.passive_inj
#print axioms Revision.live_valid
#print axioms Revision.passive_valid
#print axioms Revision.live_width
#print axioms Revision.passive_width
#print axioms Revision.retain_all
#print axioms Revision.early_one
#print axioms Revision.stale_fails
#print axioms Revision.static_match
