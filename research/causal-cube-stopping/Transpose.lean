import Threshold
noncomputable section
namespace Transcript

-- If a larger section has not absorbed the smaller one's neighbourhood,
-- split both sections once more. The off-diagonal square can be transposed.
theorem crossing {d x y : ℕ} (g : y ≤ x)
    (h : x ≤ near d (low d y)+low d y) :
    high d x ≤ low d y ∧ low d x ≤ near d (low d y) ∧ low d y ≤ low d x := by
  have s := low_high d x
  have t := threshold d x
  constructor
  · by_contra u
    have b := near_mono d (show low d y ≤ high d x by omega)
    omega
  constructor
  · apply low_cover
    exact near_mono d (show x-near d (low d y) ≤ low d y by omega)
  exact low_monotone d g

theorem transpose_square (d a b c e : ℕ)
    (u : near d b ≤ a) (v : near d e ≤ c)
    (l : b ≤ c) (m : c ≤ a) (p : a ≤ near d c) :
    near (d+1) (b+e) ≤ a+c ∧
    near (d+1) (a+c)+(a+c) ≤ (near d a+a)+(near d c+c) := by
  have q := near_le d b e
  have z := near_le d a c
  have i := near_large d e
  have j := near_large d a
  constructor <;> omega

theorem stable_merge (d : ℕ)
    (ih : ∀ w, near (d+1) w=near d (low d w)+low d w)
    (x y : ℕ) (g : y ≤ x) (h : x ≤ near (d+1) y) :
    near (d+1) (low (d+1) (x+y))+low (d+1) (x+y) ≤ near (d+1) x+near (d+1) y := by
  rw [ih] at h
  obtain ⟨l,p,m⟩ := crossing g h
  have e := transpose_square d _ _ _ _ (threshold d x) (threshold d y) l m p
  have u := low_high d x
  have v := low_high d y
  apply (stable_upper (d+1) (x+y) _ _ (by omega) e.1).trans
  rw [ih x,ih y]
  exact e.2

theorem stable_recursion (d : ℕ) :
    ∀ b, near (d+1) b=near d (low d b)+low d b := by
  induction d with
  | zero =>
    intro b
    apply le_antisymm (split_upper _ _)
    obtain ⟨x,y,g,h⟩ := near_choice 0 b
    rw [h]
    rcases le_total y x with z|z
    · have t := stable_upper 0 b x y g z
      rw [near,near,near,max_eq_left z,max_eq_right z]
      exact t
    have t := stable_upper 0 b y x (by omega) z
    rw [near,near,near,max_eq_right z,max_eq_left z]
    exact t
  | succ d ih =>
    have sorted (x y : ℕ) (g : y ≤ x) :
        near (d+1) (low (d+1) (x+y))+low (d+1) (x+y) ≤
          max (near (d+1) x) y + max (near (d+1) y) x := by
      rw [max_eq_left (g.trans (near_large _ _))]
      rcases le_total x (near (d+1) y) with h|h
      · rw [max_eq_left h]
        exact stable_merge d ih x y g h
      rw [max_eq_right h]
      exact stable_upper (d+1) _ _ _ rfl h
    intro b
    apply le_antisymm (split_upper _ _)
    obtain ⟨x,y,g,h⟩ := near_choice (d+1) b
    rw [h,← g]
    rcases le_total y x with z|z
    · exact sorted x y z
    rw [add_comm x y,add_comm (max _ _)]
    exact sorted y x z

theorem transposed_threshold (d b : ℕ) :
    low d (near (d+1) b)=near d (low d b) ∧ high d (near (d+1) b)=low d b := by
  rw [stable_recursion,low_at,high_at]
  exact ⟨rfl,rfl⟩

end Transcript
end

#print axioms Transcript.crossing
#print axioms Transcript.transpose_square
#print axioms Transcript.stable_merge
#print axioms Transcript.stable_recursion
#print axioms Transcript.transposed_threshold
