import Bridge
noncomputable section
namespace Transcript

-- high counts the minority (upper cube); low counts the majority.
def high (d b : ℕ) := (b-ibill (d+1) b)/2
def low (d b : ℕ) := b-high d b

theorem high_fit (d b : ℕ) : ibill (d+1) b+2*high d b=b := by
  obtain ⟨n,u⟩ := ibill_fit d b
  unfold high
  omega

theorem low_high (d b : ℕ) : low d b+high d b=b := by
  have u := high_fit d b
  unfold low
  omega

theorem high_iff (d b y : ℕ) : y ≤ high d b ↔ near d y+y ≤ b := by
  have u := high_fit d b
  have v := inverse_bridge d b y
  omega

theorem threshold (d b : ℕ) : near d (high d b) ≤ low d b := by
  have u := (high_iff d b (high d b)).mp le_rfl
  have v := low_high d b
  omega

theorem low_large (d b : ℕ) : high d b ≤ low d b :=
  (near_large _ _).trans (threshold _ _)

theorem low_min (d b x y : ℕ) (e : x+y=b) (h : near d y ≤ x) : low d b ≤ x := by
  have g := (high_iff d b y).mpr (by omega)
  have v := low_high d b
  omega

theorem low_cover (d b x : ℕ) (p : near d (b-x) ≤ x) : low d b ≤ x := by
  by_cases g : x ≤ b
  · exact low_min d b x (b-x) (by omega) p
  have h := low_high d b
  omega

theorem high_monotone (d : ℕ) {x y : ℕ} (p : x ≤ y) : high d x ≤ high d y :=
  (high_iff d y _).mpr (((high_iff d x _).mp le_rfl).trans p)

theorem low_monotone (d : ℕ) {x y : ℕ} (p : x ≤ y) : low d x ≤ low d y := by
  apply low_cover
  have v := low_high d y
  exact (near_mono d (show x-low d y ≤ high d y by omega)).trans (threshold d y)

theorem high_at (d x : ℕ) : high d (near d x+x)=x := by
  apply le_antisymm _ ((high_iff d _ _).mpr le_rfl)
  let y := high d (near d x+x)
  have t : near d y+y ≤ near d x+x := (high_iff d _ _).mp le_rfl
  change y ≤ x
  by_contra g
  have h := near_mono d (show x ≤ y by omega)
  omega

theorem low_at (d x : ℕ) : low d (near d x+x)=near d x := by
  rw [low,high_at,Nat.add_sub_cancel]

theorem low_capacity {d b : ℕ} (e : b ≤ 2^(d+1)) : low d b ≤ 2^d := by
  have u := low_monotone d e
  have t := low_at d (2^d)
  rw [near_full,← Nat.mul_two,← pow_succ] at t
  exact u.trans_eq t

theorem high_capacity {d b : ℕ} (e : b ≤ 2^(d+1)) : high d b ≤ 2^d :=
  (low_large d b).trans (low_capacity e)

theorem split_upper (d b : ℕ) :
    near (d+1) b ≤ near d (low d b)+low d b := by
  have u := near_le d (low d b) (high d b)
  rw [low_high,max_eq_left ((low_large d b).trans (near_large _ _)),
    max_eq_right (threshold d b)] at u
  exact u

theorem stable_upper (d b x y : ℕ) (e : x+y=b) (a : near d y ≤ x) :
    near d (low d b)+low d b ≤ near d x+x := by
  have l := low_min d b x y e a
  exact Nat.add_le_add (near_mono d l) l

end Transcript
end

#print axioms Transcript.high_fit
#print axioms Transcript.low_high
#print axioms Transcript.high_iff
#print axioms Transcript.threshold
#print axioms Transcript.low_large
#print axioms Transcript.low_min
#print axioms Transcript.low_cover
#print axioms Transcript.high_monotone
#print axioms Transcript.low_monotone
#print axioms Transcript.high_at
#print axioms Transcript.low_at
#print axioms Transcript.low_capacity
#print axioms Transcript.high_capacity
#print axioms Transcript.split_upper
#print axioms Transcript.stable_upper
