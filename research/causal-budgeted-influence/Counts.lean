import Mixed
noncomputable section
namespace Tilt

-- A tail function indexed by the number of further successes required.
-- One Bernoulli(p) success reduces this threshold by one, floored at zero.
def step (p : ℝ) (f : ℕ → ℝ) (j : ℕ) := aim p (f (j-1)) (f j)
def hit (j : ℕ) : ℝ := if j=0 then 1 else 0

def counts (p : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,_ => hit
  | n+1,0 => step (1/2) (counts p n 0)
  | n+1,r+1 => step p (counts p n r)

def extra (u : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0,f => f
  | s+1,f => step u (extra u s f)

def cap (u : ℝ) (n r s : ℕ) := extra u s (counts ((1+u)/2) n r)

variable {p u : ℝ} {f g : ℕ → ℝ}

theorem step_comm (p q : ℝ) (f : ℕ → ℝ) :
    step p (step q f)=step q (step p f) := by
  funext j
  unfold step aim
  ring

theorem step_mono (a : 0 ≤ p) (b : p ≤ 1) (e : ∀ j, f j ≤ g j) (j : ℕ) :
    step p f j ≤ step p g j := aim_mono a b (e _) (e _)

theorem step_anti (a : 0 ≤ p) (b : p ≤ 1) (e : Antitone f) : Antitone (step p f) := by
  intro i j h
  exact aim_mono a b (e (show i-1 ≤ j-1 by omega)) (e h)

theorem step_bias (a : 1/2 ≤ p) (e : Antitone f) (j : ℕ) :
    step (1/2) f j ≤ step p f j := by
  have l := e (show j-1 ≤ j by omega)
  unfold step aim
  nlinarith only [a,l]

theorem hit_anti : Antitone hit := by
  intro i j g
  unfold hit
  split_ifs <;> first | omega | norm_num

theorem counts_anti (a : 0 ≤ p) (b : p ≤ 1) (n r : ℕ) : Antitone (counts p n r) := by
  induction n generalizing r with
  | zero => exact hit_anti
  | succ n ih =>
    cases r with
    | zero => exact step_anti (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (ih 0)
    | succ r => exact step_anti a b (ih r)

theorem counts_wait (a : 1/2 ≤ p) (b : p ≤ 1) (n r j : ℕ) :
    step (1/2) (counts p n r) j ≤ counts p (n+1) r j := by
  induction n generalizing r j with
  | zero =>
    cases r with
    | zero => exact le_rfl
    | succ r => exact step_bias a hit_anti j
  | succ n ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [counts,counts,step_comm]
      exact step_mono (by linarith) b (ih r) j

theorem extra_mono (a : 0 ≤ u) (b : u ≤ 1) (s : ℕ) (e : ∀ j, f j ≤ g j) :
    ∀ j, extra u s f j ≤ extra u s g j := by
  induction s with
  | zero => exact e
  | succ s ih => exact step_mono a b ih

theorem extra_comm (u p : ℝ) (s : ℕ) (f : ℕ → ℝ) :
    extra u s (step p f)=step p (extra u s f) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [extra,ih,extra,step_comm]

theorem cap_anti (a : 0 ≤ u) (b : u ≤ 1) (n r s : ℕ) : Antitone (cap u n r s) := by
  unfold cap
  induction s with
  | zero => exact counts_anti (by linarith) (by linarith) n r
  | succ s ih => exact step_anti a b ih

theorem cap_wait (a : 0 ≤ u) (b : u ≤ 1) (n r s j : ℕ) :
    avg (cap u n r s j) (cap u n r s (j-1)) ≤ cap u (n+1) r s j := by
  have e := extra_mono a b s (counts_wait (p:=(1+u)/2) (by linarith) (by linarith) n r) j
  rw [extra_comm,step] at e
  unfold cap avg
  unfold aim at e
  linarith only [e]

theorem cap_pre (u : ℝ) (n r s j : ℕ) :
    cap u (n+1) (r+1) s j =
      aim ((1+u)/2) (cap u n r s (j-1)) (cap u n r s j) := by
  unfold cap
  rw [counts,extra_comm,step]

theorem cap_post (u : ℝ) (n r s j : ℕ) :
    cap u n r (s+1) j = aim u (cap u n r s (j-1)) (cap u n r s j) := by
  rfl

end Tilt
end

#print axioms Tilt.step_comm
#print axioms Tilt.step_mono
#print axioms Tilt.step_anti
#print axioms Tilt.step_bias
#print axioms Tilt.hit_anti
#print axioms Tilt.counts_anti
#print axioms Tilt.counts_wait
#print axioms Tilt.extra_mono
#print axioms Tilt.extra_comm
#print axioms Tilt.cap_anti
#print axioms Tilt.cap_wait
#print axioms Tilt.cap_pre
#print axioms Tilt.cap_post
