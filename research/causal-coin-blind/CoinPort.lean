import CoinLower
import CoinSnapshot

noncomputable section
namespace Needle

/-- Exact boundary label at residual horizon r. -/
def clip (r : ℕ) (d : ℤ) := max (-(r:ℤ)-1) (min ((r:ℤ)+1) d)

def display (r : ℕ) (d : ℤ) : ℝ :=
  if (r:ℤ) < d then 11/16 else if d < -(r:ℤ) then 5/16 else curve d

theorem display_ok (r : ℕ) (d : ℤ) : 0 ≤ display r d ∧ display r d ≤ 1 := by
  unfold display
  split_ifs <;> first | exact curve_valid _ | norm_num

theorem display_near (r : ℕ) (d : ℤ) : |display r d - curve d| ≤ 1/16 := by
  unfold display
  split_ifs with a b
  · exact positive_sign (by omega)
  · exact signs (by omega)
  norm_num

theorem display_clip (r : ℕ) (d : ℤ) : display r (clip r d) = display r d := by
  unfold display clip
  split_ifs <;> first | rfl | omega | congr 1;omega

/-- Composition for a whole block, including zero writes. -/
theorem clip_block {r u : ℕ} {k : ℤ} (a : u + |k| ≤ (r:ℤ)) (d : ℤ) :
    clip u (clip r d + k) = clip u (d+k) := by
  have i := abs_le.mp (show |k| ≤ (r:ℤ)-u by omega)
  unfold clip
  omega

theorem clip_continues {r : ℕ} {x y : ℤ} (h : clip r x = clip r y)
    (z : Word) (q : z.length ≤ r) :
    clip (r-z.length) (x+score z) = clip (r-z.length) (y+score z) := by
  have v := abs_le.mpr (score_bounds z)
  have a : (↑(r-z.length) : ℤ) + |score z| ≤ r := by omega
  rw [← clip_block a x,← clip_block a y,h]

theorem straddle {x y : ℤ} (a : x ≤ 0) (b : 0 ≤ y) (g : x+2 ≤ y) :
    1/5 ≤ curve y-curve x := by
  by_cases k : x ≤ -2
  · have u := curve_mono k
    have v := curve_mono b
    rw [show curve (-2) = 3/10 by norm_num [curve,posterior,odds]] at u
    rw [show curve 0 = 1/2 by norm_num [curve,posterior,odds]] at v
    linarith
  by_cases m : 2 ≤ y
  · have u := curve_mono a
    have v := curve_mono m
    rw [show curve 0 = 1/2 by norm_num [curve,posterior,odds]] at u
    rw [show curve 2 = 7/10 by norm_num [curve,posterior,odds]] at v
    linarith
  rw [show x = -1 by omega,show y = 1 by omega]
  norm_num [curve,posterior,odds]

theorem pull_apart {r : ℕ} {x y : ℤ} (u : x+2 ≤ y) (a : clip r x ≠ clip r y) :
    ∃ z : Word, z.length ≤ r ∧ 1/5 ≤ curve (y+score z)-curve (x+score z) := by
  let k := max (-(r:ℤ)) (min (r:ℤ) (-x))
  have v : |k| ≤ (r:ℤ) := abs_le.mpr (by unfold k; omega)
  obtain ⟨z,g,q⟩ := shift_word k
  refine ⟨z,by omega,?_⟩
  rw [g]
  unfold clip at a
  unfold k
  exact straddle (by omega) (by omega) (by omega)

def allSuffix (r : ℕ) (x y : Word) (ε : ℝ) :=
  ∀ z : Word, z.length ≤ r → |truth (x++z)-truth (y++z)| ≤ 2*ε

/-- Here pairwise indistinguishability really is an equivalence relation.
The lower implication uses the parity at one fixed cut. -/
theorem port_exact {r : ℕ} {x y : Word} {ε : ℝ} (a : 1/16 ≤ ε) (b : ε < 1/10)
    (l : x.length = y.length) :
    allSuffix r x y ε ↔ clip r (score x) = clip r (score y) := by
  constructor
  · intro h
    by_contra g
    rcases equal_or_apart l with k|k|k
    · exact g (congrArg (clip r) k)
    · obtain ⟨z,p,w⟩ := pull_apart k g
      have t := (abs_le.mp (h z p)).1
      simp only [truth,score_append] at t
      linarith only [w,t,b]
    obtain ⟨z,p,w⟩ := pull_apart k (Ne.symm g)
    have t := (abs_le.mp (h z p)).2
    simp only [truth,score_append] at t
    linarith only [w,t,b]
  intro g z h
  let u := r-z.length
  have v := congrArg (display u) (clip_continues g z h)
  rw [display_clip,display_clip] at v
  have i := abs_le.mp (display_near u (score x + score z))
  have j := abs_le.mp (display_near u (score y + score z))
  simp only [truth,score_append]
  exact abs_le.mpr ⟨by linarith only [v,i,j,a],by linarith only [v,i,j,a]⟩

end Needle

#print axioms Needle.display_ok
#print axioms Needle.display_near
#print axioms Needle.display_clip
#print axioms Needle.clip_block
#print axioms Needle.clip_continues
#print axioms Needle.straddle
#print axioms Needle.pull_apart
#print axioms Needle.port_exact
