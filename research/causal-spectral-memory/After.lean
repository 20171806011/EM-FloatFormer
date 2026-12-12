import Horizon
import Regret
open scoped InnerProductSpace

noncomputable section
namespace Spectral

variable {U E Z X M L I : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Every receipt passes through one charged post-read name. -/
structure Readout (M L U E : Type) [NormedAddCommGroup U] where
  send : M → Probe U
  write : M → Bool → L
  quote : L → E

def decode (D : Readout M L U E) (m : M) : Policy U E where
  command := D.send m
  plus := D.quote (D.write m true)
  minus := D.quote (D.write m false)

theorem weighted_signs (T : Outer U E Z) (a v : Probe U) (b d : E) :
    2*dist (T.make (probeVec v) d) (T.make (probeVec a) b)^2 =
      (1+cosProbe a v)*dist b d^2 + (1-cosProbe a v)*dist b (-d)^2 := by
  rw [dist_comm (T.make _ _), outer_distance, dist_eq_norm, dist_eq_norm, sub_neg_eq_add,
    norm_sub_sq_real, norm_add_sq_real]
  ring

theorem orient (T : Outer U E Z) (a v : Probe U) (b d : E) {r : ℝ} (hr : 0 ≤ r)
    (h : dist (T.make (probeVec v) d) (T.make (probeVec a) b)^2 ≤ r^2) :
    dist b (if 0 ≤ cosProbe a v then d else -d) ≤ 2*r := by
  have he := weighted_signs T a v b d
  obtain ⟨hl,hu⟩ := abs_le.mp (cos_bounds a v)
  split
  next hp =>
    have h1 := mul_nonneg hp (sq_nonneg (dist b d))
    have h2 := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (dist b (-d)))
    nlinarith
  next hp =>
    have h1 := mul_nonneg (show 0 ≤ 1+cosProbe a v by linarith) (sq_nonneg (dist b d))
    have h2 := mul_nonneg (show 0 ≤ -cosProbe a v by linarith) (sq_nonneg (dist b (-d)))
    nlinarith

theorem post_necessary (H : Channel X U E) (T : Outer U E Z) (x : X)
    (D : Readout M L U E) (m : M) {r : ℝ} (hr : 0 ≤ r)
    (hs : cost H x (decode D m) ≤ ((1-H.gapRatio)/2)*r^2) :
    (∃ l, dist (D.quote l) (slope H x) ≤ 2*r) ∧
      (∃ l, dist (D.quote l) (-slope H x) ≤ 2*r) := by
  have hp : 0 < (1-H.gapRatio)/2 := half_pos (sub_pos.mpr H.strict)
  have h1 := orient T (D.send m) (H.best x) (D.quote (D.write m true)) (slope H x) hr
    ((mul_le_mul_iff_right₀ hp).mp ((positive_side H T x (decode D m)).trans hs))
  have h2 := orient T (D.send m) (H.best x) (-D.quote (D.write m false)) (slope H x) hr
    ((mul_le_mul_iff_right₀ hp).mp ((negative_side H T x (decode D m)).trans hs))
  by_cases hc : 0 ≤ cosProbe (D.send m) (H.best x)
  · rw [ite_eq_left hc] at h1 h2
    refine ⟨⟨_,h1⟩, ⟨D.write m false, ?_⟩⟩
    rw [← dist_neg_neg, neg_neg]
    exact h2
  · rw [ite_eq_right hc] at h1 h2
    exact ⟨⟨D.write m false, by simpa using h2⟩, ⟨_, h1⟩⟩

theorem same_command (T : Outer U E Z) (a : Probe U) (b d : E) :
    dist (T.make (probeVec a) b) (T.make (probeVec a) d) = dist b d := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, outer_distance, cos_self, dist_eq_norm,
    norm_sub_sq_real, mul_one]

theorem post_sufficient (H : Channel X U E) (T : Outer U E Z) (x y : X)
    (b c : E) {r s : ℝ} (hxy : dist (feature H T x) (feature H T y) ≤ r)
    (hb : dist (slope H y) b ≤ s) (hc : dist (-slope H y) c ≤ s) :
    cost H x ⟨H.best y, b, c⟩ ≤ (1+H.gapRatio)*(r+s)^2 := by
  have key (d : E) (hd : dist (slope H y) d ≤ s) :
      lossPart H x (H.best y) d ≤ (1+H.gapRatio)*(r+s)^2 := by
    have hdist : dist (feature H T x) (T.make (probeVec (H.best y)) d) ≤ r+s := by
      apply (dist_triangle _ (feature H T y) _).trans
      exact add_le_add hxy ((same_command T (H.best y) _ d).le.trans hd)
    exact (sandwich H T x (H.best y) d).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist 2)
        (add_nonneg zero_le_one H.nonneg))
  have hc' : dist (slope H y) (-c) ≤ s := by
    rw [← dist_neg_neg, neg_neg]
    exact hc
  simp only [cost]
  linarith [key b hb,key (-c) hc']

structure SignedNet (H : Channel X U E) (L : Type) (s : ℝ) where
  answer : L → E
  pos : X → L
  neg : X → L
  bound_pos : ∀ x, dist (slope H x) (answer (pos x)) ≤ s
  bound_neg : ∀ x, dist (-slope H x) (answer (neg x)) ≤ s

variable {H : Channel X U E} {T : Outer U E Z} {s e a : ℝ} {F : X → I → X} {N : ℕ}

def readMachine (pre : Net F (feature H T) N M e) (post : SignedNet H L s) :
    Readout M L U E where
  send m := H.best (pre.center m)
  write m z := if z then post.pos (pre.center m) else post.neg (pre.center m)
  quote := post.answer

def preMachine (pre : Net F (feature H T) N M e) (post : SignedNet H L s) (x₀ : X) :
    Machine I M (Policy U E) :=
  deploy pre x₀ (fun y => ⟨H.best y, post.answer (post.pos y), post.answer (post.neg y)⟩)

theorem two_tables (pre : Net F (feature H T) N M e) (post : SignedNet H L s)
    (x₀ : X) : (preMachine pre post x₀).plan = decode (readMachine pre post) := rfl

theorem joint_realize (cert : Certificate F (feature H T) N a)
    (pre : Net F (feature H T) N M e) (post : SignedNet H L s)
    (x₀ : X) {r : ℝ} (hr : 0 ≤ r) (budget : r/a + a^N*e ≤ r) :
    Succeeds F x₀ (cost H) (preMachine pre post x₀) ((1+H.gapRatio)*(r+s)^2) := by
  intro w
  let plan : X → Policy U E := fun y =>
    ⟨H.best y, post.answer (post.pos y), post.answer (post.neg y)⟩
  have ht := tube_now (tracking cert pre x₀ plan hr budget w)
  exact post_sufficient H T _ _ _ _ ht (post.bound_pos _) (post.bound_neg _)

end Spectral

#print axioms Spectral.weighted_signs
#print axioms Spectral.orient
#print axioms Spectral.post_necessary
#print axioms Spectral.same_command
#print axioms Spectral.post_sufficient
#print axioms Spectral.two_tables
#print axioms Spectral.joint_realize
