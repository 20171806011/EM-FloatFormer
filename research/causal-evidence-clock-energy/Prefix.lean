import Word

noncomputable section
namespace Pace

/-- An erasure branch and a hit branch. Evaluate once for each fixed truth
    (after a hit, the right subtrees may differ between the two truths). -/
inductive Plan where
  | stop
  | ask (x : ℝ) (miss hit : Plan)

def word : Plan → List ℝ
  | .stop => []
  | .ask x m _ => x :: word m

/-- Fixed slot count and common total execution time on all paths. -/
def legal : Plan → Prop
  | .stop => True
  | .ask x m h => 0 < x ∧ legal m ∧ legal h ∧
      (word h).length = (word m).length ∧ (word h).sum = (word m).sum

def energy (c : Clock) (f : ℝ → ℝ) : Plan → ℝ
  | .stop => 0
  | .ask x m h => cost c x + f x * energy c f m + (1-f x) * energy c f h

def peak (c : Clock) : Plan → ℝ
  | .stop => 0
  | .ask x m h => cost c x + max (peak c m) (peak c h)

def failure (f : ℝ → ℝ) : Plan → ℝ
  | .stop => 1
  | .ask x m _ => f x * failure f m

def staticPlan : List ℝ → Plan
  | [] => .stop
  | x::w => .ask x (staticPlan w) (staticPlan w)

def adapt : List ℝ → Plan
  | [] => .stop
  | x::w => .ask x (adapt w) (staticPlan (flatten w))

def envelope (c : Clock) (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | x::w => cost c x + f x * envelope c f w + (1-f x) * flat c w

def saving (c : Clock) (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | x::w => (1-f x) * (full c w - flat c w) + f x * saving c f w

def Prob (f : ℝ → ℝ) : Prop := ∀ x, 0 < x → 0 ≤ f x ∧ f x ≤ 1

theorem word_good (T : Plan) (hT : legal T) : good (word T) := by
  induction T with
  | stop => simp [word,good]
  | ask x m h im _ => exact good_cons.mpr ⟨hT.1,im hT.2.1⟩

theorem failure_word (f : ℝ → ℝ) (T : Plan) :
    failure f T = ((word T).map f).prod := by
  induction T <;> simp_all [word,failure]

theorem static_word (w : List ℝ) : word (staticPlan w) = w := by
  induction w <;> simp_all [word,staticPlan]

theorem static_legal (w : List ℝ) (hw : good w) : legal (staticPlan w) := by
  induction w with
  | nil => trivial
  | cons x w ih =>
    obtain ⟨hx,ht⟩ := good_cons.mp hw
    exact ⟨hx,ih ht,ih ht,rfl,rfl⟩

theorem static_exact (c : Clock) (f : ℝ → ℝ) (w : List ℝ) :
    energy c f (staticPlan w) = full c w ∧ peak c (staticPlan w) = full c w := by
  induction w with
  | nil => simp [energy,staticPlan,peak,full]
  | cons x w ih =>
    simp [staticPlan,energy,peak,full_cons,ih]
    ring

theorem adapt_word (w : List ℝ) : word (adapt w) = w := by
  induction w <;> simp_all [word,adapt]

theorem adapt_legal (c : Clock) (w : List ℝ) (hw : good w) : legal (adapt w) := by
  induction w with
  | nil => trivial
  | cons x w ih =>
    obtain ⟨hx,ht⟩ := good_cons.mp hw
    obtain ⟨hg,hl,hs,_⟩ := flatten_exact c w ht
    refine ⟨hx, ih ht, static_legal _ hg, ?_, ?_⟩
    · rw [static_word,adapt_word,hl]
    · rw [static_word,adapt_word,hs]

theorem adapt_exact (c : Clock) (f : ℝ → ℝ) (w : List ℝ) (hw : good w) :
    energy c f (adapt w) = envelope c f w ∧ peak c (adapt w) = full c w := by
  induction w with
  | nil => simp [energy,adapt,peak,full,envelope]
  | cons x w ih =>
    have ht := (good_cons.mp hw).2
    obtain ⟨ie,ip⟩ := ih ht
    obtain ⟨se,sp⟩ := static_exact c f (flatten w)
    have he := (flatten_exact c w ht).2.2.2
    simp only [adapt,energy,peak,envelope,ie,ip,se,sp,he,full_cons,max_eq_left (flat_lower c w ht),and_self]

theorem avg_lower (c : Clock) {f : ℝ → ℝ} (hf : Prob f) (T : Plan) (hT : legal T) :
    flat c (word T) ≤ energy c f T := by
  induction T with
  | stop => simp [flat,word,energy]
  | ask x m h im ih =>
    obtain ⟨hx,hm,hh,hl,hs⟩ := hT
    have he : flat c (word h) = flat c (word m) := by simp only [flat,hl,hs]
    obtain ⟨lo,hi⟩ := hf x hx
    have ib := ih hh
    rw [he] at ib
    rw [word,energy]
    exact (flat_le_step c hx (word_good _ hm)).trans (by
      linarith [mul_le_mul_of_nonneg_left (im hm) lo,
        mul_le_mul_of_nonneg_left ib (sub_nonneg.mpr hi)])

theorem prefix_lower (c : Clock) {f : ℝ → ℝ} (hf : Prob f) (T : Plan) (hT : legal T) :
    envelope c f (word T) ≤ energy c f T := by
  induction T with
  | stop => exact le_rfl
  | ask x m h im _ =>
    obtain ⟨hx,hm,hh,hl,hs⟩ := hT
    have he : flat c (word h) = flat c (word m) := by simp only [flat,hl,hs]
    have ib := avg_lower c hf h hh
    rw [he] at ib
    obtain ⟨lo,hi⟩ := hf x hx
    rw [word,energy,envelope]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (im hm) lo))
      (mul_le_mul_of_nonneg_left ib (sub_nonneg.mpr hi))

theorem peak_lower (c : Clock) (T : Plan) : full c (word T) ≤ peak c T := by
  induction T with
  | stop => exact le_rfl
  | ask x m h im _ =>
    rw [word,peak,full_cons]
    exact add_le_add le_rfl (im.trans (le_max_left _ _))

theorem hard_replay (c : Clock) (f : ℝ → ℝ) (T : Plan) (hT : legal T) :
    legal (staticPlan (word T)) ∧
    failure f (staticPlan (word T)) = failure f T ∧
    peak c (staticPlan (word T)) ≤ peak c T := by
  exact ⟨static_legal _ (word_good T hT),by rw [failure_word,static_word,← failure_word],
    by rw [(static_exact c f _).2]; exact peak_lower c T⟩

theorem saving_exact (c : Clock) (f : ℝ → ℝ) (w : List ℝ) :
    full c w - envelope c f w = saving c f w := by
  induction w with
  | nil => simp [full,saving,envelope]
  | cons x w ih =>
    rw [full_cons,envelope,saving,← ih]
    ring

theorem saving_nonneg (c : Clock) {f : ℝ → ℝ} (hf : Prob f) (w : List ℝ) (hw : good w) :
    0 ≤ saving c f w := by
  rw [← saving_exact]
  apply sub_nonneg.mpr
  have h := prefix_lower c hf _ (static_legal w hw)
  rwa [static_word,(static_exact c f w).1] at h

theorem saving_strict (c : Clock) {f : ℝ → ℝ} (hf : Prob f) {x : ℝ} {w : List ℝ}
    (hx : 0 < x) (hit : f x < 1) (hw : good w) (gap : flat c w < full c w) :
    envelope c f (x::w) < full c (x::w) := by
  apply sub_pos.mp
  rw [saving_exact,saving]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hit) (sub_pos.mpr gap))
    (mul_nonneg (hf x hx).1 (saving_nonneg c hf w hw))

theorem two_no_gain (c : Clock) (f : ℝ → ℝ) (x y : ℝ) :
    envelope c f [x,y] = full c [x,y] := by
  simp [envelope,flat,full,cost]
  ring

theorem three_gap (c : Clock) (f : ℝ → ℝ) (x : ℝ) {y z : ℝ}
    (hy : 0 < y) (hz : 0 < z) : full c [x,y,z] - envelope c f [x,y,z] =
      (1-f x) * (c.a*(y-z)^2/(y*z*(y+z))) := by
  rw [saving_exact,saving,← saving_exact,two_no_gain c f y z,pair_dispersion c hy hz]
  ring

end Pace
#print axioms Pace.word_good
#print axioms Pace.failure_word
#print axioms Pace.static_word
#print axioms Pace.static_legal
#print axioms Pace.static_exact
#print axioms Pace.adapt_word
#print axioms Pace.adapt_legal
#print axioms Pace.adapt_exact
#print axioms Pace.avg_lower
#print axioms Pace.prefix_lower
#print axioms Pace.peak_lower
#print axioms Pace.hard_replay
#print axioms Pace.saving_exact
#print axioms Pace.saving_nonneg
#print axioms Pace.saving_strict
#print axioms Pace.two_no_gain
#print axioms Pace.three_gap
