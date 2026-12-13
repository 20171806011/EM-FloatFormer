import CoinModel

noncomputable section
namespace Needle

/-- Conditional probabilities for a single bit under the low or high coin. -/
def pbit (high b : Bool) : ℝ := if high = b then 3/4 else 1/4

def iid (high : Bool) : Word → ℝ
  | [] => 1
  | b :: w => pbit high b * iid high w

def mix (x : Word) := (iid false x + iid true x)/2

def odds (d : ℤ) := (3:ℝ)^d
def posterior (d : ℤ) := odds d/(1+odds d)
def curve (d : ℤ) := 1/4 + posterior d/2
def truth (x : Word) := curve (score x)

theorem coin_pos (h b : Bool) : 0 < pbit h b := by
  cases h <;> cases b <;> norm_num [pbit]

theorem iid_pos (h : Bool) (x : Word) : 0 < iid h x := by
  induction x with
  | nil => norm_num [iid]
  | cons b x ih => exact mul_pos (coin_pos h b) ih

theorem iid_cat (h : Bool) (x y : Word) :
    iid h (x ++ y) = iid h x * iid h y := by
  induction x with
  | nil => simp [iid]
  | cons b x ih => simp [iid,ih,mul_assoc]

theorem iid_balance (h : Bool) : Balanced (iid h) := by
  refine ⟨rfl,iid_pos h,fun x => ?_⟩
  rw [iid_cat,iid_cat]
  cases h <;> norm_num [iid,pbit] <;> ring

theorem mix_balance : Balanced mix := by
  refine ⟨by norm_num [mix,iid],fun x => ?_,fun x => ?_⟩
  · exact div_pos (add_pos (iid_pos _ _) (iid_pos _ _)) (by norm_num)
  unfold mix
  linarith only [(iid_balance false).2.2 x,(iid_balance true).2.2 x]

theorem odds_pos (d : ℤ) : 0 < odds d := zpow_pos (by norm_num) _

theorem odds_shift (d k : ℤ) : odds (d+k) = odds d * odds k :=
  zpow_add₀ (by norm_num) d k

theorem ratio (x : Word) : iid true x = odds (score x)*iid false x := by
  induction x with
  | nil => norm_num [iid,odds,score,heads]
  | cons b x ih =>
    rw [iid,iid,score_cons,odds_shift,ih]
    cases b <;> norm_num [pbit,odds] <;> ring

theorem prior_split (x : Word) : mix x = iid false x * (1+odds (score x))/2 := by
  rw [mix,ratio]
  ring

theorem posterior_identity (x : Word) :
    mix x * posterior (score x) = iid true x/2 := by
  rw [prior_split,posterior,ratio]
  have u := odds_pos (score x)
  field_simp

/-- The target is the next-head conditional, for every word (there are no null words). -/
theorem bayes (x : Word) : mix (x ++ [true]) = mix x * truth x := by
  rw [truth,curve,mul_add,← mul_div_assoc (mix x) (posterior (score x)) 2,posterior_identity]
  norm_num [mix,iid_cat,iid,pbit]
  ring

theorem true_probability (x : Word) : truth x = mix (x ++ [true]) / mix x := by
  rw [bayes,mul_div_cancel_left₀ _ ((mix_balance.2.1 x).ne')]

theorem curve_range (d : ℤ) : 1/4 < curve d ∧ curve d < 3/4 := by
  have p := odds_pos d
  have l : 0 < posterior d := div_pos p (by linarith)
  have u : posterior d < 1 := (div_lt_one (by linarith : 0 < 1+odds d)).mpr (by linarith)
  unfold curve
  constructor <;> linarith

theorem curve_valid (d : ℤ) : 0 ≤ curve d ∧ curve d ≤ 1 := by
  obtain ⟨l,r⟩ := curve_range d
  constructor <;> linarith

theorem curve_mono : Monotone curve := by
  intro x y h
  have p := odds_pos x
  have q := odds_pos y
  have i : odds x ≤ odds y := zpow_le_zpow_right₀ (by norm_num) h
  have j : posterior x ≤ posterior y := by
    apply (div_le_div_iff₀ (by linarith : 0 < 1+odds x) (by linarith : 0 < 1+odds y)).mpr
    linarith only [i]
  unfold curve
  linarith

theorem reflect (d : ℤ) : curve (-d) = 1-curve d := by
  have u : odds (-d) = (odds d)⁻¹ := zpow_neg _ _
  have p := odds_pos d
  rw [curve,curve,posterior,posterior,u]
  field_simp
  ring

end Needle

#print axioms Needle.coin_pos
#print axioms Needle.iid_pos
#print axioms Needle.iid_cat
#print axioms Needle.iid_balance
#print axioms Needle.mix_balance
#print axioms Needle.odds_pos
#print axioms Needle.odds_shift
#print axioms Needle.ratio
#print axioms Needle.prior_split
#print axioms Needle.posterior_identity
#print axioms Needle.bayes
#print axioms Needle.true_probability
#print axioms Needle.curve_range
#print axioms Needle.curve_valid
#print axioms Needle.curve_mono
#print axioms Needle.reflect
