import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A four-row complex frame for two pairs of projections. The threshold
is sharp for input pairs subject only to their Euclidean energies. -/
namespace M2PairFrame

inductive Row | pos | neg | imag | negImag
  deriving DecidableEq

def phase : Row → ℂ
  | .pos => 1
  | .neg => -1
  | .imag => Complex.I
  | .negImag => -Complex.I

noncomputable def mix (r : Row) (p q : ℂ) := (p+phase r*q)/2

noncomputable def cutoff (p q : ℂ) : ℝ :=
  (1-Real.sqrt 2/2)*(‖p‖^2+‖q‖^2)/4

private def axis (x y : ℝ) : Row → ℝ
  | .pos => x
  | .neg => -x
  | .imag => y
  | .negImag => -y

theorem unit_phase (r : Row) : ‖phase r‖ = 1 := by
  cases r <;> simp [phase]

theorem mix_upper (r : Row) (p q : ℂ) : ‖mix r p q‖ ≤ (‖p‖+‖q‖)/2 := by
  rw [mix, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [norm_mul,unit_phase] using norm_add_le p (phase r*q)

private theorem intensity (r : Row) (p q : ℂ) :
    4*‖mix r p q‖^2 = ‖p‖^2+‖q‖^2+
      axis (2*(p.re*q.re+p.im*q.im)) (2*(p.im*q.re-p.re*q.im)) r := by
  cases r <;> simp only [mix, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num, div_pow, Complex.sq_norm,
    phase, axis, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im] <;> ring

private theorem projections_disk (p q : ℂ) :
    (2*(p.re*q.re+p.im*q.im))^2 + (2*(p.im*q.re-p.re*q.im))^2
       ≤ (‖p‖^2+‖q‖^2)^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [sq_nonneg (p.re*p.re+p.im*p.im-(q.re*q.re+q.im*q.im))]

private theorem axes (x y : ℝ) {i j : Row} (hne : i ≠ j) :
    (axis x y i+axis x y j)^2 ≤ 2*(x^2+y^2) := by
  cases i <;> cases j <;> simp_all [axis] <;>
    nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

/-- Two distinct rows cannot both be strictly below the cutoff. -/
theorem at_most_one (p q : ℂ) {i j : Row}
    (hi : ‖mix i p q‖^2 < cutoff p q) (hj : ‖mix j p q‖^2 < cutoff p q) : i = j := by
  by_contra hne
  let x := 2*(p.re*q.re+p.im*q.im)
  let y := 2*(p.im*q.re-p.re*q.im)
  let E := ‖p‖^2+‖q‖^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hp : 0 ≤ Real.sqrt 2*E := mul_nonneg (Real.sqrt_nonneg _) hE
  have bound : axis x y i + axis x y j < -(Real.sqrt 2*E) := by
    have ai : 4*‖mix i p q‖^2 = E+axis x y i := intensity i p q
    have aj : 4*‖mix j p q‖^2 = E+axis x y j := intensity j p q
    change ‖mix i p q‖^2 < (1-Real.sqrt 2/2)*E/4 at hi
    change ‖mix j p q‖^2 < (1-Real.sqrt 2/2)*E/4 at hj
    linarith
  have hlt : Real.sqrt 2*E < -(axis x y i+axis x y j) := by linarith
  have hs := (sq_lt_sq₀ hp (hp.trans hlt.le)).mpr hlt
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), neg_sq] at hs
  have hd : x^2+y^2 ≤ E^2 := projections_disk p q
  linarith [axes x y hne]

private theorem except_one (p q : ℂ) :
    ∃ b : Row, ∀ i : Row, i ≠ b → cutoff p q ≤ ‖mix i p q‖^2 := by
  by_cases h : ∃ b : Row, ‖mix b p q‖^2 < cutoff p q
  · obtain ⟨b,hb⟩ := h
    refine ⟨b, fun i hi => le_of_not_gt (fun hbad => hi (at_most_one p q hbad hb))⟩
  · exact ⟨.pos, fun i _ => le_of_not_gt (fun hbad => h ⟨i,hbad⟩)⟩

private theorem two_spare (b c : Row) :
    ∃ i j : Row, i ≠ j ∧ i ≠ b ∧ i ≠ c ∧ j ≠ b ∧ j ≠ c := by
  cases b <;> cases c <;> first
    | exact ⟨.pos, .neg, by decide⟩
    | exact ⟨.pos, .imag, by decide⟩
    | exact ⟨.pos, .negImag, by decide⟩
    | exact ⟨.neg, .imag, by decide⟩
    | exact ⟨.neg, .negImag, by decide⟩
    | exact ⟨.imag, .negImag, by decide⟩

/-- At least two different combinations work for both specified queries. -/
theorem common_rows (p q p' q' : ℂ) :
    ∃ i j : Row, i ≠ j ∧
      (cutoff p q ≤ ‖mix i p q‖^2 ∧ cutoff p' q' ≤ ‖mix i p' q'‖^2) ∧
      (cutoff p q ≤ ‖mix j p q‖^2 ∧ cutoff p' q' ≤ ‖mix j p' q'‖^2) := by
  obtain ⟨b,hb⟩ := except_one p q
  obtain ⟨c,hc⟩ := except_one p' q'
  obtain ⟨i,j,hi,hib,hic,hjb,hjc⟩ := two_spare b c
  exact ⟨i,j,hi,⟨hb i hib,hc i hic⟩,⟨hb j hjb,hc j hjc⟩⟩

/-- Dropping the fourth row still leaves a jointly favorable candidate. -/
theorem three_suffice (p q p' q' : ℂ) :
    ∃ i : Row, i ≠ .negImag ∧ cutoff p q ≤ ‖mix i p q‖^2 ∧
      cutoff p' q' ≤ ‖mix i p' q'‖^2 := by
  obtain ⟨i,j,hij,hi,hj⟩ := common_rows p q p' q'
  by_cases hb : i = .negImag
  · exact ⟨j, fun he => hij (hb.trans he.symm), hj⟩
  · exact ⟨i,hb,hi⟩

private theorem easy_lower {p q : ℂ} {i : Row} {a : ℝ} (ha : 0 ≤ a)
    (h : a/2 ≤ max ‖p‖ ‖q‖) (hc : cutoff p q ≤ ‖mix i p q‖^2) :
    a/8 ≤ ‖mix i p q‖ := by
  have hT : (a/2)^2 ≤ ‖p‖^2+‖q‖^2 := by
    rcases le_max_iff.mp h with hp | hq
    · nlinarith [(sq_le_sq₀ (show 0 ≤ a/2 by positivity) (norm_nonneg p)).mpr hp, sq_nonneg ‖q‖]
    · nlinarith [(sq_le_sq₀ (show 0 ≤ a/2 by positivity) (norm_nonneg q)).mpr hq, sq_nonneg ‖p‖]
  have hr : Real.sqrt 2 ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have ht : 0 ≤ ‖p‖^2+‖q‖^2 := by positivity
  have hm := mul_nonneg (sub_nonneg.mpr hr) ht
  unfold cutoff at hc
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith only [hT, hc, hm]

/-- With each input pair having a row of modulus at least a/2, the
same choice among the first three mixed rows has modulus ≥a/8 twice. -/
theorem shared_lower {a : ℝ} (ha : 0 ≤ a) (p q p' q' : ℂ)
    (h : a/2 ≤ max ‖p‖ ‖q‖) (h' : a/2 ≤ max ‖p'‖ ‖q'‖) :
    ∃ i : Row, i ≠ .negImag ∧ a/8 ≤ ‖mix i p q‖ ∧ a/8 ≤ ‖mix i p' q'‖ := by
  obtain ⟨i,hi,h₁,h₂⟩ := three_suffice p q p' q'
  exact ⟨i,hi,easy_lower ha h h₁,easy_lower ha h' h₂⟩

/-- Sharpness for two arbitrary input pairs (not a physical-source claim).
The two energies are both four. Every row meets the cutoff with equality
on at least one pair, so the shared threshold cannot be increased. -/
theorem sharp (i : Row) :
    let p : ℂ := (Real.sqrt 2 : ℝ)
    let q : ℂ := ⟨1,1⟩
    (‖p‖^2+‖q‖^2=4 ∧ ‖p‖^2+‖-q‖^2=4) ∧
    (‖mix i p q‖^2 = cutoff p q ∨ ‖mix i p (-q)‖^2 = cutoff p (-q)) := by
  dsimp only
  let p : ℂ := (Real.sqrt 2 : ℝ)
  let q : ℂ := ⟨1,1⟩
  have e : ‖p‖^2+‖q‖^2=4 := by
    simp only [p,q,Complex.sq_norm, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have e' : ‖p‖^2+‖-q‖^2=4 := by simpa only [norm_neg] using e
  change _ ∧ (‖mix i p q‖^2 = cutoff p q ∨ ‖mix i p (-q)‖^2 = cutoff p (-q))
  refine ⟨⟨e,e'⟩,?_⟩
  have h := intensity i p q
  have h' := intensity i p (-q)
  rw [e] at h
  rw [e'] at h'
  simp only [cutoff,e,e']
  cases i <;> simp [axis,p,q] at h h' <;> first | left; linarith | right; linarith

#print axioms unit_phase
#print axioms mix_upper
#print axioms at_most_one
#print axioms common_rows
#print axioms three_suffice
#print axioms shared_lower
#print axioms sharp
end M2PairFrame
