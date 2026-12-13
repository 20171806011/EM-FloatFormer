import Neutral
noncomputable section
namespace Marginal

variable {p : ℕ} {x u c : ℝ}

theorem load_zero (hp : 0 < p) (hc : 0 < c) : (loadAt p c 0)^p=c := by
  have h := phi_law hp (show 0 < 1/c by positivity)
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff hc.ne',one_mul] at h
  simpa [loadAt,zero_pow hp.ne'] using h

theorem load_from_floor (hp : 2 ≤ p) (h : 1/4 ≤ c) (cc : c ≤ 1/2)
    (hx : 0 < x) (x1 : x ≤ 1) :
    loadAt p c 0 ≤ loadAt p c x ∧ loadAt p c 0 ≤ 1 ∧
      loadAt p c x-loadAt p c 0 ≤ 2*x/3 := by
  have pp : 0 < p := by omega
  let a := loadAt p c 0
  let b := loadAt p c x
  have a0 : 0 < a := phi_pos _ _
  have b0 : 0 < b := phi_pos _ _
  have ea : a^p=c := load_zero pp (by linarith)
  have eb : b^p=x^p/2+c := load_pow pp (by linarith) hx
  have g : a ≤ b :=
    le_of_pow_le_pow_left₀ pp.ne' b0.le (by linarith [pow_pos hx p])
  have low : 1/2 ≤ a := by
    have t := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hp
    exact le_of_pow_le_pow_left₀ pp.ne' a0.le (by linarith)
  refine ⟨g,le_of_pow_le_pow_left₀ pp.ne' zero_le_one
    (show a^p ≤ (1:ℝ)^p by rw [one_pow]; linarith),?_⟩
  change b-a ≤ _
  rcases le_total b x with k|k
  · linarith
  have w (s : ℝ) : s^(p-1)*s = s^p := by rw [← pow_succ,show p-1+1=p by omega]
  have i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0.le g (p-1)) a0.le
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le k (p-1)) hx.le
  rw [w a] at i
  rw [w x] at j
  apply le_of_mul_le_mul_left _ (pow_pos b0 (p-1))
  linarith [w b,pow_pos hx p]

theorem load_distance (hp : 2 ≤ p) (h : 1/4 ≤ c) (cc : c ≤ 1/2)
    (hu : 0 ≤ u) (u1 : u ≤ 1) (hx : 0 < x) (x1 : x ≤ 1) :
    |loadAt p c u-loadAt p c x| ≤ 2*|u-x|/3 := by
  have pp : 0 < p := by omega
  rcases eq_or_lt_of_le hu with e|e
  · subst u
    obtain ⟨z,_,a⟩ := load_from_floor hp h cc hx x1
    rw [abs_of_nonpos (sub_nonpos.mpr z),abs_of_nonpos (sub_nonpos.mpr hx.le)]
    linarith
  rcases le_total u x with z|z
  · obtain ⟨i,_,j⟩ := load_bounds pp h cc e z x1
    rw [abs_of_nonpos (sub_nonpos.mpr i),abs_of_nonpos (sub_nonpos.mpr z)]
    linarith
  obtain ⟨i,_,j⟩ := load_bounds pp h cc hx z u1
  rwa [abs_of_nonneg (sub_nonneg.mpr i),abs_of_nonneg (sub_nonneg.mpr z)]

variable (K : Tuning)

theorem reload_plan (h : 1/4 ≤ c) (cc : c ≤ 1/2) (i : Register K) :
    ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 →
      avg μ (fun j => bank K j (loadAt K.p c x)) ≤ 2/3*bank K i x+K.δ^2/3 := by
  obtain ⟨z,y⟩ := report_bounds K i
  have m : loadAt K.p c (report K i) ≤ 1 := by
    rcases eq_or_lt_of_le z with e|e
    · rw [← e]
      exact (load_from_floor K.dim h cc zero_lt_one le_rfl).2.1
    exact (load_bounds (dim_pos K) h cc e le_rfl y).2.1
  obtain ⟨j,g⟩ := start_at K (show 0 < loadAt K.p c (report K i) from phi_pos _ _) m
  refine ⟨atom j,?_⟩
  intro x hx x1
  rw [at_atom]
  have ok := (load_bounds (dim_pos K) h cc hx le_rfl x1).2.1
  have v := (g _ ok).trans
    (escrow_small K _ (abs_nonneg _) (load_distance K.dim h cc z y hx x1))
  linarith [bank_covers K i x1]

def slope : Input → ℝ
  | .idle | .more => 1
  | .lo | .hi => 2/3

theorem homogeneous_choice (l : Input) (i : Register K) :
    ∃ μ : Dist (Register K), ∀ x, 0 < x → x ≤ 1 →
      avg μ (fun j => bank K j (system K.p 0 l x)) ≤
        slope l*bank K i x+(1-slope l)*K.δ^2 := by
  cases l with
  | idle => simpa [system,slope] using neutral_plan K i
  | more => simpa [system,slope] using neutral_plan K i
  | lo =>
    obtain ⟨μ,h⟩ := reload_plan K le_rfl (by norm_num) i
    exact ⟨μ,fun x a b => by rw [system,slope]; linarith [h x a b]⟩
  | hi =>
    obtain ⟨μ,h⟩ := reload_plan K (by norm_num) le_rfl i
    exact ⟨μ,fun x a b => by rw [system,slope]; linarith [h x a b]⟩

theorem average_control :
    ∃ C : Private (Register K), sameAnswers C ∧ admissibleRisk K.p K.δ C := by
  obtain ⟨i,initial⟩ := start_at K zero_lt_one le_rfl
  choose kernel h using homogeneous_choice K
  let C : Private (Register K) := {
    root := atom i
    step := kernel
    stop := fun j => atCenter (report K j) }
  have x0 (w : Word) : 0 < world K.p w := phi_pos _ _
  have x1 (w : Word) : world K.p w ≤ 1 :=
    phi_cap (dim_pos K) (age_one _ le_rfl _)
  have control (w : Word) :
      avg (runLaw C w) (fun j => bank K j (world K.p w)) ≤ K.δ^2 := by
    induction w with
    | nil =>
      change avg (atom i) (fun j => bank K j (phi K.p 1)) ≤ _
      rw [phi_one (dim_pos K),at_atom]
      have g := initial 1 le_rfl
      rw [sub_self,abs_zero] at g
      unfold escrow tolAt at g
      linarith [area K,sq_nonneg K.δ]
    | cons l w ih =>
      have z : world K.p (l::w) = system K.p 0 l (world K.p w) :=
        physical_rule (dim_pos K) le_rfl w l
      rw [runLaw,at_evolve,z]
      have b := avg_mono (runLaw C w) (fun i => h l i _ (x0 w) (x1 w))
      rw [avg_add,avg_mul,avg_const] at b
      have pos : 0 ≤ slope l := by cases l <;> norm_num [slope]
      exact b.trans (by linarith [mul_le_mul_of_nonneg_left ih pos])
  refine ⟨C,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_⟩
  intro w
  have point (j : Register K) :
      excess (C.stop j) (world K.p w) ≤ bank K j (world K.p w) := by
    change excess (atCenter (report K j)) _ ≤ _
    rw [center_risk]
    obtain ⟨z,u⟩ := report_bounds K j
    exact (chord_bounds z u (x0 w).le (x1 w)).2.trans (bank_covers K _ (x1 w))
  have e := (avg_mono (runLaw C w) point).trans (control w)
  rw [mean_raw] at e
  linarith

theorem private_realization {δ : ℝ} (hp : 2 ≤ p) (hd : 0 < δ) (u : δ < 1) :
    ∃ M : Type, ∃ inst : Fintype M, ∃ C : @Private M inst,
      sameAnswers C ∧ admissibleRisk p δ C ∧
      (@Fintype.card M inst:ℝ) ≤ (69+512*p)*targetSize p δ := by
  let D := Tuning.mk p δ hp hd u
  obtain ⟨C,h,r⟩ := average_control D
  exact ⟨Register D,inferInstance,C,h,r,register_count D⟩

end Marginal
#print axioms Marginal.load_zero
#print axioms Marginal.load_from_floor
#print axioms Marginal.load_distance
#print axioms Marginal.reload_plan
#print axioms Marginal.homogeneous_choice
#print axioms Marginal.average_control
#print axioms Marginal.private_realization
