import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SparseBridge

abbrev Matrix := Fin 2 → Fin 2 → ℝ

def RankOneBox (m : Matrix) : Prop :=
  ∃ (r s : Fin 2 → ℝ), (∀ i, |r i| ≤ 1) ∧ (∀ j, |s j| ≤ 1) ∧
    ∀ i j, m i j = r i*s j

def cell (a x h b : ℝ) : Matrix :=
  fun i j => if i=0 then (if j=0 then a else x) else (if j=0 then h else b)

set_option linter.unnecessarySimpa false in
theorem all_minors (m : Matrix) (h : m 0 0*m 1 1 = m 0 1*m 1 0)
    (i k j l : Fin 2) : m i j*m k l = m i l*m k j := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    first | rfl | exact h | exact h.symm | simpa [mul_comm] using h | simpa [mul_comm] using h.symm

/-- Split at a largest-magnitude entry; this also realizes arbitrary signs. -/
theorem factor_bounded_matrix (m : Matrix) (h : m 0 0*m 1 1 = m 0 1*m 1 0)
    (hb : ∀ i j, |m i j|≤1) : RankOneBox m := by
  obtain ⟨p, _, hp⟩ := (Finset.univ : Finset (Fin 2 × Fin 2)).exists_max_image
    (fun p => |m p.1 p.2|) Finset.univ_nonempty
  have hm (i j : Fin 2) : |m i j|≤|m p.1 p.2| := hp (i,j) (Finset.mem_univ _)
  by_cases hz : m p.1 p.2=0
  · refine ⟨fun _ => 0, fun _ => 0, by simp, by simp, fun i j => ?_⟩
    have he : |m i j| = 0 := le_antisymm ((hm i j).trans_eq (by rw [hz, abs_zero])) (abs_nonneg _)
    simpa using abs_eq_zero.mp he
  · refine ⟨fun i => m i p.2, fun j => m p.1 j / m p.1 p.2,
      fun i => hb i p.2, fun j => ?_, fun i j => ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hz), one_mul]
      exact hm p.1 j
    · rw [← mul_div_assoc, eq_div_iff hz]
      exact all_minors m h i p.1 j p.2

theorem factor_implies_minor (m : Matrix) (h : RankOneBox m) :
    m 0 0*m 1 1 = m 0 1*m 1 0 := by
  obtain ⟨r,s,_,_,h⟩ := h
  simp only [h]
  ring

theorem factor_implies_unit (m : Matrix) (h : RankOneBox m) (i j : Fin 2) :
    |m i j| ≤ 1 := by
  obtain ⟨r,s,hr,hs,h⟩ := h
  rw [h,abs_mul]
  exact (mul_le_mul (hr i) (hs j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem exact_cell_conditions (a x h b : ℝ) :
    RankOneBox (cell a x h b) ↔
      a*b=x*h ∧ |a|≤1 ∧ |x|≤1 ∧ |h|≤1 ∧ |b|≤1 := by
  constructor
  · intro f
    exact ⟨by simpa [cell] using factor_implies_minor _ f,
      by simpa [cell] using factor_implies_unit _ f 0 0,
      by simpa [cell] using factor_implies_unit _ f 0 1,
      by simpa [cell] using factor_implies_unit _ f 1 0,
      by simpa [cell] using factor_implies_unit _ f 1 1⟩
  · rintro ⟨hd,ha,hx,hh,hb⟩
    apply factor_bounded_matrix
    · simpa [cell] using hd
    · intro i j
      fin_cases i <;> fin_cases j <;> first | simpa [cell] using ha | simpa [cell] using hx | simpa [cell] using hh | simpa [cell] using hb

/-- Sharp signed support of the held-out test bridge when the two old
diagonal residuals are nonzero. There is no additional hidden constraint. -/
theorem exact_bridge_support (a b h : ℝ) (ha : |a|≤1) (hb : |b|≤1)
    (hn : a*b≠0) :
    (∃ x, RankOneBox (cell a x h b)) ↔ |a*b|≤|h| ∧ |h|≤1 := by
  constructor
  · rintro ⟨x,f⟩
    rcases (exact_cell_conditions a x h b).1 f with ⟨he,_,hx,hh,_⟩
    exact ⟨by rw [he,abs_mul]; exact (mul_le_mul_of_nonneg_right hx (abs_nonneg h)).trans_eq (one_mul _), hh⟩
  · rintro ⟨hlo,hhi⟩
    have hh : h≠0 := by
      intro he
      have hpos : 0 < |a*b| := abs_pos.mpr hn
      exact (not_le_of_gt hpos) (by simpa only [he, abs_zero] using hlo)
    refine ⟨a*b/h, (exact_cell_conditions ..).2 ⟨?_,ha,?_,hhi,hb⟩⟩
    · field_simp
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hh), one_mul]
      exact hlo

theorem zero_diagonal_unresolved (a b x : ℝ) (ha : |a|≤1) (hb : |b|≤1)
    (he : a*b=0) (hx : |x|≤1) : RankOneBox (cell a x 0 b) :=
  (exact_cell_conditions ..).2 ⟨by simpa using he, ha,hx,by simp,hb⟩

def support (a v : ℝ) : Prop := a≤|v| ∧ |v|≤1

noncomputable def radius (a η : ℝ) : ℝ :=
  if a≤η then 1 else a/2*(1/a-1/min 1 (a+2*η))

/-- A common receipt exists exactly when the two true bridge scalars are
within two of the stated additive error radii. -/
theorem shared_report (η p q : ℝ) :
    (∃ y, |y-p|≤η ∧ |y-q|≤η) ↔ |p-q|≤2*η := by
  constructor
  · rintro ⟨y,hp,hq⟩
    have ap := abs_le.mp hp
    have aq := abs_le.mp hq
    exact abs_le.mpr (by constructor <;> linarith [ap.1,ap.2,aq.1,aq.2])
  · intro h
    have a := abs_le.mp h
    refine ⟨(p+q)/2, abs_le.mpr ?_,abs_le.mpr ?_⟩ <;>
      constructor <;> linarith [a.1,a.2]

theorem reciprocal_span_positive (a η u v : ℝ) (a0 : 0<a) (en : 0≤η)
    (au : a≤u) (uv : u≤v) (vb : v≤1) (h : v-u≤2*η) :
    1/u-1/v ≤ 1/a-1/min 1 (a+2*η) := by
  have u0 : 0<u := lt_of_lt_of_le a0 au
  have v0 : 0<v := u0.trans_le uv
  have aE : 0<a+2*η := by linarith
  have uE : 0<u+2*η := by linarith
  have temp₁ : 1/u - 1/v ≤ 1/a - 1 := by
    have a1 : 1/u≤1/a := one_div_le_one_div_of_le a0 au
    have a2 : 1≤1/v := by simpa only [div_one] using one_div_le_one_div_of_le v0 vb
    linarith
  have temp₂ : 1/u - 1/v ≤ 1/a - 1/(a+2*η) := by
    have hi : 1/(u+2*η)≤1/v := one_div_le_one_div_of_le v0 (by linarith)
    have eu : 1/u-1/(u+2*η)=2*η/(u*(u+2*η)) := by field_simp; ring
    have ea : 1/a-1/(a+2*η)=2*η/(a*(a+2*η)) := by field_simp; ring
    have hprod : a*(a+2*η)≤u*(u+2*η) :=
      mul_le_mul au (by linarith) (by linarith) (le_of_lt u0)
    have hi2 : (2*η)/(u*(u+2*η)) ≤ (2*η)/(a*(a+2*η)) :=
      div_le_div_of_nonneg_left (by linarith) (mul_pos a0 aE) hprod
    linarith
  by_cases he : a+2*η≤1
  · simpa [min_eq_right he] using temp₂
  · have hp : 1≤a+2*η := by linarith
    simpa [min_eq_left hp] using temp₁

theorem positive_pair_cap (a η p q : ℝ) (a0 : 0<a) (en : 0≤η)
    (ap : a≤p) (aq : a≤q) (bp : p≤1) (bq : q≤1) (hpq : |p-q|≤2*η) :
    |a/p-a/q| ≤ a*(1/a-1/min 1 (a+2*η)) := by
  have hp : 0<p := a0.trans_le ap
  have hq : 0<q := a0.trans_le aq
  rcases le_total p q with he | he
  · have hdiff : 0≤1/p-1/q := sub_nonneg.mpr (one_div_le_one_div_of_le hp he)
    have span := reciprocal_span_positive a η p q a0 en ap he bq (by
      have l := (abs_le.mp hpq).1
      linarith)
    have fact : a/p-a/q = a*(1/p-1/q) := by ring
    rw [fact, abs_of_nonneg (mul_nonneg a0.le hdiff)]
    exact mul_le_mul_of_nonneg_left span a0.le
  · have hdiff : 0≤1/q-1/p := sub_nonneg.mpr (one_div_le_one_div_of_le hq he)
    have span := reciprocal_span_positive a η q p a0 en aq he bp (by
      have l := (abs_le.mp hpq).2
      linarith)
    rw [abs_sub_comm (a/p) (a/q)]
    have fact : a/q-a/p = a*(1/q-1/p) := by ring
    rw [fact, abs_of_nonneg (mul_nonneg a0.le hdiff)]
    exact mul_le_mul_of_nonneg_left span a0.le

theorem diameter_upper (a η p q : ℝ) (ha : 0<a) (en : 0≤η)
    (pOk : support a p) (qOk : support a q) (hc : |p-q|≤2*η) :
    |a/p-a/q|≤2*radius a η := by
  by_cases wide : a≤η
  · have cp : |a/p|≤1 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ (ha.trans_le pOk.1), one_mul]
      exact pOk.1
    have cq : |a/q|≤1 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ (ha.trans_le qOk.1), one_mul]
      exact qOk.1
    have tri : |a/p-a/q| ≤ |a/p| + |a/q| := by
      simpa using abs_sub_le (a/p) 0 (a/q)
    simp [radius,wide]
    linarith [tri,cp,cq]
  · change (a ≤ |p| ∧ |p| ≤ 1) at pOk
    change (a ≤ |q| ∧ |q| ≤ 1) at qOk
    have hscale : 2 * radius a η = a*(1/a-1/min 1 (a+2*η)) := by
      simp only [radius,wide,ite_false]
      ring
    rw [hscale]
    have con := abs_le.mp hc
    by_cases pn : 0≤p <;> by_cases qn : 0≤q
    · exact positive_pair_cap a η p q ha en
        (by simpa [abs_of_nonneg pn] using pOk.1)
        (by simpa [abs_of_nonneg qn] using qOk.1)
        (by simpa [abs_of_nonneg pn] using pOk.2)
        (by simpa [abs_of_nonneg qn] using qOk.2) hc
    · rw [abs_of_nonneg pn] at pOk
      rw [abs_of_nonpos (le_of_not_ge qn)] at qOk
      exact False.elim (wide (by linarith [con.2,pOk.1,qOk.1]))
    · rw [abs_of_nonpos (le_of_not_ge pn)] at pOk
      rw [abs_of_nonneg qn] at qOk
      exact False.elim (wide (by linarith [con.1,pOk.1,qOk.1]))
    · have hs : |(-p)-(-q)| = |p-q| := by
        have h : -p - -q = -(p-q) := by ring
        rw [h,abs_neg]
      rw [← hs] at hc
      have h := positive_pair_cap a η (-p) (-q) ha en
        (by simpa [abs_of_nonpos (le_of_not_ge pn)] using pOk.1)
        (by simpa [abs_of_nonpos (le_of_not_ge qn)] using qOk.1)
        (by simpa [abs_of_nonpos (le_of_not_ge pn)] using pOk.2)
        (by simpa [abs_of_nonpos (le_of_not_ge qn)] using qOk.2) hc
      rw [div_neg,div_neg,neg_sub_neg,abs_sub_comm] at h
      exact h

theorem diameter_achieved (a η : ℝ) (ha : 0<a) (hb : a≤1) (en : 0≤η) :
    ∃ p q, support a p ∧ support a q ∧ (∃ y, |y-p|≤η ∧ |y-q|≤η) ∧
      |a/p-a/q| = 2*radius a η := by
  have hna : a≠0 := ne_of_gt ha
  by_cases wide : a≤η
  · refine ⟨a,-a,?_,?_,⟨0,?_,?_⟩,?_⟩
    · simp [support,abs_of_pos ha,hb]
    · simp [support,abs_of_pos ha,hb]
    · simpa [abs_of_pos ha] using wide
    · simpa [abs_of_pos ha] using wide
    · simp [radius,wide,hna]
      norm_num
  · let b := min 1 (a+2*η)
    have hab : a≤b := le_min hb (by linarith)
    have hpos : 0<b := ha.trans_le hab
    have hbc : b≤1 := min_le_left _ _
    have hbd : b≤a+2*η := min_le_right _ _
    refine ⟨a,b,?_,?_,(shared_report η a b).2 ?_,?_⟩
    · simp [support,abs_of_pos ha,hb]
    · simp [support,abs_of_pos hpos,hab,hbc]
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have hn : 0≤1/a-1/b := sub_nonneg.mpr (one_div_le_one_div_of_le ha hab)
      have hf : a/a-a/b = a*(1/a-1/b) := by ring
      rw [hf,abs_of_nonneg (mul_nonneg ha.le hn)]
      simp only [radius,wide,ite_false]
      change a*(1/a-1/b) = 2*(a/2*(1/a-1/b))
      ring

theorem bridge_ratio_feasible (a b h : ℝ) (ha : |a|≤1) (hb : |b|≤1)
    (hn : a*b≠0) (hs : support |a*b| h) :
    RankOneBox (cell a (a*b/h) h b) := by
  have hp : 0 < |h| := (abs_pos.mpr hn).trans_le hs.1
  have hz : h≠0 := abs_pos.mp hp
  apply (exact_cell_conditions ..).2
  refine ⟨by field_simp,ha,?_,hs.2,hb⟩
  rw [abs_div, div_le_iff₀ hp,one_mul]
  exact hs.1

theorem signed_ratio_gap (k p q : ℝ) :
    |k/p-k/q| = abs (|k|/p-|k|/q) := by
  have left : k/p-k/q = k*(1/p-1/q) := by ring
  have right : |k|/p-|k|/q = |k| * (1/p-1/q) := by ring
  rw [left,right,abs_mul,abs_mul,abs_abs]

theorem both_physical_worlds_achieve (a b η : ℝ) (ha : |a|≤1) (hb : |b|≤1)
    (hn : a*b≠0) (en : 0≤η) :
    ∃ p q y, RankOneBox (cell a (a*b/p) p b) ∧ RankOneBox (cell a (a*b/q) q b) ∧
      |y-p|≤η ∧ |y-q|≤η ∧ |a*b/p-a*b/q|=2*radius |a*b| η := by
  have hp : |a*b|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg b) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨p,q,h₁,h₂,⟨y,hy,hz⟩,hval⟩ := diameter_achieved |a*b| η (abs_pos.mpr hn) hp en
  exact ⟨p,q,y,bridge_ratio_feasible a b p ha hb hn h₁,
    bridge_ratio_feasible a b q ha hb hn h₂,hy,hz,(signed_ratio_gap ..).trans hval⟩

theorem output_radius_at_least_half_gap (p q answer R : ℝ) (h : |p-q|=2*R) :
    R ≤ |answer-p| ∨ R ≤ |answer-q| := by
  by_contra! hn
  have tri := abs_sub_le p answer q
  rw [abs_sub_comm p answer] at tri
  linarith [hn.1,hn.2]

inductive CrossEdge {L R : Type*} (e : L → R → Prop) : L ⊕ R → L ⊕ R → Prop
  | lr (i : L) (j : R) : e i j → CrossEdge e (.inl i) (.inr j)
  | rl (i : L) (j : R) : e i j → CrossEdge e (.inr j) (.inl i)

noncomputable def scale {L R : Type*} (r rp : L → ℝ) (s sp : R → ℝ) :
    L ⊕ R → ℝ
  | .inl i => rp i / r i
  | .inr j => s j / sp j

theorem stable_on_arc {L R : Type*} (e : L → R → Prop) (r rp : L → ℝ) (s sp : R → ℝ)
    (he : ∀ i j, e i j → (r i*s j≠0 ∧ r i*s j=rp i*sp j))
    {u v : L ⊕ R} (arc : CrossEdge e u v) :
    scale r rp s sp u = scale r rp s sp v := by
  have hi (i j) (h : e i j) : rp i / r i = s j / sp j := by
    obtain ⟨hn,heq⟩ := he i j h
    have hr := (mul_ne_zero_iff.mp hn).1
    have hs := (mul_ne_zero_iff.mp (heq ▸ hn)).2
    apply (div_eq_div_iff hr hs).2
    simpa [mul_comm] using heq.symm
  cases arc with
  | lr i j h => exact hi i j h
  | rl i j h => exact (hi i j h).symm

theorem active_connected_prediction {L R : Type*} (e : L → R → Prop)
    (r rp : L → ℝ) (s sp : R → ℝ)
    (he : ∀ i j, e i j → (r i*s j≠0 ∧ r i*s j=rp i*sp j))
    (i : L) (j : R) (hr : r i≠0) (hs : sp j≠0)
    (path : Relation.ReflTransGen (CrossEdge e) (.inl i) (.inr j)) :
    r i*s j=rp i*sp j := by
  have propagate : ∀ {v : L ⊕ R}, Relation.ReflTransGen (CrossEdge e) (.inl i) v →
      scale r rp s sp (.inl i) = scale r rp s sp v := by
    intro v p
    induction p with
    | refl => rfl
    | tail h1 h2 ih => exact ih.trans (stable_on_arc e r rp s sp he h2)
  have eq := (div_eq_div_iff hr hs).1 (propagate path)
  simpa only [mul_comm] using eq.symm

def flipIf (mask : Bool) (x : ℝ) : ℝ := if mask then -x else x

theorem cut_flip_preserves_observation (a b : Bool) (x y : ℝ)
    (h : a=b ∨ x*y=0) : flipIf a x * flipIf b y = x*y := by
  rcases h with rfl | h
  · cases a <;> simp [flipIf]
  · rcases mul_eq_zero.mp h with h | h
    · subst x; cases a <;> simp [flipIf]
    · subst y; cases b <;> simp [flipIf]

theorem cut_flip_differs_across (a b : Bool) (x y : ℝ)
    (h : a≠b) (hn : x*y≠0) : flipIf a x * flipIf b y ≠ x*y := by
  cases a <;> cases b <;> simp [flipIf] at h ⊢
  all_goals
    intro e
    exact hn (by linarith)

theorem zero_edge_certifies (x y : ℝ) (h : x*y=0) (hx : x≠0) : y=0 :=
  (mul_eq_zero.mp h).resolve_left hx

theorem zero_diagonal_nonzero_bridge (a b x h : ℝ)
    (old : a*b=0) (hn : h≠0) (fit : RankOneBox (cell a x h b)) : x=0 := by
  have hc := (exact_cell_conditions ..).1 fit
  apply (mul_eq_zero.mp (hc.1.symm.trans old)).resolve_right hn

theorem scale_product (r s t : ℝ) (nt : t≠0) : (t*r)*(s/t)=r*s := by
  field_simp

theorem preserves_bound_under_component_sign (mask : Bool) (x : ℝ) :
    |flipIf mask x| = |x| := by
  cases mask <;> simp [flipIf]

theorem one_half_example :
    radius (1/4) 0 = 0 ∧ radius (1/4) (1/8) = 1/4 ∧ radius (1/4) (1/4) = 1 := by
  norm_num [radius,min_def]

theorem unstructured_box (a x h b : ℝ) (ha : |a|≤1) (hx : |x|≤1)
    (hh : |h|≤1) (hb : |b|≤1) : ∀ i j, |cell a x h b i j|≤1 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | simpa [cell] using ha | simpa [cell] using hx | simpa [cell] using hh |
      simpa [cell] using hb

#print axioms all_minors
#print axioms factor_bounded_matrix
#print axioms factor_implies_minor
#print axioms factor_implies_unit
#print axioms exact_cell_conditions
#print axioms exact_bridge_support
#print axioms zero_diagonal_unresolved
#print axioms shared_report
#print axioms reciprocal_span_positive
#print axioms positive_pair_cap
#print axioms diameter_upper
#print axioms diameter_achieved
#print axioms bridge_ratio_feasible
#print axioms signed_ratio_gap
#print axioms both_physical_worlds_achieve
#print axioms output_radius_at_least_half_gap
#print axioms stable_on_arc
#print axioms active_connected_prediction
#print axioms cut_flip_preserves_observation
#print axioms cut_flip_differs_across
#print axioms zero_edge_certifies
#print axioms zero_diagonal_nonzero_bridge
#print axioms scale_product
#print axioms preserves_bound_under_component_sign
#print axioms one_half_example
#print axioms unstructured_box

end SparseBridge
