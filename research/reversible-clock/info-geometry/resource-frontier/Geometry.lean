import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ResourceGeometry

noncomputable section

structure Use where
  time : ℝ
  peak : ℕ
  clears : ℕ
  energy : ℝ

def seq (p q : Use) : Use :=
  ⟨p.time+q.time, max p.peak q.peak, p.clears+q.clears, p.energy+q.energy⟩

def neutral : Use := ⟨0,0,0,0⟩

theorem seq_assoc (p q r : Use) : seq (seq p q) r = seq p (seq q r) := by
  simp [seq,add_assoc,max_assoc]

theorem seq_neutral (p : Use) : seq p neutral = p ∧ seq neutral p = p := by
  cases p
  simp [seq,neutral]

def improves (a b : Use) : Prop :=
  a.time≤b.time ∧ a.peak≤b.peak ∧ a.clears≤b.clears ∧ a.energy≤b.energy

theorem seq_mono {a b c d : Use} (h1 : improves a b) (h2 : improves c d) :
    improves (seq a c) (seq b d) := by
  rcases h1 with ⟨ht,hp,hc,he⟩
  rcases h2 with ⟨ht',hp',hc',he'⟩
  exact ⟨add_le_add ht ht',max_le_max hp hp',add_le_add hc hc',add_le_add he he'⟩

theorem max_cap_exact (p q : Use) (M : ℕ) :
    (seq p q).peak ≤ M ↔ p.peak ≤ M ∧ q.peak ≤ M :=
  max_le_iff

-- Half the priced route squared coefficient (drop common factor 4).
def lineA (u : ℝ) := 2*(7+u)
def lineB (u : ℝ) := (49/12)*(3+u)
def lineC (u : ℝ) := 8*(1+u)

theorem hidden_affine (u : ℝ) :
    lineB u = (2*lineA u+lineC u)/3+(3+u)/12 := by
  unfold lineA lineB lineC
  ring

theorem hidden_strict (u : ℝ) (hu : 0≤u) :
    min (lineA u) (lineC u) < lineB u := by
  rw [hidden_affine]
  have h1 := min_le_left (lineA u) (lineC u)
  have h2 := min_le_right (lineA u) (lineC u)
  linarith

theorem hidden_priced (u : ℝ) (hu : 0≤u) :
    min (2*Real.sqrt (lineA u)) (2*Real.sqrt (lineC u)) <
      2*Real.sqrt (lineB u) := by
  have h := hidden_strict u hu
  rcases le_total (lineA u) (lineC u) with hA | hC
  · have nA : 0≤lineA u := by unfold lineA; linarith
    have h' := Real.sqrt_lt_sqrt nA (by simpa [min_eq_left hA] using h)
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have nC : 0≤lineC u := by unfold lineC; linarith
    have h' := Real.sqrt_lt_sqrt nC (by simpa [min_eq_right hC] using h)
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem square_cost (w a t : ℝ) (ht : t ≠ 0) :
    w*a^2/t + w*t - 2*w*a = w*(t-a)^2/t := by
  field_simp; ring

-- A three-edge weighted Cauchy inequality, from exact completion of squares.
theorem cauchy_three (x y z a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (x+y+z)^2/(a+b+c) ≤ x^2/a+y^2/b+z^2/c := by
  let s := (x+y+z)/(a+b+c)
  have h1 : 0≤a*(x/a-s)^2 := mul_nonneg (le_of_lt ha) (sq_nonneg _)
  have h2 : 0≤b*(y/b-s)^2 := mul_nonneg (le_of_lt hb) (sq_nonneg _)
  have h3 : 0≤c*(z/c-s)^2 := mul_nonneg (le_of_lt hc) (sq_nonneg _)
  have id : x^2/a+y^2/b+z^2/c-(x+y+z)^2/(a+b+c) =
      a*(x/a-s)^2+b*(y/b-s)^2+c*(z/c-s)^2 := by
    dsimp [s]
    have hsum : a+b+c≠0 := by positivity
    field_simp; ring
  linarith

theorem gapA (T : ℝ) (hd : T≤3) :
    (1:ℝ)/6 ≤ (3-T)+(2/3)*(T-5/2)^2 := by
  nlinarith [sq_nonneg (T-3)]

theorem gapC (T : ℝ) (hd : T≤3) :
    (2:ℝ)/3 ≤ (3-T)+(2/3)*(T-4)^2 := by
  nlinarith [sq_nonneg (T-3)]

theorem exact_witness_arithmetic :
    ((15:ℚ)/2 + 13/2)+(8+7)+(49/12+3) = 36+1/12 ∧
    (36:ℚ)+1/12 < 36+1/6 ∧
    (2*(73/2)+35)/3 = (36:ℚ) ∧ (2*(5/2)+4)/3 = (3:ℚ) := by norm_num

theorem late_budget (E U p T D : ℝ) (hD : 0<D) (hT : D≤T)
    (hEU : E≤U) (hp : U/D≤p) :
    (T/D)*E ≤ E+p*(T-D) := by
  have hpd : E≤p*D := le_trans hEU ((div_le_iff₀ hD).1 hp)
  have hprod := mul_le_mul_of_nonneg_right hpd (sub_nonneg.mpr hT)
  apply (le_of_mul_le_mul_right ?_ hD)
  have hh : ((T/D)*E)*D = T*E := by field_simp
  rw [hh]
  nlinarith only [hprod]

theorem compression (X Y F q : ℝ) (hp : 0<q) (hq : q≤1) (hY : 0≤Y) (hF : 0≤F) :
    X/q+q*Y+F ≤ (X+Y+F)/q := by
  have hq2 : q*q≤1 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hq2 hY
  have h2 := mul_le_mul_of_nonneg_left hq hF
  apply (le_div_iff₀ hp).2
  have hh : (X/q+q*Y+F)*q = X+(q*q)*Y+F*q := by field_simp
  rw [hh]
  linarith

#print axioms late_budget
#print axioms compression
#print axioms seq_assoc
#print axioms seq_neutral
#print axioms seq_mono
#print axioms max_cap_exact
#print axioms hidden_affine
#print axioms hidden_strict
#print axioms hidden_priced
#print axioms square_cost
#print axioms cauchy_three
#print axioms gapA
#print axioms gapC
#print axioms exact_witness_arithmetic
end
end ResourceGeometry
