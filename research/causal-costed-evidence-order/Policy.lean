import Lottery

namespace Buy
noncomputable section
open Finset

/-- Arbitrary lottery on three options. The residual probability is
    the default (keep at a terminal node, no purchase at the root). -/
structure Three where
  p : ℝ
  q : ℝ
  np : 0 ≤ p
  nq : 0 ≤ q
  pq : p+q ≤ 1

def Three.avg (d : Three) (x y z : ℝ) :=
  d.p*x + d.q*y + (1-d.p-d.q)*z

theorem Three_upper (d : Three) {x y z b : ℝ}
    (hx : x ≤ b) (hy : y ≤ b) (hz : z ≤ b) : d.avg x y z ≤ b := by
  unfold Three.avg
  have hp : 0 ≤ 1-d.p-d.q := by linarith [d.pq]
  linarith [mul_le_mul_of_nonneg_left hx d.np, mul_le_mul_of_nonneg_left hy d.nq,
    mul_le_mul_of_nonneg_left hz hp]

def Three.decide (d : Three) (r n h : ℝ) := d.avg (h-r*n) (2*h-n) 0

theorem Three_envelope (d : Three) (r n h : ℝ) :
    d.decide r n h ≤ gain r n h :=
  Three_upper d ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)

abbrev Obs := Fin 3
def keep : Three := ⟨0,0,le_rfl,le_rfl,by norm_num⟩
def abstain : Three := ⟨1,0,by norm_num,le_rfl,by norm_num⟩
def revise : Three := ⟨0,1,le_rfl,by norm_num,by norm_num⟩

/-- Rows can be arbitrary and may use private randomization separately
    for stopping, the immediate report, and every two-receipt report. -/
structure Rule where
  stop : Obs → ℝ
  pos : ∀ i, 0 ≤ stop i
  up : ∀ i, stop i ≤ 1
  early : Obs → Three
  late : Obs → Obs → Three

def Rule.cell (p : Rule) (i j : Obs) (r c n h : ℝ) :=
  p.stop i * (p.early i).decide r n h +
    (1-p.stop i) * ((p.late i j).decide r n h - c*n)

def Rule.value (p : Rule) (r c : ℝ) (w z : Mat) :=
  (∑ i, ∑ j, p.cell i j r c (w i j) (z i j)) - c

theorem sum_early (d : Three) (r : ℝ) (w z : Obs → ℝ) :
    (∑ j, d.decide r (w j) (z j)) = d.decide r (∑ j, w j) (∑ j, z j) := by
  simp [Three.decide,Three.avg,mul_sum,mul_sub,sum_add_distrib,sum_sub_distrib]

theorem Rule_row (p : Rule) (r c : ℝ) (w z : Mat) (i : Obs) :
    (∑ j, p.cell i j r c (w i j) (z i j)) =
    p.stop i * (p.early i).decide r (rows w i) (rows z i) +
      (1-p.stop i) * ((∑ j, (p.late i j).decide r (w i j) (z i j)) - c*rows w i) := by
  unfold Rule.cell rows
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_early,sum_sub_distrib,← mul_sum]

theorem Rule_ceiling (p : Rule) (r c : ℝ) (w z : Mat) :
    p.value r c w z ≤ ask r c c (rows w) (rows z) (rows (prizes r w z)) := by
  unfold Rule.value ask
  apply sub_le_sub _ le_rfl
  apply sum_le_sum
  intro i _
  rw [Rule_row]
  have h := Three_envelope (p.early i) r (rows w i) (rows z i)
  have q := sum_le_sum (s:=univ) fun j _ => Three_envelope (p.late i j) r (w i j) (z i j)
  let a := gain r (rows w i) (rows z i)
  let b := rows (prizes r w z) i - c * rows w i
  have he := h.trans (le_max_left a b)
  have hl := (sub_le_sub q (le_refl (c * rows w i))).trans (le_max_right a b)
  linarith only [mul_le_mul_of_nonneg_left he (p.pos i),
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (p.up i))]

def always (d : Three) : Rule :=
  ⟨fun _ => 1,fun _ => by norm_num,fun _ => le_rfl,
    fun i => if hit i then d else keep, fun _ _ => keep⟩

theorem always_value (d : Three) (r c : ℝ) (w z : Mat) :
    (always d).value r c w z = d.decide r (rows w 2) (rows z 2) - c := by
  unfold Rule.value
  simp_rw [Rule_row]
  simp [always,hit,keep,Three.decide,Three.avg,Fin.sum_univ_three]

def firstA (s : ℝ) (l : 0 ≤ s) (u : s ≤ 1) : Rule :=
  ⟨fun i => if hit i then s else 0,
    fun i => by split <;> linarith,
    fun i => by split <;> linarith,
    fun _ => revise,
    fun i j => if hit j then (if hit i then revise else abstain) else keep⟩

def firstB (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) : Rule :=
  ⟨fun j => if hit j then 0 else 1-t,
    fun j => by split <;> linarith,
    fun j => by split <;> linarith,
    fun _ => keep,
    fun j i => if hit i then revise else if hit j then abstain else keep⟩

def tr (w : Mat) : Mat := fun j i => w i j

theorem firstA_value (r c s : ℝ) (l : 0 ≤ s) (u : s ≤ 1) (w z : Mat) :
    (firstA s l u).value r c w z = playA r c s w z := by
  unfold Rule.value playA
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hi : hit i <;> cases hj : hit j <;>
    simp [Rule.cell,startA,firstA,hi,hj,both,Three.avg,Three.decide,keep,abstain,revise]

theorem firstB_value (r c t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) (w z : Mat) :
    (firstB t l u).value r c (tr w) (tr z) = playB r c t w z := by
  unfold Rule.value playB
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hi : hit i <;> cases hj : hit j <;>
    simp [Rule.cell,startB,firstB,hi,hj,both,Three.avg,Three.decide,keep,abstain,revise,tr]

end
end Buy
#print axioms Buy.Three_upper
#print axioms Buy.Three_envelope
#print axioms Buy.sum_early
#print axioms Buy.Rule_row
#print axioms Buy.Rule_ceiling
#print axioms Buy.always_value
#print axioms Buy.firstA_value
#print axioms Buy.firstB_value
