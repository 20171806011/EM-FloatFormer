import Saddle

namespace Buy
noncomputable section
open Finset

/-- A special joint law given a cache sign. Count units are 1/240.
    First table: the old sign is correct. Second: it is wrong. -/
def yes : Mat := ![![28,1,7],![32,89,17],![0,0,6]]
def no : Mat := ![![0,0,12],![17,5,8],![3,0,15]]
def w0 : Mat := fun i j => (yes i j + no i j)/240
def z0 : Mat := fun i j => no i j / 240

theorem panel0 : panel w0 z0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [w0,z0,yes,no]
  all_goals
    funext i
    fin_cases i <;> norm_num [rows,cols,w0,z0,yes,no,nA,nB,hA,hB,mass,bad,Fin.sum_univ_three]

/-- Without the old sign, labels are absolute: erasure, sign 0, sign 1.
    Integration over the two equiprobable orientations is BEFORE the action. -/
def sw : Obs → Obs := ![0,2,1]
def maskN (w u : Mat) : Mat := fun i j => (w i j + u (sw i) (sw j))/2
def maskH (z u v : Mat) : Mat := fun i j => (z i j + u (sw i) (sw j) - v (sw i) (sw j))/2
def blind (w z : Mat) := ∃ a b u v, panel a b ∧ panel u v ∧ w = maskN a u ∧ z = maskH b u v

theorem visibleA {w z : Mat} (h : blind w z) :
    rows w = ![1/5,2/5,2/5] ∧ rows z = ![1/10,3/40,13/40] := by
  obtain ⟨a,b,u,v,⟨_,xa,xb,_,_⟩,⟨_,xu,xv,_,_⟩,rfl,rfl⟩ := h
  have av (i : Obs) : rows (maskN a u) i = (rows a i + rows u (sw i))/2 := by
    simp [rows,maskN,Fin.sum_univ_three,sw]; ring
  have bv (i : Obs) : rows (maskH b u v) i = (rows b i + rows u (sw i) - rows v (sw i))/2 := by
    simp [rows,maskH,Fin.sum_univ_three,sw]; ring
  rw [xa,xu] at av
  rw [xb,xu,xv] at bv
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [av,bv,sw,nA,hA,mass,bad]

def gross (r : ℝ) (w z : Mat) := ∑ i, ∑ j, gain r (w i j) (z i j)

theorem full0 : gross (1/3) (maskN w0 w0) (maskH z0 w0 z0) = 17/60 := by
  norm_num [gross,maskN,maskH,w0,z0,yes,no,sw,gain,Fin.sum_univ_three,max_def]

/-- Allowing the second result at no additional charge can only help. -/
theorem full_cap {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (p : Rule) (w z : Mat)
    (hn : ∀ i j, 0 ≤ w i j) :
    p.value r c w z ≤ gross r w z - c := by
  apply (Rule_ceiling p r c w z).trans
  unfold ask gross
  apply sub_le_sub _ le_rfl
  apply sum_le_sum
  intro i _
  apply max_le
  · unfold rows gain
    apply max_le
    · exact sum_nonneg fun _ _ => le_max_left _ _
    apply max_le
    · rw [mul_sum,← sum_sub_distrib]
      exact sum_le_sum fun _ _ => (le_max_left _ _).trans (le_max_right _ _)
    · rw [mul_sum,← sum_sub_distrib]
      exact sum_le_sum fun _ _ => (le_max_right _ _).trans (le_max_right _ _)
  · exact sub_le_self _ (mul_nonneg hc (sum_nonneg fun j _ => hn i j))

def Plan.raw (p : Plan) (c : ℝ) (w z : Mat) :=
  p.order.avg (p.fromA.value (1/3) c w z)
    (p.fromB.value (1/3) c (tr w) (tr z)) (p.noRead.decide (1/3) 1 (1/2))

def respond : Rule :=
  ⟨fun _ => 1,fun _ => by norm_num,fun _ => le_rfl,![abstain,keep,revise],fun _ _ => keep⟩

theorem response {w z : Mat} (ok : blind w z) (c : ℝ) :
    respond.value (1/3) c w z = 17/60-c := by
  obtain ⟨n,h⟩ := visibleA ok
  unfold Rule.value
  simp_rw [Rule_row]
  rw [n,h]
  norm_num [respond,Fin.sum_univ_three,Three.decide,Three.avg,abstain,keep,revise]

def rawCap (c : ℝ) := max (1/6) (17/60-c)

theorem solved_blind {c : ℝ} (hc : 0 ≤ c) :
    (∃ p : Plan, ∀ w z, blind w z → rawCap c ≤ p.raw c w z) ∧
    (∃ w z, blind w z ∧ ∀ p : Plan, p.raw c w z ≤ rawCap c) := by
  constructor
  · unfold rawCap
    rcases le_total (1/6) (17/60-c) with e|e
    · refine ⟨⟨onlyA,keep,respond,respond⟩,?_⟩
      intro w z ok
      rw [max_eq_right e]
      simp only [Plan.raw,Three.avg,onlyA, response ok,one_mul,zero_mul,sub_self,add_zero,le_refl]
    · refine ⟨⟨keep,abstain,respond,respond⟩,?_⟩
      intro w z _
      rw [max_eq_left e]
      norm_num [Plan.raw,Three.avg,Three.decide,keep,abstain]
  · refine ⟨_,_,⟨w0,z0,w0,z0,panel0,panel0,rfl,rfl⟩,?_⟩
    intro p
    have nn (i j : Obs) : 0 ≤ maskN w0 w0 i j := by
      have h (x y : Obs) : 0 ≤ w0 x y := (panel0.1 x y).1.trans (panel0.1 x y).2
      exact div_nonneg (add_nonneg (h _ _) (h _ _)) (by norm_num)
    apply Three_upper
    · exact (full_cap hc _ _ _ _ nn).trans ((sub_le_sub full0.le le_rfl).trans (le_max_right _ _))
    · have t : gross (1/3) (tr (maskN w0 w0)) (tr (maskH z0 w0 z0)) = 17/60 := by
        unfold gross
        rw [sum_comm]
        exact full0
      exact (full_cap hc _ _ _ _ (fun i j => nn j i)).trans
        ((sub_le_sub t.le le_rfl).trans (le_max_right _ _))
    · apply le_trans _ (le_max_left _ _)
      apply (Three_envelope _ _ _ _).trans
      norm_num [gain,max_def]

/-- The baselines differ: always-zero without the cache, always-old with it. -/
def bitValue (c : ℝ) := (1/2-rawCap c) - (1/4-max 0 (sureM c))

theorem retain_frontier (c : ℝ) :
    bitValue c = if c ≤ 3/173 then (11-173*c)/360 else
      if c ≤ 1/18 then 1/45 else if c ≤ 7/60 then c-1/30 else 1/12 := by
  simp only [bitValue,rawCap,sureM,max_def]
  split_ifs <;> linarith

end
end Buy
#print axioms Buy.panel0
#print axioms Buy.visibleA
#print axioms Buy.full0
#print axioms Buy.full_cap
#print axioms Buy.response
#print axioms Buy.solved_blind
#print axioms Buy.retain_frontier
