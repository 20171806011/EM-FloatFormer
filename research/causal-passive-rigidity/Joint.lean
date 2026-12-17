import Pareto

namespace PassiveGrid.Rigidity

variable {r m d : Rat} {p : Four}

def Weak (r m d : Rat) :=
  ∃ p : Four, Accurate p r ∧ Causal p ∧ LocalBound p m mid ∧ LocalBound p d allX

def Strong (r m d : Rat) :=
  ∃ p : Four, Accurate p r ∧ Stationary p ∧ GlobalBound p m mid ∧ GlobalBound p d allX

def Region (r m d : Rat) :=
  1/8≤r ∧ 0≤m ∧ 0≤d ∧
  (r<1/6 → 1/2-2*r≤m ∧ (1-2*r)/3≤d ∧ 1-2*r≤m+2*d)

theorem mixed_lower (g : Accurate p r) (c : Causal p) (h : r<1/6)
    (t : LocalBound p m mid) (v : LocalBound p d allX) : 1-2*r≤m+2*d := by
  have sm : 2*((2*1+1:Nat):Rat)*r<1 := by rw [Rat.natCast_add,Rat.natCast_mul]; grind
  obtain ⟨n,k,w⟩ := fine_exists (h:=1) (radius_nonneg p g) sm
  have g' : After p r n := fun y _ => g y
  have z := expose g' c w (grid w.fit (by decide))
  have u := z.low0.bound g'.later.later
  have b := z.high3.bound g'.later.later
  have e1 := z.low1.compare z.high0 v trivial
  have e2 := z.low2.compare z.high1 t rfl
  have e3 := z.low3.compare z.high2 v trivial
  grind

theorem necessary (h : Weak r m d) : Region r m d := by
  obtain ⟨a,g,c,t,v⟩ := h
  have zm := t [] [] rfl rfl rfl
  have zd := v [] [] rfl rfl trivial
  exact ⟨below_four g,by grind,by grind,fun l =>
    ⟨(both_lower g c l m).1 t,(both_lower g c l d).2 v,mixed_lower g c l t v⟩⟩

def balanced (r m : Rat) : Nat → Rat
  | 0 => r
  | 1 => (1-m)/2
  | 2 => (1+m)/2
  | _ => 1-r

theorem balanced_accurate (b : 1/8≤r) (t : 1/2-2*r≤m) (v : m≤(1-2*r)/3) :
    Accurate (machine (balanced r m)) r := by
  intro u
  have z := bins_bound (q:=4) (by decide) u
  unfold Band at z
  have c := bin_cap (q:=4) (by decide) u
  have j : bin 4 u=0 ∨ bin 4 u=1 ∨ bin 4 u=2 ∨ bin 4 u=3 := by omega
  simp only [say,machine]
  rcases j with e|e|e|e <;> rw [e] at z ⊢ <;> simp [balanced] <;> grind

theorem balanced_middle (zm : 0≤m) :
    GlobalBound (machine (balanced r m)) m mid := by
  have cap (u : Word) (a : mid (x u)) :
      (1-m)/2 ≤ balanced r m (bin 4 u) ∧ balanced r m (bin 4 u) ≤ (1+m)/2 := by
    have z := bins_bound (q:=4) (by decide) u
    unfold Band at z
    unfold mid at a
    rw [a] at z
    have c := bin_cap (q:=4) (by decide) u
    have j : bin 4 u=0 ∨ bin 4 u=1 ∨ bin 4 u=2 ∨ bin 4 u=3 := by omega
    rcases j with e|e|e|e <;> rw [e] at z ⊢ <;> simp [balanced] <;> grind
  intro u v eq h
  have y := cap u h
  have z := cap v (eq ▸ h)
  simp only [say,machine]
  grind

theorem balanced_full (zm : 0≤m) (zd : 0≤d) (l : m≤(1-2*r)/3)
    (b : (1-2*r)/3≤d) (w : 1-2*r≤m+2*d) :
    GlobalBound (machine (balanced r m)) d allX := by
  intro u v eq _
  have x1 := bins_bound (q:=4) (by decide) u
  have x2 := bins_bound (q:=4) (by decide) v
  unfold Band at x1 x2
  rw [eq] at x1
  have a := bin_cap (q:=4) (by decide) u
  have j : bin 4 u=0 ∨ bin 4 u=1 ∨ bin 4 u=2 ∨ bin 4 u=3 := by omega
  have y := bin_cap (q:=4) (by decide) v
  have k : bin 4 v=0 ∨ bin 4 v=1 ∨ bin 4 v=2 ∨ bin 4 v=3 := by omega
  simp only [say,machine]
  rcases j with i|i|i|i <;> rcases k with f|f|f|f <;>
    rw [i] at x1 ⊢ <;> rw [f] at x2 ⊢ <;> simp [balanced] <;> grind

theorem sufficient (e : Region r m d) : Strong r m d := by
  obtain ⟨b,zm,zd,g⟩ := e
  by_cases l : r<1/6
  · obtain ⟨t,v,w⟩ := g l
    by_cases lo : m≤(1-2*r)/3
    · exact ⟨_,balanced_accurate b t lo,machine_stationary _,
        balanced_middle zm,balanced_full zm zd lo v w⟩
    · refine ⟨_,(both_accurate b).2,machine_stationary _,?_,?_⟩
      · intro x y eq _
        have := all_upper r l x y eq trivial
        grind
      · intro x y eq _
        have := all_upper r l x y eq trivial
        grind
  · obtain ⟨a,s,ac,gl⟩ := threshold_four (r:=r) (by grind)
    refine ⟨a,ac,s,?_,?_⟩
    · intro u v eq _
      rw [gl u v eq]
      grind
    · intro u v eq _
      rw [gl u v eq]
      grind

theorem forget_clock (h : Strong r m d) : Weak r m d := by
  obtain ⟨a,g,c,t,v⟩ := h
  exact ⟨a,g,stat_causal c,fun u y _ => t u y,fun u y _ => v u y⟩

/-- Exact joint feasible region, with no regularity assumption on label sets. -/
theorem four_region (r m d : Rat) : (Weak r m d ↔ Region r m d) ∧
    (Strong r m d ↔ Region r m d) :=
  ⟨⟨necessary,fun h => forget_clock (sufficient h)⟩,
   ⟨fun h => necessary (forget_clock h),sufficient⟩⟩

theorem no_common_optimum (b : 1/8<r) (l : r<1/6) :
    ¬ Weak r (1/2-2*r) ((1-2*r)/3) := by
  intro h
  have := ((necessary h).2.2.2 l).2.2
  grind

theorem probability_region (e M D : Rat) :
    Region (4*e) (4*M) (4*D) ↔
    1/32 ≤ e ∧ 0 ≤ M ∧ 0 ≤ D ∧
    (e<1/24 → 1/8-2*e≤M ∧ 1/4-2*e≤3*D ∧ 1/4-2*e≤M+2*D) := by
  unfold Region
  grind

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.mixed_lower
#print axioms PassiveGrid.Rigidity.necessary
#print axioms PassiveGrid.Rigidity.balanced_accurate
#print axioms PassiveGrid.Rigidity.balanced_middle
#print axioms PassiveGrid.Rigidity.balanced_full
#print axioms PassiveGrid.Rigidity.sufficient
#print axioms PassiveGrid.Rigidity.forget_clock
#print axioms PassiveGrid.Rigidity.four_region
#print axioms PassiveGrid.Rigidity.no_common_optimum
#print axioms PassiveGrid.Rigidity.probability_region
