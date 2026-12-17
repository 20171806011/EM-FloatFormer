import Witnesses

namespace PassiveGrid.Rigidity

variable {r : Rat}

def machine (Y : Nat → Rat) : Four :=
  ⟨bin 4,fun u => bin_cap (by decide) u,fun _ j => Y j⟩

theorem machine_stationary (Y : Nat → Rat) : Stationary (machine Y) :=
  ⟨fun a _ _ e => congrArg (nextBin 4 a) e,fun _ _ _ => rfl⟩

def Ymid (r : Rat) : Nat → Rat
  | 0 => 1/8
  | 1 => 1/4+r
  | 2 => 3/4-r
  | _ => 7/8

def Yall (r : Rat) (j : Nat) := r+(j:Rat)*((1-2*r)/3)

theorem both_accurate (b : 1/8≤r) :
    Accurate (machine (Ymid r)) r ∧ Accurate (machine (Yall r)) r := by
  have c (w : Word) :
      (Ymid r (bin 4 w)≤x w+r ∧ x w≤Ymid r (bin 4 w)+r) ∧
      (Yall r (bin 4 w)≤x w+r ∧ x w≤Yall r (bin 4 w)+r) := by
    have z := bins_bound (q:=4) (by decide) w
    unfold Band at z
    have cap := bin_cap (q:=4) (by decide) w
    have j : bin 4 w=0 ∨ bin 4 w=1 ∨ bin 4 w=2 ∨ bin 4 w=3 := by omega
    rcases j with e|e|e|e <;> rw [e] at z ⊢ <;> simp [Ymid,Yall] <;> grind
  exact ⟨fun w => (c w).1,fun w => (c w).2⟩

theorem at_middle (r : Rat) (l : r<1/6) (w : Word) (e : mid (x w)) :
    1/4+r≤Ymid r (bin 4 w) ∧ Ymid r (bin 4 w)≤3/4-r := by
  have z := bins_bound (q:=4) (by decide) w
  unfold mid at e
  unfold Band at z
  rw [e] at z
  have cap := bin_cap (q:=4) (by decide) w
  have j : bin 4 w=0 ∨ bin 4 w=1 ∨ bin 4 w=2 ∨ bin 4 w=3 := by omega
  rcases j with d|d|d|d <;> rw [d] at z ⊢ <;> simp [Ymid] <;> grind

theorem midpoint_upper (r : Rat) (l : r<1/6) :
    GlobalBound (machine (Ymid r)) (1/2-2*r) mid := by
  intro u v h d
  have a := at_middle r l u d
  have b := at_middle r l v (h ▸ d)
  simp only [say,machine]
  grind

theorem all_upper (r : Rat) (l : r<1/6) :
    GlobalBound (machine (Yall r)) ((1-2*r)/3) allX := by
  intro u v h _
  have a := bins_bound (q:=4) (by decide) u
  have b := bins_bound (q:=4) (by decide) v
  unfold Band at a b
  rw [h] at a
  have t : (bin 4 u:Rat)≤(bin 4 v:Rat)+1 := Rat.le_trans a.1 b.2
  have m := Rat.mul_le_mul_of_nonneg_right t (show 0≤(1-2*r)/3 by grind)
  simp only [say,machine,Yall]
  grind

def Sharp (r d : Rat) (pred : Rat → Prop) :=
  (∃ p : Four, Stationary p ∧ Accurate p r ∧ GlobalBound p d pred) ∧
  (∀ (p : Four) (v : Rat), Accurate p r → Causal p → LocalBound p v pred → d≤v)

theorem pareto_four (b : 1/8≤r) (l : r<1/6) :
    Sharp r (1/2-2*r) mid ∧ Sharp r ((1-2*r)/3) allX := by
  obtain ⟨a1,a2⟩ := both_accurate b
  exact ⟨⟨⟨_,machine_stationary _,a1,midpoint_upper r l⟩,
    fun _ v g c => (both_lower g c l v).1⟩,
    ⟨⟨_,machine_stationary _,a2,all_upper r l⟩,
    fun _ v g c => (both_lower g c l v).2⟩⟩

theorem distinct_objectives (b : 1/8<r) (l : r<1/6) :
    1/6 < 1/2-2*r ∧ 1/2-2*r < (1-2*r)/3 ∧ 2/9 < (1-2*r)/3 := by grind

theorem threshold_four (l : 1/6≤r) :
    ∃ p : Four, Stationary p ∧ Accurate p r ∧ Global p := by
  have h : 0<3 := by decide
  refine ⟨spare h,spare_stat h,?_,spare_tied h (by decide)⟩
  intro w
  have t := spare_accurate h w
  unfold rad at t
  grind

theorem below_four {p : Four} (a : Accurate p r) : 1/8≤r := by
  have z := offline_lb p a
  grind

def toProbability (z : Rat) := 1/8 + z/4

theorem pair_convert (y z d : Rat) :
    toProbability y ≤ toProbability z+d ↔ y ≤ z+4*d := by
  unfold toProbability
  grind

theorem units (e : Rat) :
    (1/2-2*(4*e))/4=1/8-2*e ∧ ((1-2*(4*e))/3)/4=(1/4-2*e)/3 ∧
    (1/8≤4*e ↔ 1/32≤e) ∧ (4*e<1/6 ↔ e<1/24) := by grind

end PassiveGrid.Rigidity

#print axioms PassiveGrid.Rigidity.machine_stationary
#print axioms PassiveGrid.Rigidity.both_accurate
#print axioms PassiveGrid.Rigidity.at_middle
#print axioms PassiveGrid.Rigidity.midpoint_upper
#print axioms PassiveGrid.Rigidity.all_upper
#print axioms PassiveGrid.Rigidity.pareto_four
#print axioms PassiveGrid.Rigidity.distinct_objectives
#print axioms PassiveGrid.Rigidity.threshold_four
#print axioms PassiveGrid.Rigidity.below_four
#print axioms PassiveGrid.Rigidity.pair_convert
#print axioms PassiveGrid.Rigidity.units
