import Joint

namespace PassiveGrid.Rigidity.Quarter

variable {n k i j : Nat} {p : Four} {a : Ladder n k} {r d t y z : Rat}

abbrev Test := Rat → Rat → Prop
variable {R : Test}

def closed (t : Rat) (x y : Rat) := x≤y+t ∧ y≤x+t
def opened (t : Rat) (x y : Rat) := x<y+t ∧ y<x+t

/-- Accuracy and gaps are expressed in posterior units, four times the
respective next-A probability costs. Quantify over ordered pairs. -/
def localGap (p : Four) (d : Rat) (R : Test) :=
  ∀ u v : Word, u.length=v.length → R (x u) (x v) → say p u≤say p v+d

def globalGap (p : Four) (d : Rat) (R : Test) :=
  ∀ u v : Word, R (x u) (x v) → say p u≤say p v+d

/-- The upper construction is stationary, even comparing arbitrary times;
the lower bound allows the clock and only tests same-time words. -/
def Exact (r d : Rat) (R : Test) :=
  (∃ p : Four, Stationary p ∧ Accurate p r ∧ globalGap p d R) ∧
  (∀ (p : Four) (b : Rat), Accurate p r → Causal p → localGap p b R → d≤b)

theorem single_step {u v : Word} (h : x u<x v+1/4) :
    (bin 4 u:Rat) ≤ (bin 4 v:Rat)+1 := by
  have x1 := bins_bound (q:=4) (by decide) u
  have x2 := bins_bound (q:=4) (by decide) v
  unfold Band at x1 x2
  have b : (bin 4 u:Rat)<((bin 4 v+2:Nat):Rat) := by
    rw [Rat.natCast_add]
    grind
  have := Rat.natCast_lt_natCast.mp b
  have z := Rat.natCast_le_natCast.mpr (show bin 4 u≤bin 4 v+1 by omega)
  simpa [Rat.natCast_add] using z

theorem below_exact (lo : 1/8≤r) (hi : r<1/6)
    (diag : ∀ y, R y y) (small : ∀ u v, R u v → u<v+1/4) :
    Exact r ((1-2*r)/3) R := by
  refine ⟨⟨machine (Yall r),machine_stationary _,(both_accurate lo).2,?_⟩,?_⟩
  · intro u v e
    have f := single_step (u:=u) (v:=v) (small _ _ e)
    have := Rat.mul_le_mul_of_nonneg_right f (show 0≤(1-2*r)/3 by grind)
    simp only [say,machine,Yall]
    grind
  · intro q b acc c g
    apply (both_lower acc c hi b).2
    intro u v same eq _
    exact g u v same (by rw [eq]; exact diag _)

/-- The witnesses are actual words, with hitherto unrelated labels. -/
theorem compare (u : Seen p n a i y) (v : Seen p n a j z)
    (g : localGap p d R) (near : R y z) :
    valAt p n a i ≤ valAt p n a j+d := by
  obtain ⟨u,l,eu,tu⟩ := u
  obtain ⟨v,l',ev,tv⟩ := v
  have b := g u v (l.trans l'.symm) (by rw [tu,tv]; exact near)
  unfold say at b
  rw [l,l',eu,ev] at b
  exact b

theorem endpoint_lower (acc : Accurate p r) (c : Causal p) (hi : r<1/6)
    (g : localGap p d R) (near : R (1/2) (1/4)) : 3/4-2*r≤d := by
  have sm : 2*((2*1+1:Nat):Rat)*r<1 := by rw [Rat.natCast_add,Rat.natCast_mul]; grind
  obtain ⟨n,k,w⟩ := fine_exists (h:=1) (radius_nonneg p acc) sm
  have h : After p r n := fun u _ => acc u
  have e := expose h c w (grid w.fit (by decide))
  have z0 := e.low0.bound h.later.later
  have z2 := e.high2.bound h.later.later
  have b := compare e.low2 e.high0 g near
  grind

theorem endpoint_upper (hi : r<1/6)
    (small : ∀ u v, R u v → u<v+1/2) :
    globalGap (machine (balanced r (1/2-2*r))) (3/4-2*r) R := by
  intro u v e
  have close := small _ _ e
  have x1 := bins_bound (q:=4) (by decide) u
  have x2 := bins_bound (q:=4) (by decide) v
  unfold Band at x1 x2
  have a := bin_cap (q:=4) (by decide) u
  have j : bin 4 u=0 ∨ bin 4 u=1 ∨ bin 4 u=2 ∨ bin 4 u=3 := by omega
  have b := bin_cap (q:=4) (by decide) v
  have k : bin 4 v=0 ∨ bin 4 v=1 ∨ bin 4 v=2 ∨ bin 4 v=3 := by omega
  simp only [say,machine]
  rcases j with i|i|i|i <;> rcases k with f|f|f|f <;>
    rw [i] at x1 ⊢ <;> rw [f] at x2 ⊢ <;> simp [balanced] <;> grind

theorem endpoint_exact (lo : 1/8≤r) (hi : r<1/6)
    (near : R (1/2) (1/4)) (small : ∀ u v, R u v → u<v+1/2) :
    Exact r (3/4-2*r) R := by
  refine ⟨⟨_,machine_stationary _,?_,endpoint_upper hi small⟩,?_⟩
  · exact balanced_accurate lo Rat.le_refl (by grind)
  · exact fun _ _ g c b => endpoint_lower g c hi b near

theorem closed_left (lo : 1/8≤r) (hi : r<1/6) (z : 0≤t) (l : t<1/4) :
    Exact r ((1-2*r)/3) (closed t) :=
  below_exact lo hi (by unfold closed; grind) (by unfold closed; grind)

theorem strict_quarter (lo : 1/8≤r) (hi : r<1/6) :
    Exact r ((1-2*r)/3) (opened (1/4)) :=
  below_exact lo hi (by unfold opened; grind) (by unfold opened; grind)

theorem closed_right (lo : 1/8≤r) (hi : r<1/6) (z : 1/4≤t) (l : t<1/2) :
    Exact r (3/4-2*r) (closed t) :=
  endpoint_exact lo hi (by unfold closed; grind) (by unfold closed; grind)

theorem quarter_jump (lo : 1/8≤r) (hi : r<1/6) :
    Exact r ((1-2*r)/3) (opened (1/4)) ∧
    Exact r (3/4-2*r) (closed (1/4)) ∧
    (1-2*r)/3 < 3/4-2*r :=
  ⟨strict_quarter lo hi,closed_right lo hi Rat.le_refl (by grind),by grind⟩

theorem sharp_at_baseline :
    Exact (4*(1/32)) (4*(1/16)) (opened (1/4)) ∧
    Exact (4*(1/32)) (4*(1/8)) (closed (1/4)) := by
  obtain ⟨x,y,_⟩ := quarter_jump (r:=4*(1/32)) (by grind) (by grind)
  rw [show (1-2*(4*(1/32):Rat))/3=4*(1/16) by grind] at x
  rw [show (3/4:Rat)-2*(4*(1/32))=4*(1/8) by grind] at y
  exact ⟨x,y⟩

theorem conversion (e : Rat) :
    (1/32≤e ↔ 1/8≤4*e) ∧ (e<1/24 ↔ 4*e<1/6) ∧
    (1-2*(4*e))/3=4*((1/4-2*e)/3) ∧ 3/4-2*(4*e)=4*(3/16-2*e) := by grind

end PassiveGrid.Rigidity.Quarter

#print axioms PassiveGrid.Rigidity.Quarter.single_step
#print axioms PassiveGrid.Rigidity.Quarter.below_exact
#print axioms PassiveGrid.Rigidity.Quarter.compare
#print axioms PassiveGrid.Rigidity.Quarter.endpoint_lower
#print axioms PassiveGrid.Rigidity.Quarter.endpoint_upper
#print axioms PassiveGrid.Rigidity.Quarter.endpoint_exact
#print axioms PassiveGrid.Rigidity.Quarter.closed_left
#print axioms PassiveGrid.Rigidity.Quarter.strict_quarter
#print axioms PassiveGrid.Rigidity.Quarter.closed_right
#print axioms PassiveGrid.Rigidity.Quarter.quarter_jump
#print axioms PassiveGrid.Rigidity.Quarter.sharp_at_baseline
#print axioms PassiveGrid.Rigidity.Quarter.conversion
