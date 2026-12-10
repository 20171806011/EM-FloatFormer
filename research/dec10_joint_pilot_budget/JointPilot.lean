import Std

namespace JointPilot

def diff (r : Int) (x y : Bool) : Int :=
  if x = y then 0 else if x then r else -r

def signal (r : Int) (x : Bool) : Int := if x then r else -r

theorem twice_normalized_difference (r : Int) (x y : Bool) :
    signal r x - signal r y = 2*diff r x y := by
  cases x <;> cases y <;> simp [signal,diff] <;> omega

theorem midpoint_construction (r u eta : Int) (x y : Bool)
    (hd : -eta ≤ diff r x y-u ∧ diff r x y-u ≤ eta) :
    ∃ e f : Int, -eta ≤ e ∧ e ≤ eta ∧ -eta ≤ f ∧ f ≤ eta ∧
      signal r x-u+e = signal r y+u+f := by
  have he := twice_normalized_difference r x y
  exact ⟨u-diff r x y,diff r x y-u,by omega,by omega,by omega,by omega,by omega⟩

def Collide {I : Type} (r : I → Int) (eta bias : Int) (x y : I → Bool) : Prop :=
  ∃ u : Int, -bias ≤ u ∧ u ≤ bias ∧
     ∀ i, -eta ≤ diff (r i) (x i) (y i)-u ∧ diff (r i) (x i) (y i)-u ≤ eta

def Identifies {I : Type} (r : I → Int) (eta bias : Int) : Prop :=
  ∀ x y : I → Bool, x ≠ y → ¬ Collide r eta bias x y

theorem diff_reverse (r : Int) (x y : Bool) : diff r y x = -diff r x y := by
  cases x <;> cases y <;> simp [diff]

theorem symmetric_collision {I : Type} (r : I → Int) (eta bias : Int) (x y : I → Bool)
    (h : Collide r eta bias x y) : Collide r eta bias y x := by
  rcases h with ⟨u,ha,hb,hs⟩
  refine ⟨-u,by omega,by omega,?_⟩
  intro i
  rw [diff_reverse]
  have := hs i
  omega

theorem small_bit_collision {I : Type} [DecidableEq I]
    (r : I → Int) (eta bias : Int) (i : I) (h0 : 0 ≤ r i) (he : 0 ≤ eta)
    (hb : 0 ≤ bias) (hsmall : r i ≤ eta+min bias eta) :
    ¬ Identifies r eta bias := by
  intro ident
  let x : I → Bool := fun j => decide (j=i)
  let y : I → Bool := fun _ => false
  have ne : x ≠ y := by
    intro eq
    have h := congrArg (fun f : I → Bool => f i) eq
    simp [x,y] at h
  apply ident x y ne
  let u := min bias eta
  have hu0 : 0 ≤ u := Int.le_min.mpr ⟨hb,he⟩
  have hub : u ≤ bias := Int.min_le_left _ _
  have hue : u ≤ eta := Int.min_le_right _ _
  refine ⟨u,by omega,hub,?_⟩
  intro j
  by_cases h : j=i
  · subst j
    simp only [x,y,diff,decide_true,if_false,if_true]
    exact ⟨by omega,by omega⟩
  · simp [x,y,diff,h]
    omega

theorem collision_u_large_if_positive_flip {I : Type} (r : I → Int) (eta bias : Int)
    (x y : I → Bool) (base : ∀ i, eta+min bias eta < r i)
    (k : I) (hk1 : x k = true) (hk0 : y k = false)
    (h : Collide r eta bias x y) :
    ∃ u : Int, eta < u ∧ u ≤ bias ∧ ∀ i, r i-eta ≤ u ∧ u ≤ r i+eta := by
  rcases h with ⟨u,lu,ru,hu⟩
  have hk := hu k
  rw [hk1,hk0] at hk
  simp [diff] at hk
  have hu0 : min bias eta < u := by
    have hb := base k
    omega
  have hbe : eta < bias := by
    apply Classical.byContradiction
    intro h
    have ee : min bias eta = bias := Int.min_eq_left (by omega)
    omega
  have heq : min bias eta = eta := Int.min_eq_right (by omega)
  have hη : eta < u := by omega
  refine ⟨u,hη,ru,?_⟩
  intro i
  have hb2 := base i
  have hi := hu i
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy,diff] at hi <;> omega

theorem fixed_panel_sufficient {I : Type} (r : I → Int) (eta bias : Int)
    (base : ∀ i, eta+min bias eta < r i)
    (high : (∃ i, eta+bias < r i) ∨ (∃ i j, 2*eta < r i-r j)) :
    Identifies r eta bias := by
  intro x y ne collision
  have hxy : ∃ i, x i ≠ y i := by
    classical
    apply Classical.byContradiction
    intro h
    apply ne
    funext i
    apply Classical.byContradiction
    intro he
    exact h ⟨i,he⟩
  rcases hxy with ⟨k,hk⟩
  have get : ∃ u : Int, eta < u ∧ u ≤ bias ∧ ∀ i, r i-eta ≤ u ∧ u ≤ r i+eta := by
    cases hx : x k <;> cases hy : y k
    · exact False.elim (hk (hx.trans hy.symm))
    · exact collision_u_large_if_positive_flip r eta bias y x base k hy hx
        (symmetric_collision r eta bias x y collision)
    · exact collision_u_large_if_positive_flip r eta bias x y base k hx hy collision
    · exact False.elim (hk (hx.trans hy.symm))
  rcases get with ⟨u,_,hr,hm⟩
  rcases high with ⟨i,hit⟩ | ⟨i,j,hit⟩
  · have := hm i
    omega
  · have := hm i
    have := hm j
    omega

/-- The one-shot criterion is necessary and sufficient, with witnesses
of max and min supplied so I need not be finite in the proof. -/
theorem fixed_panel_exact {I : Type} [DecidableEq I] (r : I → Int) (eta bias : Int)
    (iMax iMin : I) (max : ∀ i, r i ≤ r iMax) (minR : ∀ i, r iMin ≤ r i)
    (nonnegative : ∀ i, 0 ≤ r i) (he : 0 ≤ eta) (hb : 0 ≤ bias) :
    Identifies r eta bias ↔
      (∀ i, eta+min bias eta < r i) ∧
      (eta+bias < r iMax ∨ 2*eta < r iMax-r iMin) := by
  constructor
  · intro ok
    have base : ∀ i, eta+min bias eta < r i := by
      intro i
      apply Classical.byContradiction
      intro h
      exact small_bit_collision r eta bias i (nonnegative i) he hb (by omega) ok
    refine ⟨base,?_⟩
    apply Classical.byContradiction
    intro no_high
    have hg : r iMax ≤ eta+bias := by omega
    have hs : r iMax-r iMin ≤ 2*eta := by omega
    let x : I → Bool := fun _ => true
    let y : I → Bool := fun _ => false
    have ne : x ≠ y := by
      intro e
      have t := congrArg (fun h : I → Bool => h iMax) e
      simp [x,y] at t
    apply ok x y ne
    have hbase := base iMax
    have hm : 0 ≤ min bias eta := Int.le_min.mpr ⟨hb,he⟩
    refine ⟨r iMax-eta,by omega,by omega,?_⟩
    intro i
    have p := max i
    have q := minR i
    simp [x,y,diff]
    omega
  · rintro ⟨h, hi | hi⟩
    · exact fixed_panel_sufficient r eta bias h (Or.inl ⟨iMax,hi⟩)
    · exact fixed_panel_sufficient r eta bias h (Or.inr ⟨iMax,iMin,hi⟩)

theorem standard_reference_collapses_shared_bound {I : Type} [DecidableEq I]
    (r : I → Int) (eta biasR : Int) (m k : I)
    (high : ∀ i, r i ≤ r m) (low : ∀ i, r k ≤ r i) (hr : ∀ i, 0 ≤ r i)
    (he : 0 ≤ eta) (hb : 0 ≤ biasR) (ht : biasR ≤ eta) :
    Identifies r eta biasR ↔ ∀ i, eta+biasR < r i := by
  rw [fixed_panel_exact r eta biasR m k high low hr he hb, Int.min_eq_left ht]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,Or.inl (h m)⟩

theorem one_scalar_unbounded_bias_always_alias (r eta : Int) (he : 0 ≤ eta) :
    ∃ u : Int, -eta ≤ diff r true false-u ∧ diff r true false-u ≤ eta := by
  refine ⟨r,?_⟩
  simp [diff,he]

/-- With equal conversion gains, the one-shot amplitude sum for two
blocks exceeds 6η when bias is large and both single channels are used. -/
theorem two_block_energy_lower (t1 t2 eta B : Int)
    (hB : 3*eta ≤ B)
    (base1 : 2*eta < t1) (base2 : 2*eta < t2)
    (more : B+eta < max t1 t2 ∨ 2*eta < t1-t2 ∨ 2*eta < t2-t1) :
    6*eta < t1+t2 := by
  rcases more with hh | hh | hh
  · by_cases h12 : t1 ≤ t2
    · rw [Int.max_eq_right h12] at hh; omega
    · rw [Int.max_eq_left (by omega)] at hh; omega
  · omega
  · omega


/-- The second output has the opposite centered signal and exactly the
same common offset, so a normalized ±t effect uses only local noise. -/
theorem opposite_outputs_cancel_common (t b e f : Int) :
    (t+b+e)-(-t+b+f) = 2*t+e-f := by omega

theorem dark_reference_cancels_common (t b e f : Int) :
    (t+b+e)-(b+f) = t+e-f := by omega

theorem hetero_single_flips_do_not_suffice :
    -- t=(5,6,20), η=(1,3,10): all singleton changes are impossible.
    (1+3< (5 : Int)) ∧ (3+1< (6 : Int)) ∧ (10+1< (20 : Int)) ∧
    -- first and second can flip together with shared shift 5.
    (∃ u : Int, -1 ≤ 5-u ∧ 5-u ≤ 1 ∧
      -3 ≤ 6-u ∧ 6-u ≤ 3 ∧ -10 ≤ 0-u ∧ 0-u ≤ 10) := by
  exact ⟨by decide,by decide,by decide,⟨5,by decide,by decide,by decide,by decide,by decide,by decide⟩⟩


/-- Sorted integer response centers separated by the same stride exhaust
a corresponding full dynamic range, regardless of their decoder. -/
theorem scalar_packing_span (x : Nat → Int) (gap : Int) (n : Nat)
    (h : ∀ i < n, gap ≤ x (i+1)-x i) :
    (n:Int)*gap ≤ x n-x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p := ih (fun i hi => h i (by omega))
    have q := h n (by omega)
    rw [Int.ofNat_succ,Int.add_mul,Int.one_mul]
    omega

theorem scalar_two_centers_midpoint (x y eta : Int) (_h0 : 0 ≤ eta)
    (h1 : x ≤ y) (h2 : y-x ≤ 2*eta) :
    ∃ q : Int, x-eta ≤ q ∧ q ≤ x+eta ∧ y-eta ≤ q ∧ q ≤ y+eta :=
  ⟨x+eta,by omega,by omega,by omega,by omega⟩

end JointPilot

#print axioms JointPilot.twice_normalized_difference
#print axioms JointPilot.midpoint_construction
#print axioms JointPilot.diff_reverse
#print axioms JointPilot.symmetric_collision
#print axioms JointPilot.small_bit_collision
#print axioms JointPilot.collision_u_large_if_positive_flip
#print axioms JointPilot.fixed_panel_sufficient
#print axioms JointPilot.fixed_panel_exact
#print axioms JointPilot.standard_reference_collapses_shared_bound
#print axioms JointPilot.one_scalar_unbounded_bias_always_alias
#print axioms JointPilot.two_block_energy_lower
#print axioms JointPilot.opposite_outputs_cancel_common
#print axioms JointPilot.dark_reference_cancels_common
#print axioms JointPilot.hetero_single_flips_do_not_suffice
#print axioms JointPilot.scalar_packing_span
#print axioms JointPilot.scalar_two_centers_midpoint
