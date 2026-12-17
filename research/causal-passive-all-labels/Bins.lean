import Bounds

namespace PassiveGrid
open Letter
variable {q j : Nat}

def nextBin (q : Nat) : Letter → Nat → Nat
  | A,_ => 0
  | B,_ => q-1
  | L,j => j/2
  | H,j => (q+j)/2

def bin (q : Nat) : Word → Nat
  | [] => q/2
  | a::w => nextBin q a (bin q w)

theorem bin_cap (hq : 0<q) (w : Word) : bin q w < q := by
  induction w with
  | nil => simp only [bin]; omega
  | cons a w ih => cases a <;> simp only [bin,nextBin] <;> omega

theorem unit_posterior (w : Word) : 0≤x w ∧ x w≤1 := by
  induction w with
  | nil => simp only [x]; grind
  | cons a w ih => cases a <;> simp only [x] <;> grind

def Band (j : Nat) (y : Rat) : Prop := (j:Rat)≤y ∧ y≤(j:Rat)+1

theorem halves (j : Nat) :
    2*(((j/2):Nat):Rat)≤(j:Rat) ∧ (j:Rat)+1≤2*(((j/2):Nat):Rat)+2 := by
  have a := Rat.natCast_le_natCast.mpr (show 2*(j/2)≤j by omega)
  have b := Rat.natCast_le_natCast.mpr (show j+1≤2*(j/2)+2 by omega)
  simp only [Rat.natCast_mul,Rat.natCast_add] at a b
  grind

theorem minus_one (hq : 0<q) : ((q-1:Nat):Rat)+1=(q:Rat) := by
  have e := congrArg (fun i : Nat => (i:Rat)) (show q-1+1=q by omega)
  simp [Rat.natCast_add] at e
  exact e

theorem bins_bound (hq : 0<q) (w : Word) : Band (bin q w) ((q:Rat)*x w) := by
  induction w with
  | nil =>
    have := halves q
    simp only [bin,Band,x]
    grind
  | cons a w ih =>
    unfold Band at ih
    cases a with
    | A => simp only [bin,nextBin,x,Band]; grind
    | B =>
      have := minus_one hq
      simp only [bin,nextBin,x,Band]
      grind
    | L =>
      have := halves (bin q w)
      simp only [bin,nextBin,x,Band]
      grind
    | H =>
      have b := halves (q + bin q w)
      rw [Rat.natCast_add] at b
      simp only [bin,nextBin,x,Band]
      grind

theorem odd_half (odd : q%2=1) : (q:Rat)=2*((q/2:Nat):Rat)+1 := by
  have h := congrArg (fun i : Nat => (i:Rat)) (show q=2*(q/2)+1 by omega)
  simp only [Rat.natCast_mul,Rat.natCast_add] at h
  grind

/-- For odd q the right endpoint of a closed bin is possible only at x=1. -/
theorem right_edge (odd : q%2=1) (w : Word) :
    (q:Rat)*x w = (bin q w:Rat)+1 → x w=1 := by
  have hq : 0<q := by omega
  induction w with
  | nil =>
    have := odd_half odd
    simp only [bin,x]
    grind
  | cons a w ih =>
    have b := (bins_bound hq w).2
    cases a with
    | A => simp only [bin,nextBin,x]; grind
    | B => simp only [bin,nextBin,x,imp_true_iff]
    | L =>
      have h := halves (bin q w)
      have o := odd_half odd
      have cap := Rat.natCast_le_natCast.mpr (show bin q w+1≤q from bin_cap hq w)
      rw [Rat.natCast_add] at cap
      have h₁ := Rat.natCast_le_natCast.mpr (show (bin q w)/2 ≤ q/2 by
        have := bin_cap hq w; omega)
      have h₂ : ((bin q w)/2 < q/2) ∨ ((bin q w)/2=q/2) := by
        have := bin_cap hq w; omega
      simp only [bin,nextBin,x]
      intro e
      have v : x w = 1 := ih (by grind)
      rcases h₂ with l|l
      · have c := Rat.natCast_le_natCast.mpr (show (bin q w)/2+1≤q/2 by omega)
        rw [Rat.natCast_add] at c
        grind
      · grind
    | H =>
      have h := halves (q + bin q w)
      rw [Rat.natCast_add] at h
      simp only [bin,nextBin,x]
      intro e
      have v := ih (by grind)
      grind

theorem odd_unique (odd : q%2=1) (u v : Word) (e : x u=x v) :
    bin q u=bin q v := by
  have hq : 0<q := by omega
  have a := bins_bound hq u
  have b := bins_bound hq v
  unfold Band at a b
  have c := right_edge odd u
  have d := right_edge odd v
  have h₁ := Rat.natCast_le_natCast.mpr (show bin q u+1≤q from bin_cap hq u)
  have h₂ := Rat.natCast_le_natCast.mpr (show bin q v+1≤q from bin_cap hq v)
  rw [Rat.natCast_add] at h₁ h₂
  by_cases k : bin q u=bin q v
  · exact k
  · rcases (show bin q u+1≤bin q v ∨ bin q v+1≤bin q u by omega) with l|l
    · have t := Rat.natCast_le_natCast.mpr l
      rw [Rat.natCast_add] at t
      grind
    · have t := Rat.natCast_le_natCast.mpr l
      rw [Rat.natCast_add] at t
      grind

def center (q j : Nat) : Rat := ((j:Rat)+1/2)/(q:Rat)
def rad (q : Nat) : Rat := (1/2)/(q:Rat)

theorem rad_scale (hq : 0<q) : 2*(q:Rat)*rad q=1 := by
  have hp : 0 < (q:Rat) := Rat.natCast_pos.mpr hq
  have e : rad q * (q:Rat) = 1/2 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  grind

theorem fit (hq : 0<q) (v : Rat) (h : Band j ((q:Rat)*v)) :
    center q j ≤ v + rad q ∧ v ≤ center q j + rad q := by
  have hp : 0 < (q:Rat) := Rat.natCast_pos.mpr hq
  have c : center q j * (q:Rat) = (j:Rat)+1/2 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have e : rad q * (q:Rat) = 1/2 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  unfold Band at h
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;> grind

def fixed (hq : 0<q) : Forecast q := ⟨bin q,bin_cap hq,fun _ => center q⟩

theorem fixed_accurate (hq : 0<q) : Accurate (fixed hq) (rad q) := by
  intro w
  exact fit hq (x w) (bins_bound hq w)

theorem fixed_causal (hq : 0<q) : Causal (fixed hq) := by
  intro a u v _ k
  exact congrArg (nextBin q a) k

theorem fixed_tied (hq : 0<q) (odd : q%2=1) : Global (fixed hq) := by
  intro u v e
  exact congrArg (center q) (odd_unique odd u v e)

/-- Allocate a spare, unreachable label if a budget exceeds the active count. -/
def spare (hq : 0<q) : Forecast (q+1) :=
  ⟨bin q, fun w => Nat.lt_succ_of_lt (bin_cap hq w), fun _ => center q⟩

theorem spare_accurate (hq : 0<q) : Accurate (spare hq) (rad q) := by
  intro w
  exact fit hq (x w) (bins_bound hq w)

theorem spare_causal (hq : 0<q) : Causal (spare hq) := by
  intro a u v _ k
  exact congrArg (nextBin q a) k

theorem spare_tied (hq : 0<q) (odd : q%2=1) : Global (spare hq) := by
  intro u v e
  exact congrArg (center q) (odd_unique odd u v e)


/-- Offline: recompute the half-open cell directly from the full posterior. -/
def cell (q : Nat) (u : Rat) := min (q-1) ((q:Rat)*u).floor.toNat

def recode (hq : 0<q) : Forecast q where
  tag := fun w => cell q (x w)
  cap := fun _ => by unfold cell; omega
  out := fun _ => center q

theorem cell_band (hq : 0<q) {u : Rat} (h : 0≤u ∧ u≤1) :
    Band (cell q u) ((q:Rat)*u) := by
  have qp := Rat.natCast_pos.mpr hq
  have h0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=q)) h.1
  have h1 := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.natCast_nonneg (a:=q))
  have low : (0:Int)≤((q:Rat)*u).floor := Rat.le_floor_iff.mpr (by grind)
  have eq : ((((q:Rat)*u).floor.toNat:Nat):Rat)=(((q:Rat)*u).floor:Rat) := by
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg low]
  have a := Rat.floor_le ((q:Rat)*u)
  have b := Rat.lt_floor_add_one ((q:Rat)*u)
  unfold Band cell
  by_cases k : q-1 ≤ ((q:Rat)*u).floor.toNat
  · rw [Nat.min_eq_left k]
    have c := Rat.natCast_le_natCast.mpr k
    have d := minus_one hq
    grind
  · rw [Nat.min_eq_right (by omega)]
    grind

theorem recode_accurate (hq : 0<q) : Accurate (recode hq) (rad q) :=
  fun w => fit hq (x w) (cell_band hq (unit_posterior w))

theorem recode_tied (hq : 0<q) : Global (recode hq) := by
  intro u v e
  simp only [say,recode,e]

def Stationary (p : Forecast q) :=
  (∀ (a : Letter) (u v : Word), p.tag u=p.tag v → p.tag (a::u)=p.tag (a::v)) ∧
  (∀ n m j, p.out n j=p.out m j)

theorem fixed_stat (hq : 0<q) : Stationary (fixed hq) :=
  ⟨fun a _ _ k => congrArg (nextBin q a) k,fun _ _ _ => rfl⟩

theorem spare_stat (hq : 0<q) : Stationary (spare hq) :=
  ⟨fun a _ _ k => congrArg (nextBin q a) k,fun _ _ _ => rfl⟩

theorem stat_causal {p : Forecast q} (h : Stationary p) : Causal p :=
  fun a u v _ e => h.1 a u v e

theorem global_tie {p : Forecast q} (h : Global p) : Tie p :=
  fun u v _ e => h u v e

theorem rad_min (hq : 0<q) {r : Rat} (h : 1 ≤ 2*(q:Rat)*r) : rad q≤r := by
  have a := rad_scale hq
  have b := Rat.natCast_pos.mpr hq
  apply Rat.le_of_mul_le_mul_left (c:=2*(q:Rat)) _ (by grind)
  grind

theorem witness (hq : 0<q) :
    (∃ p : Forecast q, Accurate p (rad q) ∧ Global p) ∧
    (∃ p : Forecast q, Accurate p (rad q) ∧ Stationary p) ∧
    (∀ (p : Forecast q) r, Accurate p r → rad q≤r) :=
  ⟨⟨_, recode_accurate hq, recode_tied hq⟩,⟨_, fixed_accurate hq, fixed_stat hq⟩,
   fun p _ g => rad_min hq (offline_lb p g)⟩

theorem odd_sharp (odd : q%2=1) :
    (∃ p : Forecast q, Accurate p (rad q) ∧ Stationary p ∧ Global p) ∧
    (∀ (p : Forecast q) r, Accurate p r → rad q≤r) := by
  have hq : 0<q := by omega
  exact ⟨⟨_,fixed_accurate hq,fixed_stat hq,fixed_tied hq odd⟩,(witness hq).2.2⟩

theorem even_sharp {h : Nat} (hh : 1≤h) :
    (∃ p : Forecast (2*h+1+1), Accurate p (rad (2*h+1)) ∧ Stationary p ∧ Global p) ∧
    (∀ (p : Forecast (2*h+1+1)) r, Accurate p r → Causal p → Tie p → rad (2*h+1)≤r) := by
  have hq : 0<2*h+1 := by omega
  exact ⟨⟨_,spare_accurate hq,spare_stat hq,spare_tied hq (by omega)⟩,
   fun p _ g c t => rad_min hq (even_lb hh p c g (tie_middle p t))⟩

end PassiveGrid

#print axioms PassiveGrid.bin_cap
#print axioms PassiveGrid.unit_posterior
#print axioms PassiveGrid.halves
#print axioms PassiveGrid.minus_one
#print axioms PassiveGrid.bins_bound
#print axioms PassiveGrid.odd_half
#print axioms PassiveGrid.right_edge
#print axioms PassiveGrid.odd_unique
#print axioms PassiveGrid.rad_scale
#print axioms PassiveGrid.fit
#print axioms PassiveGrid.fixed_accurate
#print axioms PassiveGrid.fixed_causal
#print axioms PassiveGrid.fixed_tied
#print axioms PassiveGrid.spare_accurate
#print axioms PassiveGrid.spare_causal
#print axioms PassiveGrid.spare_tied
#print axioms PassiveGrid.cell_band
#print axioms PassiveGrid.recode_accurate
#print axioms PassiveGrid.recode_tied
#print axioms PassiveGrid.fixed_stat
#print axioms PassiveGrid.spare_stat
#print axioms PassiveGrid.stat_causal
#print axioms PassiveGrid.global_tie
#print axioms PassiveGrid.rad_min
#print axioms PassiveGrid.witness
#print axioms PassiveGrid.odd_sharp
#print axioms PassiveGrid.even_sharp
