import Std

namespace LateReadout

def sgn (a : Bool) : Int := if a then -1 else 1

def targets (a b c d : Bool) : Int × Int × Int × Int :=
  let r := sgn a
  let i := sgn b
  let t := sgn c
  let j := sgn d
  (r*t-i*j,r*j+i*t,r*t+i*j,i*t-r*j)

def smallEarlyPhase (a b c d : Bool) : Int × Int × Int :=
  (sgn a*sgn c, sgn a*sgn b, sgn c*sgn d)

def twoEarlyPhase (a b c d : Bool) : Int × Int × Int :=
  (sgn a*sgn c, sgn b*sgn c, sgn c*sgn d)

def lateTwo (u v w : Int) : Int × Int × Int × Int :=
  (u*(1-v*w),u*(w+v),u*(1+v*w),u*(v-w))

def lateOne (u t w : Int) : Int × Int × Int × Int :=
  (u-t*w,u*w+t,u+t*w,t-u*w)

theorem phase_one_late_two_exact (a b c d : Bool) :
    let (u,v,w) := smallEarlyPhase a b c d
    lateTwo u v w = targets a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem phase_two_late_one_exact (a b c d : Bool) :
    let (u,t,w) := twoEarlyPhase a b c d
    lateOne u t w = targets a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem covariance_values_recover_triple (a b c d a' b' c' d' : Bool)
    (same : targets a b c d = targets a' b' c' d') :
    smallEarlyPhase a b c d = smallEarlyPhase a' b' c' d' := by
  revert same
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases a' <;> cases b' <;> cases c' <;> cases d' <;> decide

theorem both_record_flips_preserve_targets (a b c d : Bool) :
    targets (!a) (!b) (!c) (!d) = targets a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem invariant_product_factors_same_toggle {X Y : Type}
    (f : X → Bool) (g : Y → Bool) (flipX : X → X) (flipY : Y → Y)
    (h : ∀ x y, Bool.xor (f (flipX x)) (g (flipY y)) = Bool.xor (f x) (g y)) :
    ∀ x y, Bool.xor (f (flipX x)) (f x) = Bool.xor (g (flipY y)) (g y) := by
  intro x y
  have e := h x y
  cases hxf : f (flipX x) <;> cases hx : f x <;>
    cases hyf : g (flipY y) <;> cases hy : g y <;> simp_all

theorem invariant_toggle_constant_on_left {X Y : Type}
    (f : X → Bool) (g : Y → Bool) (flipX : X → X) (flipY : Y → Y) (y₀ : Y)
    (h : ∀ x y, Bool.xor (f (flipX x)) (g (flipY y)) = Bool.xor (f x) (g y)) :
    ∃ bit, ∀ x, Bool.xor (f (flipX x)) (f x) = bit := by
  exact ⟨Bool.xor (g (flipY y₀)) (g y₀),
    fun x => invariant_product_factors_same_toggle f g flipX flipY h x y₀⟩

theorem xor_equal_codes_cross_swapped (a b c d : Bool)
    (same : Bool.xor a b = Bool.xor c d) : Bool.xor a d = Bool.xor c b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Equal sums at the original and cross-swapped pairs force equal
    residue mod two for the left phase. -/
theorem mod4_fiber_collision_implies_same_left_parity (x y x' y' : Fin 4)
    (same : (x.val+y.val)%4 = (x'.val+y'.val)%4)
    (cross : (x.val+y'.val)%4 = (x'.val+y.val)%4) :
    x.val%2=x'.val%2 := by omega

def quadrant (q : Fin 4) : Bool × Bool :=
  if q.val=0 then (false,false)
  else if q.val=1 then (true,false)
  else if q.val=2 then (true,true)
  else (false,true)

def productPhaseTarget (s : Nat) : Int × Int :=
  if s%4=0 then (0,2)
  else if s%4=1 then (-2,0)
  else if s%4=2 then (0,-2)
  else (2,0)

theorem gaussian_quadrants_product_result :
    ∀ x y : Fin 4,
      let (a,b) := quadrant x
      let (c,d) := quadrant y
      let out := targets a b c d
      (out.1,out.2.1) = productPhaseTarget (x.val+y.val) := by decide

def quadrantTargets (x y : Fin 4) : Int × Int × Int × Int :=
  let (a,b) := quadrant x
  let (c,d) := quadrant y
  targets a b c d

theorem same_sum_and_parity_determine_both :
    ∀ x y x' y' : Fin 4,
      (x.val+y.val)%4 = (x'.val+y'.val)%4 →
      x.val%2 = x'.val%2 →
      quadrantTargets x y = quadrantTargets x' y' := by decide

def sumOver {I : Type} (xs : List I) (f : I → Int) : Int :=
  match xs with
  | [] => 0
  | x::xs => f x + sumOver xs f

theorem sumOver_zero {I : Type} (xs : List I) (f : I → Int)
    (h : ∀ x, x ∈ xs → f x=0) : sumOver xs f=0 := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    rw [sumOver, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rfl

theorem sumOver_unique {I : Type} [DecidableEq I] (xs : List I) (f : I → Int)
    (nd : xs.Nodup) (i : I) (hi : i ∈ xs)
    (h : ∀ j, j∈xs → j≠i → f j=0) :
    sumOver xs f=f i := by
  induction xs with
  | nil => simp at hi
  | cons x tail ih =>
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.mp hi with he | ht
    · subst x
      have rest := sumOver_zero tail f (fun z hz => h z (by simp [hz])
        (fun ez => nd.1 (ez ▸ hz)))
      simp [sumOver,rest]
    · have neq : x ≠ i := by
        intro ex
        subst x
        exact nd.1 ht
      rw [sumOver,h x (by simp) neq,ih nd.2 ht (fun j hj hji => h j (by simp [hj]) hji)]
      simp

def cfg {I : Type} [DecidableEq I] (row : Option (I×Fin 3)) (i : I) : Fin 4 :=
  match row with
  | none => 0
  | some (j,k) => if j=i then k.succ else 0

def impulse {I : Type} [DecidableEq I] (w : Option (I×Fin 3) → I → Int)
    (row : Option (I×Fin 3)) (i : I) (label : Fin 4) : Int :=
  if cfg row i=label then w row i else 0

theorem nonbase_impulse_only_one_row {I : Type} [DecidableEq I]
    (row : Option (I×Fin 3)) (i : I) (k : Fin 3) :
    cfg row i = k.succ ↔ row = some (i,k) := by
  have hn : (0 : Fin 4) ≠ k.succ := by
    intro e
    have ev := congrArg (fun z : Fin 4 => z.val) e
    change 0 = k.val+1 at ev
    omega
  cases row with
  | none => simp [cfg,hn]
  | some pair =>
    obtain ⟨j,l⟩ := pair
    by_cases h : j=i
    · subst j
      simp [cfg]
    · simp [cfg,h,hn]

theorem every_changed_row_coefficient_zero {I : Type} [DecidableEq I]
    (rows : List (Option (I×Fin 3))) (nd : rows.Nodup)
    (w : Option (I×Fin 3) → I → Int) (c : Option (I×Fin 3) → Int)
    (hw : ∀ row i, w row i ≠ 0)
    (ann : ∀ i k, sumOver rows (fun row => c row*impulse w row i k)=0)
    (i : I) (k : Fin 3) (mem : some (i,k) ∈ rows) :
    c (some (i,k))=0 := by
  have eq := sumOver_unique rows (fun row => c row*impulse w row i k.succ)
    nd (some (i,k)) mem (by
      intro row hr neq
      have hn : cfg row i ≠ k.succ := fun he => neq ((nonbase_impulse_only_one_row row i k).mp he)
      simp [impulse,hn])
  rw [ann i k.succ] at eq
  have same := (nonbase_impulse_only_one_row (some (i,k)) i k).mpr rfl
  simp only [impulse,same,if_true] at eq
  exact (Int.mul_eq_zero.mp eq.symm).elim id (fun hz => (hw _ _ hz).elim)

theorem every_witness_row_coefficient_zero {I : Type} [DecidableEq I] (i₀ : I)
    (rows : List (Option (I×Fin 3))) (nd : rows.Nodup)
    (w : Option (I×Fin 3) → I → Int) (c : Option (I×Fin 3) → Int)
    (hw : ∀ row i, w row i ≠ 0)
    (ann : ∀ i k, sumOver rows (fun row => c row*impulse w row i k)=0) :
    ∀ row, row∈rows → c row=0 := by
  intro row mem
  cases row with
  | some v =>
    exact every_changed_row_coefficient_zero rows nd w c hw ann v.1 v.2 mem
  | none =>
    have eq := sumOver_unique rows (fun q => c q*impulse w q i₀ 0)
      nd none mem (by
        intro q hq ne
        cases q with
        | none => exact (ne rfl).elim
        | some v =>
          have e := every_changed_row_coefficient_zero rows nd w c hw ann v.1 v.2 hq
          simp [e])
    rw [ann i₀ 0] at eq
    simp only [impulse,cfg,if_true] at eq
    exact (Int.mul_eq_zero.mp eq.symm).elim id (fun hz => (hw _ _ hz).elim)

theorem width_count_for_minimum_phase_fails_quadratic (m passive : Nat)
    (hm : 0<m) (limited : passive≤2*m) : passive+1 < 3*m+1 := by
  omega

#print axioms phase_one_late_two_exact
#print axioms phase_two_late_one_exact
#print axioms covariance_values_recover_triple
#print axioms both_record_flips_preserve_targets
#print axioms invariant_product_factors_same_toggle
#print axioms invariant_toggle_constant_on_left
#print axioms xor_equal_codes_cross_swapped
#print axioms mod4_fiber_collision_implies_same_left_parity
#print axioms gaussian_quadrants_product_result
#print axioms same_sum_and_parity_determine_both
#print axioms sumOver_zero
#print axioms sumOver_unique
#print axioms nonbase_impulse_only_one_row
#print axioms every_changed_row_coefficient_zero
#print axioms every_witness_row_coefficient_zero
#print axioms width_count_for_minimum_phase_fails_quadratic

end LateReadout

