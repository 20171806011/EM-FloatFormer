import MirrorAxes

/-! The reflected 54-cycle has exact online price 55, even at the coarsest level. -/

open scoped InnerProductSpace
open Real
noncomputable section
namespace Feedback.Mirror.FiftyFive

variable {i d k r : ℕ} {x y : ℝ} {G : Finset ℝ}
variable {J I M K U : Type} [Fintype J] [Fintype M] [Fintype K] [Fintype U]
variable {a : Facing J} {s : I → Bool}

def X : ℝ := 17895697/44739243
def T : ℝ := 1639710608763329740800/2149201593201463960069
def gap : ℝ := 372827/750599943487488

theorem T_valid : unitPt T := by norm_num [unitPt,T]

theorem X_inside : 0<X ∧ X<1/2 := by norm_num [X]

theorem X_at : f T X = 2/5 := by
  rw [formula]
  norm_num [X,T,R,A,B]

theorem X_root : root T = X := by
  obtain ⟨ha,hb⟩ := root_law T_valid
  have hc := (sandwich T_valid ha (show unitPt X by norm_num [unitPt,X])).1
  rw [hb,X_at,sub_self,abs_zero] at hc
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [hc]) (abs_nonneg _)))

/-- Test both adjacent multiples of 44739243 via exact remainders. -/
def safeD (d : ℕ) : Bool :=
  let r := 17895697*d % 44739243
  decide (372827*d ≤ 16777216*r ∧ 372827*d ≤ 16777216*(44739243-r))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem scan :
    (List.range 27).all (fun i => (List.range 27).all (fun j =>
      safeD (2^i-2^j) && safeD (2^i+2^j))) = true := by
  decide +kernel

theorem safe_on_mesh (hr : r≤27) (hd : d ∈ denoms r) : safeD d = true := by
  obtain ⟨⟨i,j⟩,h,h'⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
  have row := List.all_eq_true.mp scan i (List.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hr))
  have p := List.all_eq_true.mp row j (List.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hr))
  simp only [Finset.mem_insert,Finset.mem_singleton] at h'
  rcases h' with rfl|rfl
  · exact (Bool.and_eq_true _ _ |>.mp p).1
  exact (Bool.and_eq_true _ _ |>.mp p).2

/-- Cross-multiplied inequality, valid for any nonnegative numerator. -/
theorem integer_gap (hr : r≤27) (hd : d ∈ denoms r) (n : ℕ) :
    372827*d + 750599943487488*n ≤ 300239974039552*d ∨
    372827*d + 300239974039552*d ≤ 750599943487488*n := by
  have h := safe_on_mesh hr hd
  simp only [safeD,decide_eq_true_eq] at h
  by_cases hn : n≤17895697*d / 44739243
  · left; omega
  right; omega

theorem distance (hr : r≤27) (hd : d ∈ denoms r) (n : ℕ) :
    gap ≤ |(n:ℝ)/d-X| := by
  by_cases hz : d=0
  · norm_num [hz,gap,X]
  have hp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hz
  rcases integer_gap hr hd n with h|h
  · have hl : 372827*(d:ℝ)+750599943487488*n ≤ 300239974039552*d := by exact_mod_cast h
    apply le_trans _ (neg_le_abs _)
    rw [neg_sub,le_sub_comm,div_le_iff₀ hp]
    unfold gap X
    linarith only [hl]
  have hr : 372827*(d:ℝ)+300239974039552*d ≤ 750599943487488*n := by exact_mod_cast h
  apply le_trans _ (le_abs_self _)
  rw [le_sub_iff_add_le,le_div_iff₀ hp]
  unfold gap X
  linarith only [hr]

/-- A minimizer at r=27 (and already at r=26). -/
theorem tight (hr : 26≤r) : ∃ z∈mesh r, |z-X|=gap := by
  refine ⟨20132659/50331648,Finset.mem_biUnion.mpr ⟨50331648,?_,?_⟩,by norm_num [gap,X]⟩
  · exact Finset.mem_biUnion.mpr ⟨(25,24),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hr
  norm_num at h
  exact Finset.mem_image.mpr ⟨20132659,Finset.mem_range.mpr (by omega),by norm_num⟩

theorem forbidden (k : ℕ) (hr : r≤27) : ¬hits r X (2*traceWidth 3 k) := by
  rintro ⟨v,hv,he⟩
  obtain ⟨D,hD,hh⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hh
  have ht := (distance hr hD n).trans he
  unfold gap at ht
  linarith only [ht,narrow k]

/-- If a ray dies at step i, its point and its reflection both have
denominator 2^i+2^i in the collision grid. This keeps zero OUT of the count. -/
theorem zero_hit (hi : i<r) (hx : unitPt x) (hz : stripDigit x i=0)
    (he : |x-X| ≤ 2*traceWidth 3 k ∨ |(1-x)-X| ≤ 2*traceWidth 3 k) :
    hits r X (2*traceWidth 3 k) := by
  have hd : 2^i+2^i ∈ denoms r :=
    Finset.mem_biUnion.mpr ⟨(i,i),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hi⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hu : 2^i+2^i ≤ (2:ℕ)^r := by
    have h : (2:ℕ)^(i+1)≤2^r := Nat.pow_le_pow_right (by decide) hi
    rw [pow_succ] at h
    omega
  unfold stripDigit at hz
  rcases he with he|he
  · refine exact_mesh (p:=2*⌊(2:ℝ)^i*x⌋) hd hu (by positivity) hx ?_ he
    push_cast
    linarith only [hz]
  have hy : unitPt (1-x) := by constructor <;> linarith only [hx.1,hx.2]
  refine exact_mesh (p:=2*((2:ℤ)^i-⌊(2:ℝ)^i*x⌋)) hd hu (by positivity) hy ?_ he
  push_cast
  linarith only [hz]

/-- Sharpen the parent collision test by one slot: use G, not G ∪ {0}. -/
theorem forced (hg : CutsIn G) (hf : Forward G) (hx : x∈G) (hy : y∈G)
    (he : |x-X| ≤ 2*traceWidth 3 k) (hh : |(1-y)-X| ≤ 2*traceWidth 3 k)
    (hr : r≤27) : 2*r ≤ G.card := by
  by_contra! hfew
  have ux : unitPt x := ⟨(hg _ hx).1.le,(hg _ hx).2.le⟩
  have uy : unitPt y := ⟨(hg _ hy).1.le,(hg _ hy).2.le⟩
  let F : Bool × Fin r → ℝ := fun z => stripDigit (if z.1 then x else y) z.2.val
  have h₀ : Set.MapsTo F ↑(Finset.univ : Finset (Bool × Fin r)) ↑G := by
    rintro ⟨b,i⟩ _
    cases b <;> simp only [F]
    · exact (Finset.mem_insert.mp (wall_orbit hg hf hy i.val)).resolve_left
        (fun hz => forbidden k hr (zero_hit i.isLt uy hz (.inr hh)))
    exact (Finset.mem_insert.mp (wall_orbit hg hf hx i.val)).resolve_left
      (fun hz => forbidden k hr (zero_hit i.isLt ux hz (.inl he)))
  have hc : G.card < (Finset.univ : Finset (Bool × Fin r)).card := by simpa using hfew
  obtain ⟨⟨b,i⟩,_,⟨c,j⟩,_,hn,h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc h₀
  apply forbidden k hr
  cases b <;> cases c <;> simp only [F] at h
  · have hn' : i≠j := by intro hi; exact hn (hi ▸ rfl)
    rcases lt_or_gt_of_ne hn' with h'|h'
    · exact self_reflected j.isLt h' uy hh h.symm
    exact self_reflected i.isLt h' uy hh h
  · exact cross_hit j.isLt i.isLt ux uy he hh h.symm
  · exact cross_hit i.isLt j.isLt ux uy he hh h
  have hn' : i≠j := by intro hi; exact hn (hi ▸ rfl)
  rcases lt_or_gt_of_ne hn' with h'|h'
  · exact self_hit j.isLt h' ux he h.symm
  exact self_hit i.isLt h' ux he h

theorem lower (hb : Function.Surjective s) (hk : Fintype.card K=4)
    (h : settingFits (n:=3) (by decide) a s M K U k (line T)) :
    55 ≤ Fintype.card M := by
  obtain ⟨G,hg,hf,hm,x,hx,y,hy,he,hh⟩ := necessary hb hk T_valid h
  rw [X_root] at he hh
  exact le_trans (Nat.succ_le_succ (forced hg hf hx hy he hh (r:=27) le_rfl)) hm

theorem other_side : stripDigit X 27 = 1-X := by
  have h : ⌊(2:ℝ)^27*X⌋=(53687090:ℤ) := Int.floor_eq_iff.mpr (by norm_num [X])
  rw [stripDigit,h]
  norm_num [X]

theorem returns : stripDigit X 54 = X := by
  have h : ⌊(2:ℝ)^54*X⌋=(7205759323262157:ℤ) := Int.floor_eq_iff.mpr (by norm_num [X])
  rw [stripDigit,h]
  norm_num [X]

def wheel : Finset ℝ := ((Finset.range 54).image (stripDigit X)).erase 0

theorem wheel_capacity : wheel.card≤54 :=
  Finset.card_erase_le.trans (Finset.card_image_le.trans_eq (Finset.card_range _))

theorem wheel_inside : CutsIn wheel := by
  intro c hc
  obtain ⟨hz,hh⟩ := Finset.mem_erase.mp hc
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
  exact ⟨lt_of_le_of_ne (digit_bounds _ _).1 (Ne.symm hz),(digit_bounds _ _).2⟩

theorem wheel_left : X ∈ wheel := by
  refine Finset.mem_erase.mpr ⟨X_inside.1.ne',Finset.mem_image.mpr
    ⟨0,Finset.mem_range.mpr (by decide),?_⟩⟩
  exact digit_zero X_inside.1.le (by norm_num [X])

theorem wheel_right : 1-X ∈ wheel :=
  Finset.mem_erase.mpr ⟨by norm_num [X],Finset.mem_image.mpr
    ⟨27,Finset.mem_range.mpr (by decide),other_side⟩⟩

theorem wheel_closed : Forward wheel := by
  intro c hc
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hc).2
  rw [strip_twice]
  rcases (Nat.succ_le_of_lt (Finset.mem_range.mp hj)).eq_or_lt with h|h
  · rw [show j+1=54 from h,returns]
    exact .inr wheel_left
  by_cases hz : stripDigit X (j+1) = 0
  · exact .inl hz
  exact .inr (Finset.mem_erase.mpr ⟨hz, Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)⟩)

theorem wheel_size : wheel.card=54 := by
  apply le_antisymm wheel_capacity
  apply forced (r:=27) (k:=0) wheel_inside wheel_closed wheel_left wheel_right _ _ le_rfl
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (width_scale (by decide : 2≤3) 0).1.1.le
  rw [sub_sub_cancel,sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (width_scale (by decide : 2≤3) 0).1.1.le

theorem tube_value (b : ℝ) :
    tubeCost (light (f T)) 3 b = 9/64*(1/5+b) := by
  rw [tubeCost,dialPrice,light_span (law T_valid),floorCost,d3]
  ring

theorem at_floor (a : Facing J) (s : I → Bool)
    (hk : 4 ≤ Fintype.card K) (hu : 8 ≤ Fintype.card U) (hm : 55 ≤ Fintype.card M) :
    fogFits true (litFog (law T_valid) a ∘ axisAt s) M K U (9/320) := by
  have h := mirror_compiler a s T_valid (show unitPt 0 by norm_num [unitPt]) hk hu
    wheel_inside wheel_closed (show wheel.card+1≤Fintype.card M by rwa [wheel_size])
    wheel_left wheel_right X_inside.2 (by rw [X_at]; norm_num)
  rw [tube_value,show (9:ℝ)/64*(1/5+11*0^2)=9/320 by norm_num] at h
  exact h

/-- The plateau includes the entire *closed* excess-risk band, not just sampled levels. -/
theorem price_iff {e : ℝ} (hb : Function.Surjective s) (hk : Fintype.card K=4)
    (hu : 8≤Fintype.card U) (hlo : 9/320≤e)
    (hhi : e≤9/64*(1/5+(1/524288000000)^2/480)) :
    fogFits true (litFog (law T_valid) a ∘ axisAt s) M K U e ↔ 55 ≤ Fintype.card M := by
  constructor
  · intro ht
    apply lower (k:=0) (a:=a) (U:=U) hb hk
    refine ⟨line_ok T_valid,raise_risk ht ?_⟩
    rw [← show f T = perturbed 3 (line T) from rfl,tube_value,d3,traceWidth,nu3]
    norm_num [pix] at hhi ⊢
    exact hhi
  exact fun hm => raise_risk (at_floor a s hk.ge hu hm) hlo

theorem exact_price (a : Facing J) (hb : Function.Surjective s)
    (hk : Fintype.card K=4) (hu : 8≤Fintype.card U) (k : ℕ) :
    names a s K U T k = 55 := by
  apply le_antisymm
  · have hm : 55 ≤ Fintype.card (Fin 55) := by rw [Fintype.card_fin]
    refine price_at (show settingFits (n:=3) (by decide) a s (Fin 55) K U k (line T) from
      ⟨line_ok T_valid,raise_risk (at_floor a s hk.ge hu hm) ?_⟩)
    rw [← show f T = perturbed 3 (line T) from rfl,tube_value,d3]
    norm_num
    linarith only [sq_nonneg (traceWidth 3 k)]
  have h := lower hb hk (price_attains (by decide : 2≤3) a s (line_ok T_valid) hk.ge hu k)
  rw [Fintype.card_fin] at h
  exact h

end Feedback.Mirror.FiftyFive
end

#print axioms Feedback.Mirror.FiftyFive.T_valid
#print axioms Feedback.Mirror.FiftyFive.X_inside
#print axioms Feedback.Mirror.FiftyFive.X_at
#print axioms Feedback.Mirror.FiftyFive.X_root
#print axioms Feedback.Mirror.FiftyFive.scan
#print axioms Feedback.Mirror.FiftyFive.safe_on_mesh
#print axioms Feedback.Mirror.FiftyFive.integer_gap
#print axioms Feedback.Mirror.FiftyFive.distance
#print axioms Feedback.Mirror.FiftyFive.tight
#print axioms Feedback.Mirror.FiftyFive.forbidden
#print axioms Feedback.Mirror.FiftyFive.zero_hit
#print axioms Feedback.Mirror.FiftyFive.forced
#print axioms Feedback.Mirror.FiftyFive.lower
#print axioms Feedback.Mirror.FiftyFive.other_side
#print axioms Feedback.Mirror.FiftyFive.returns
#print axioms Feedback.Mirror.FiftyFive.wheel_capacity
#print axioms Feedback.Mirror.FiftyFive.wheel_inside
#print axioms Feedback.Mirror.FiftyFive.wheel_left
#print axioms Feedback.Mirror.FiftyFive.wheel_right
#print axioms Feedback.Mirror.FiftyFive.wheel_closed
#print axioms Feedback.Mirror.FiftyFive.wheel_size
#print axioms Feedback.Mirror.FiftyFive.tube_value
#print axioms Feedback.Mirror.FiftyFive.at_floor
#print axioms Feedback.Mirror.FiftyFive.price_iff
#print axioms Feedback.Mirror.FiftyFive.exact_price
