import TwoOuter

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section DeskPlan

variable {P : Model} {d : Profile} {n k m : ℕ} {E : Finset ℝ} {C : ℝ} {s online : Bool}

def wordCell (E : Finset ℝ) (w : Word) := leftCell E (coord_in w).1

theorem next_cell (h : CutsIn E) (j : Cell E) :
    ∃ y,unitPt y ∧ j.val<y ∧ solid E j.val y ∧ ∀ w,wordCell E w=j → coord w≤y := by
  let S := (insert 1 E : Finset ℝ).filter (fun x => j.val<x)
  have h₀ := cell_bounded h j
  have h₁ : 1∈S := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,h₀.2⟩
  let y := S.min' ⟨1,h₁⟩
  have hy : y∈S := Finset.min'_mem _ _
  obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hy
  refine ⟨y,⟨h₀.1.trans hl.le,Finset.min'_le _ _ h₁⟩,hl,?_,?_⟩
  · intro z hz hx hh
    have he : z∈S := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz,hx⟩
    exact hh.not_ge (Finset.min'_le _ _ he)
  intro w hw
  by_contra! hh
  rcases Finset.mem_insert.mp hu with h'|h'
  · exact (coord_lt w).not_ge (h' ▸ hh.le)
  have hg := cell_greatest (coord_in w).1 (Finset.mem_insert_of_mem h') hh.le
  change y≤(wordCell E w).val at hg
  rw [hw] at hg
  exact hl.not_ge hg

structure Desk (P : Model) (d : Profile) (n : ℕ) (C : ℝ) (E : Finset ℝ) where
  aim : Cell E → Action
  slot : Cell E → ℕ
  limit : ∀ j,slot j<n
  success : ∀ w,loadAt P d n (slot (wordCell E w)) (coord w) (aim (wordCell E w))≤C

theorem desk_exists (h : CutsIn E) (hc : coversLoad P d n E C) :
    Nonempty (Desk P d n C E) := by
  have hh (j : Cell E) :
      ∃ i,∃ a : Action,i<n ∧ ∀ w,wordCell E w=j → loadAt P d n i (coord w) a≤C := by
    obtain ⟨y,hy,hl,hs,hw⟩ := next_cell h j
    have hx : unitPt j.val := ⟨(cell_bounded h j).1,(cell_bounded h j).2.le⟩
    obtain ⟨i,hi,a,h₀,h₁⟩ := hc _ _ hx hy hl.le hs
    refine ⟨_,a,hi,fun w hj => load_between hi hx hy h₀ h₁ ⟨?_,hw _ hj⟩⟩
    rw [←hj]
    exact cell_lower _ _
  choose i a hi hp using hh
  exact ⟨⟨a,i,hi,fun w => hp _ w rfl⟩⟩

def deskPlan (s : Bool) (R : Desk P d n C E) :
    Plan (Context s × Cell E) s (fun _ => n) where
  aim j := R.aim j.2
  who j := j.1.val
  slot j := R.slot j.2
  known j := j.1.property
  validSlot j := R.limit j.2

theorem desk_serves (R : Desk P d n C E) (h : CutsIn E)
    (hf : online=true → Forward E) (s : Bool) :
    serves online s P C (deploy d (planBook d (deskPlan s R))) := by
  refine ⟨tagged s (wordCell E),fun w => ?_,?_⟩
  · exact (plan_regret P d (deskPlan s R) (tagged s (wordCell E) w) _).trans_le (R.success w)
  intro ho
  exact ⟨addContext s (rankRun h),(context_updates _ _).trans
    (congrArg (tagged s) (funext fun w => rank_exact h (hf ho) w))⟩

theorem desk_cost (h : CutsIn E) (hf : online=true → Forward E)
    (hc : coversLoad P d n E C) (hk : tier s d n≤k) :
    hitsBudget online s P d (copies s (Fintype.card (Cell E))) k C := by
  obtain ⟨R⟩ := desk_exists h hc
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,_,?_,?_,?_,desk_serves R h hf s⟩
  · rw [copied_size]
  · rw [address_count]
    exact hk
  rw [final_card]
  exact le_rfl

end DeskPlan

section SpareDesk

variable {P : Model} {d : Profile} {n k m : ℕ} {E U : Finset ℝ} {C C' : ℝ}

def extraQuota (n : ℕ) : Budget := fun e => if e then n else n+1

def twinPlan (R : Desk P d n C E) (R' : Desk P d (n+1) C' U) :
    Plan (Cell E ⊕ Cell U) true (extraQuota n) where
  aim := Sum.elim R.aim R'.aim
  who := Sum.elim (fun _ => true) (fun _ => false)
  slot := Sum.elim R.slot R'.slot
  known _ := Or.inl rfl
  validSlot := fun j => by
    cases j with
    | inl j => exact R.limit j
    | inr j => exact R'.limit j

def twinEncode (E U : Finset ℝ) (w : Word) : Cell E ⊕ Cell U :=
  if signAt true w then Sum.inl (wordCell E w) else Sum.inr (wordCell U w)

theorem twin_works (R : Desk P d n C E) (R' : Desk P d (n+1) C' U) (hh : C'≤C) :
    serves false true P C (deploy d (planBook d (twinPlan R R'))) := by
  refine ⟨twinEncode E U,?_,fun h => (Bool.false_ne_true h).elim⟩
  intro w
  cases he : signAt true w
  · rw [twinEncode,he,ite_eq_right Bool.false_ne_true]
    exact (plan_regret P d (twinPlan R R') (Sum.inr (wordCell U w)) _).trans_le
      ((R'.success w).trans hh)
  rw [twinEncode,he,ite_eq_left rfl]
  exact (plan_regret P d (twinPlan R R') (Sum.inl (wordCell E w)) _).trans_le (R.success w)

theorem extra_capacity (d : Profile) (n : ℕ) :
    capacity true d (extraQuota n)=tier true d n+1 := by
  simp [tier,capacity,reserve,extraQuota]
  omega

theorem extra_desk (hk : tier true d n<k)
    (hE : CutsIn E) (hc : coversLoad P d n E C)
    (hU : CutsIn U) (hf : coversLoad P d (n+1) U C') (hh : C'≤C) :
    hitsBudget false true P d (Fintype.card (Cell E)+Fintype.card (Cell U)) k C := by
  obtain ⟨R⟩ := desk_exists hE hc
  obtain ⟨R'⟩ := desk_exists hU hf
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,_,?_,?_,?_,twin_works R R' hh⟩
  · rw [Fintype.card_sum]
  · rw [address_count,extra_capacity]
    exact hk
  rw [final_card]
  exact le_rfl

theorem common_coefficient (b : Bool) {a J m k : ℕ} (h : a*m≤k+J) :
    a*copies b m≤copies b k+2*J := by
  cases b
  · change a*m≤k+_
    omega
  change a*(2*m)≤2*k+_
  nlinarith only [h]

end SpareDesk

section PriceUpper

variable {P : Model} {d : Profile} {s : Bool} {n k q a B : ℕ} {t : ℝ}

theorem mild_grid (ht : 0<t) (hu : t<1) :
    ∃ q : ℕ,0<q ∧ radBase q^1<pivotRatio t := by
  have hh := opening_large ht hu
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (2:ℝ) hh
  have hp : 0<q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hq
    norm_num at hq
  refine ⟨q,hp,?_⟩
  rw [pow_one]
  by_contra! hg
  exact hq.not_ge ((pow_le_pow_left₀ (zero_lt_one.trans hh).le hg q).trans_eq (base_power hp))

theorem any_terminal (P : Model) (d : Profile) (hn : 0<n) (N : ℕ) :
    ∃ E : Finset ℝ,CutsIn E ∧ coversLoad P d n E (budgetAt P d n N) := by
  have hp := (pivot_range P d hn).1
  obtain ⟨W⟩ := prepare_assembly hn (half_pos hp) (half_lt_self hp)
  obtain ⟨q,hq,hg⟩ := mild_grid W.low W.high
  obtain ⟨_,h⟩ := assembly_terminal W hq (by decide : 0<1) hg
  obtain ⟨E,hE,hh,_⟩ := h N
  exact ⟨_,hE,hh⟩

theorem serve_terminal (P : Model) (ht : 0<t) (hu : t<pivotSlope P d n)
    (hQ : tightTier s d k n) (hq : 0<q) (ha : 0<a) (hg : radBase q^a<pivotRatio t) :
    ∃ J : ℕ,∀ N : ℕ,∃ m : ℕ,hitsBudget false s P d m k (budgetAt P d n N) ∧
      a*m≤copies (coupled s d k n) (2*q*N)+J := by
  obtain ⟨W⟩ := prepare_assembly hQ.1 ht hu
  obtain ⟨J,hJ⟩ := assembly_terminal W hq ha hg
  by_cases h : coupled s d k n=s
  · rw [h]
    refine ⟨2*J,?_⟩
    intro N
    obtain ⟨E,hE,hc,hh⟩ := hJ N
    exact ⟨_,desk_cost hE (fun h => (Bool.false_ne_true h).elim) hc hQ.2.1,
      common_coefficient s hh⟩
  have hs : s=true := by cases s <;> simp [coupled] at h ⊢
  subst s
  have hk : tier true d n<k := by simpa [coupled] using h
  have h₀ : coupled true d k n=false := by simp [coupled,hk.not_ge]
  rw [h₀]
  obtain ⟨T,hT⟩ := budget_reaches (floor_drops P d hQ.1)
  obtain ⟨U,hU,hf⟩ := any_terminal P d (Nat.succ_pos n) T
  refine ⟨J+a*Fintype.card (Cell U),?_⟩
  intro N
  obtain ⟨E,hE,hc,hh⟩ := hJ N
  refine ⟨_,extra_desk hk hE hc hU hf ((hT T le_rfl).trans (budget_above _ _ _ N)).le,?_⟩
  rw [Nat.mul_add]
  unfold copies
  simp only [Bool.false_eq_true,ite_false]
  omega

theorem serve_online (P : Model) (hx : ¬∃ u : ℚ, (u:ℝ)=P.c)
    (ht : 0<t) (hu : t<pivotSlope P d n) (hQ : tightTier s d k n)
    (hq : 0<q) (ha : 0<a) (hB : a≤B) (hg : radBase q^a<pivotRatio t) :
    ∃ J : ℕ,∀ N : ℕ,∃ m : ℕ,hitsBudget true s P d m k (budgetAt P d n N) ∧
      a*B*m≤copies s (2*(q*B+a)*recordSum (recordLag P.c) N)+J*(N+1) := by
  obtain ⟨W⟩ := prepare_assembly hQ.1 ht hu
  obtain ⟨J,hJ⟩ := assembly_online W hx hq ha hB hg
  refine ⟨2*J,?_⟩
  intro N
  obtain ⟨E,hE,hF,hc,hh⟩ := hJ N
  rw [Nat.mul_assoc 2 J]
  exact ⟨_,desk_cost hE (fun _ => hF) hc hQ.2.1,common_coefficient s hh⟩

end PriceUpper

section CompareRate

variable {r u v t : ℝ} {a q : ℕ}

def density (t : ℝ) := 2*Real.log 2/Real.log (pivotRatio t)
def multiplicity (b : Bool) : ℝ := if b then 2 else 1

theorem many_pos (b : Bool) : 0<multiplicity b := by cases b <;> norm_num [multiplicity]

theorem copy_count (b : Bool) (n : ℕ) : (copies b n:ℝ)=multiplicity b*n := by
  cases b <;> simp [copies,multiplicity]

theorem copies_product (b : Bool) (n m : ℕ) : copies b (n*m)=copies b n*m := by
  cases b <;> simp [copies,mul_assoc]

theorem density_pos (ht : 0<t) (hu : t<1) : 0<density t :=
  div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (Real.log_pos (opening_large ht hu))

theorem density_lower (ht : 0<t) (hu : t<1) (hq : 0<q) (ha : 0<a) :
    2*(q:ℝ)/a<density t ↔ pivotRatio t<radBase q^a := by
  have h₀ : (0:ℝ)<a := by exact_mod_cast ha
  have h₁ : (0:ℝ)<q := by exact_mod_cast hq
  have hr := opening_large ht hu
  rw [density,div_lt_div_iff₀ h₀ (Real.log_pos hr),
    ←Real.log_lt_log_iff (zero_lt_one.trans hr) (pow_pos (base_pos q) a),
    Real.log_pow,radBase,Real.log_exp,←mul_div_assoc,lt_div_iff₀ h₁]
  constructor <;> intro h <;> linarith only [h]

theorem density_upper (ht : 0<t) (hu : t<1) (hq : 0<q) (ha : 0<a) :
    density t<2*(q:ℝ)/a ↔ radBase q^a<pivotRatio t := by
  have h₀ : (0:ℝ)<a := by exact_mod_cast ha
  have h₁ : (0:ℝ)<q := by exact_mod_cast hq
  have hr := opening_large ht hu
  rw [density,div_lt_div_iff₀ (Real.log_pos hr) h₀,
    ←Real.log_lt_log_iff (pow_pos (base_pos q) a) (zero_lt_one.trans hr),
    Real.log_pow,radBase,Real.log_exp,←mul_div_assoc,div_lt_iff₀ h₁]
  constructor <;> intro h <;> linarith only [h]

theorem ratio_increase (ht : t<1) (h : pivotRatio t<r) :
    ∃ u,t<u ∧ u<1 ∧ pivotRatio u<r := by
  have h' := (div_lt_iff₀ (sub_pos.mpr ht)).mp h
  have hp : 0<r+1 := by
    by_contra! hh
    linarith only [h',mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr ht.le)]
  have hh : t<(r-1)/(r+1) :=
    (lt_div_iff₀ hp).mpr (by linarith only [h'])
  obtain ⟨u,hu,hv⟩ := exists_between (lt_min ht hh)
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hv
  exact ⟨u,hu,h₀,(div_lt_iff₀ (sub_pos.mpr h₀)).mpr
    (by linarith only [(lt_div_iff₀ hp).mp h₁])⟩

theorem ratio_decrease (ht : 0<t) (hu : t<1) (hr : 0<r) (h : r<pivotRatio t) :
    ∃ u,0<u ∧ u<t ∧ r<pivotRatio u := by
  have h' := (lt_div_iff₀ (sub_pos.mpr hu)).mp h
  have hp : 0<r+1 := by positivity
  have hh : (r-1)/(r+1)<t :=
    (div_lt_iff₀ hp).mpr (by linarith only [h'])
  obtain ⟨u,hv,h₀⟩ := exists_between (max_lt ht hh)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hv
  exact ⟨u,h₁,h₀,(lt_div_iff₀ (sub_pos.mpr (h₀.trans hu))).mpr
    (by linarith only [(div_lt_iff₀ hp).mp h₂])⟩

theorem integer_ratio (hv : 0<v) (h : u<v) :
    ∃ q a : ℕ,0<q ∧ 0<a ∧ u<2*(q:ℝ)/a ∧ 2*(q:ℝ)/a<v := by
  obtain ⟨z,h₀,h₁⟩ := exists_rat_btwn (max_lt hv h)
  obtain ⟨hp,hu⟩ := max_lt_iff.mp h₀
  have hn := Rat.num_pos.mpr (Rat.cast_pos.mp hp)
  refine ⟨z.num.natAbs,2*z.den,by omega,Nat.mul_pos (by decide) z.den_pos,?_⟩
  have he : 2*(z.num.natAbs:ℝ)/(↑(2*z.den:ℕ):ℝ)=z := by
    rw [Nat.cast_natAbs,abs_of_pos hn,Rat.cast_def]
    push_cast
    ring
  rw [he]
  exact ⟨hu,h₁⟩

end CompareRate

section Dominant

variable {D H m : ℕ → ℕ} {a q J : ℕ} {r e : ℝ}

def outgrows (D H : ℕ → ℕ) :=
  ∀ B : ℕ,∀ᶠ N : ℕ in atTop,B*H N<D N

def perUnit (m D : ℕ → ℕ) (N : ℕ) : ℝ := (m N:ℝ)/D N

theorem terminal_grows : outgrows id (fun _ => 1) := by
  intro B
  exact (eventually_ge_atTop (B+1)).mono (fun N h => by simp only [id,mul_one];omega)

theorem online_grows (x : ℝ) :
    outgrows (recordSum (recordLag x)) (fun N => N+1) :=
  record_superlinear _

theorem eventually_positive (hd : outgrows D H) :
    ∀ᶠ N : ℕ in atTop,(0:ℝ)<D N := by
  refine (hd 0).mono ?_
  intro N h
  rw [zero_mul] at h
  exact_mod_cast h

theorem tiny_error (hd : outgrows D H) (he : 0<e) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop,(J:ℝ)*H N<e*(D N:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((J:ℝ)/e)
  refine (hd B).mono ?_
  intro N h
  have hh : (B:ℝ)*H N<(D N:ℝ) := by exact_mod_cast h
  have hv := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hB).le
    (Nat.cast_nonneg (α:=ℝ) (H N))
  linarith only [hv,mul_lt_mul_of_pos_left hh he]

theorem rate_from_below (hd : outgrows D H) (ha : 0<a)
    (hr : r<(q:ℝ)/a) (h : ∀ N,q*D N≤a*m N+J*H N) :
    ∀ᶠ N : ℕ in atTop,r<perUnit m D N := by
  have hp : (0:ℝ)<a := by exact_mod_cast ha
  have hh := sub_pos.mpr ((lt_div_iff₀ hp).mp hr)
  refine ((tiny_error hd hh J).and (eventually_positive hd)).mono ?_
  rintro N ⟨hj,hN⟩
  rw [perUnit,lt_div_iff₀ hN]
  have hu : (q:ℝ)*D N≤(a:ℝ)*m N+(J:ℝ)*H N := by exact_mod_cast h N
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hj,hu]

theorem rate_from_above (hd : outgrows D H) (ha : 0<a)
    (hr : (q:ℝ)/a<r) (h : ∀ N,a*m N≤q*D N+J*H N) :
    ∀ᶠ N : ℕ in atTop,perUnit m D N<r := by
  have hp : (0:ℝ)<a := by exact_mod_cast ha
  have hh := sub_pos.mpr ((div_lt_iff₀ hp).mp hr)
  refine ((tiny_error hd hh J).and (eventually_positive hd)).mono ?_
  rintro N ⟨hj,hN⟩
  rw [perUnit,div_lt_iff₀ hN]
  have hu : (a:ℝ)*m N≤(q:ℝ)*D N+(J:ℝ)*H N := by exact_mod_cast h N
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hj,hu]

end Dominant

section DensitySandwich

variable {D H m : ℕ → ℕ} {b : Bool} {σ : ℝ} {q a : ℕ}

def lowerBounded (m D H : ℕ → ℕ) (b : Bool) (σ : ℝ) :=
  ∀ t : ℝ,σ<t → t<1 → ∀ q a : ℕ,0<q → 0<a → pivotRatio t<radBase q^a →
    ∃ J : ℕ,∀ N : ℕ,copies b (2*q*D N)≤a*m N+J*H N

def upperBounded (m D H : ℕ → ℕ) (b : Bool) (σ : ℝ) :=
  ∀ t : ℝ,0<t → t<σ → ∀ q a B : ℕ,0<q → 0<a → a≤B → radBase q^a<pivotRatio t →
    ∃ J : ℕ,∀ N : ℕ,a*B*m N≤copies b (2*(q*B+a)*D N)+J*H N

theorem fraction_margin {r : ℝ} (ha : 0<a) (h : 2*(q:ℝ)/a<r) :
    ∃ B : ℕ,a≤B ∧ 2*((q:ℝ)*B+a)/((a:ℝ)*B)<r := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/(r-2*(q:ℝ)/a))
  let B:=max a M
  have hb : a≤B := le_max_left _ _
  have hp : (0:ℝ)<a := by exact_mod_cast ha
  have hp' : (0:ℝ)<B := by exact_mod_cast ha.trans_le hb
  have hh := hM.trans_le (Nat.cast_le.mpr (le_max_right a M))
  have hw : 2/(B:ℝ)<r-2*(q:ℝ)/a := by
    rw [div_lt_iff₀ hp']
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp hh
  refine ⟨B,hb,?_⟩
  have he : 2*((q:ℝ)*B+a)/((a:ℝ)*B)=2*(q:ℝ)/a+2/(B:ℝ) := by
    field_simp
  rw [he]
  linarith only [hw]

theorem density_sandwich (hD : outgrows D H) (hs : 0<σ) (hu : σ<1)
    (hL : lowerBounded m D H b σ) (hU : upperBounded m D H b σ) :
    Tendsto (perUnit m D) atTop (𝓝 (multiplicity b*density σ)) := by
  have h₀ := many_pos b
  have h₁ := density_pos hs hu
  rw [tendsto_order]
  constructor
  · intro r hr
    rw [mul_comm,←div_lt_iff₀ h₀] at hr
    obtain ⟨q,a,hq,ha,hl,hv⟩ := integer_ratio h₁ hr
    obtain ⟨t,ht,ht',hg⟩ := ratio_increase hu ((density_lower hs hu hq ha).mp hv)
    obtain ⟨J,hJ⟩ := hL t ht ht' q a hq ha hg
    refine rate_from_below (q:=copies b (2*q)) (J:=J) hD ha ?_ (fun N => ?_)
    · rw [copy_count]
      push_cast
      rw [mul_div_assoc]
      rw [mul_comm (multiplicity b)]
      exact (div_lt_iff₀ h₀).mp hl
    rw [←copies_product]
    exact hJ N
  intro r hr
  change multiplicity b*density σ<r at hr
  rw [mul_comm,←lt_div_iff₀ h₀] at hr
  obtain ⟨q,a,hq,ha,hv,hl⟩ := integer_ratio (h₁.trans hr) hr
  obtain ⟨B,hB,hb⟩ := fraction_margin ha hl
  obtain ⟨t,ht,ht',hg⟩ := ratio_decrease hs hu (pow_pos (base_pos q) a)
    ((density_upper hs hu hq ha).mp hv)
  obtain ⟨J,hJ⟩ := hU t ht ht' q a B hq ha hB hg
  refine rate_from_above (q:=copies b (2*(q*B+a))) (J:=J) hD
    (Nat.mul_pos ha (ha.trans_le hB)) ?_ (fun N => ?_)
  · rw [copy_count]
    push_cast
    rw [mul_div_assoc]
    rw [mul_comm (multiplicity b)]
    exact (lt_div_iff₀ h₀).mp hb
  rw [←copies_product]
  exact hJ N

end DensitySandwich

section SharpLimit

variable {P : Model} {d : Profile} {s online : Bool} {n k m N : ℕ}

def leastNames (online s : Bool) (P : Model) (d : Profile) (k n N : ℕ) :=
  sInf {m : ℕ | hitsBudget online s P d m k (budgetAt P d n N)}

theorem least_le (h : hitsBudget online s P d m k (budgetAt P d n N)) :
    leastNames online s P d k n N≤m :=
  Nat.sInf_le (s:={a : ℕ | hitsBudget online s P d a k (budgetAt P d n N)}) h

theorem least_terminal (P : Model) (hQ : tightTier s d k n) (N : ℕ) :
    hitsBudget false s P d (leastNames false s P d k n N) k (budgetAt P d n N) := by
  obtain ⟨E,hE,hc⟩ := any_terminal P d hQ.1 N
  exact Nat.sInf_mem (s:={a : ℕ | hitsBudget false s P d a k (budgetAt P d n N)})
    ⟨_,desk_cost hE (fun h => (Bool.false_ne_true h).elim) hc hQ.2.1⟩

theorem least_online (P : Model) (hx : ¬∃ u : ℚ, (u:ℝ)=P.c)
    (hQ : tightTier s d k n) (N : ℕ) :
    hitsBudget true s P d (leastNames true s P d k n N) k (budgetAt P d n N) := by
  obtain ⟨hp,hr⟩ := pivot_range P d hQ.1
  have ht := half_lt_self hp
  obtain ⟨q,hq,hg⟩ := mild_grid (half_pos hp) (by linarith only [ht,hr])
  obtain ⟨_,h⟩ := serve_online P hx (half_pos hp) ht hQ hq (by decide : 0<1) le_rfl hg
  obtain ⟨m,hm,_⟩ := h N
  exact Nat.sInf_mem (s:={a : ℕ | hitsBudget true s P d a k (budgetAt P d n N)}) ⟨m,hm⟩

theorem inflate_upper (b : Bool) {a B q j : ℕ} (h : a*m≤copies b (2*q*N)+j) :
    a*B*m≤copies b (2*(q*B+a)*N)+(B*j)*1 := by
  have hh := Nat.mul_le_mul_left B h
  cases b <;> simp only [copies,Bool.false_eq_true,ite_false,ite_true] at hh ⊢ <;>
    nlinarith only [hh,Nat.zero_le (a*N)]

theorem terminal_limit (P : Model) (hQ : tightTier s d k n) :
    Tendsto (perUnit (leastNames false s P d k n) id) atTop
      (𝓝 (multiplicity (coupled s d k n)*density (pivotSlope P d n))) := by
  obtain ⟨hp,hr⟩ := pivot_range P d hQ.1
  apply density_sandwich terminal_grows hp (by linarith only [hr])
  · intro t ht hu q a hq ha hg
    obtain ⟨J,hJ⟩ := priced_terminal (online:=false) P ht hu hQ hq ha hg
    refine ⟨J,?_⟩
    intro N
    rw [Nat.mul_one]
    exact hJ N _ (least_terminal P hQ N)
  intro t ht hu q a B hq ha _ hg
  obtain ⟨J,hJ⟩ := serve_terminal P ht hu hQ hq ha hg
  refine ⟨B*J,?_⟩
  intro N
  obtain ⟨m,hm,h⟩ := hJ N
  exact (Nat.mul_le_mul_left (a*B) (least_le hm)).trans (inflate_upper _ h)

theorem online_limit (P : Model) (hx : ¬∃ u : ℚ, (u:ℝ)=P.c) (hQ : tightTier s d k n) :
    Tendsto (perUnit (leastNames true s P d k n) (recordSum (recordLag P.c))) atTop
      (𝓝 (multiplicity s*density (pivotSlope P d n))) := by
  obtain ⟨hp,hr⟩ := pivot_range P d hQ.1
  apply density_sandwich (online_grows P.c) hp (by linarith only [hr])
  · intro t ht hu q a hq ha hg
    obtain ⟨J,hJ⟩ := priced_online P hx ht hu hQ hq ha hg
    exact ⟨J,fun N => (hJ N _ (least_online P hx hQ N)).trans
      (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩
  intro t ht hu q a B hq ha hB hg
  obtain ⟨J,hJ⟩ := serve_online P hx ht hu hQ hq ha hB hg
  refine ⟨J,?_⟩
  intro N
  obtain ⟨m,hm,h⟩ := hJ N
  exact (Nat.mul_le_mul_left (a*B) (least_le hm)).trans h

end SharpLimit

section StrictFloor

variable {P : Model} {d : Profile} {s online : Bool} {n k m m' k' : ℕ} {C C' : ℝ}

theorem raise_limits (h : hitsBudget online s P d m k C)
    (hm : m≤m') (hk : k≤k') (hc : C≤C') :
    hitsBudget online s P d m' k' C' := by
  obtain ⟨M,K,L,iM,iK,iL,D,h₀,h₁,h₂,u,hu,hF⟩ := h
  exact ⟨M,K,L,iM,iK,iL,D,h₀.trans hm,h₁.trans hk,h₂,u,fun w => (hu w).trans hc,hF⟩

theorem generic_linear (P : Model) (hQ : tightTier s d k n) (online : Bool) :
    ∃ J : ℕ,∀ N m : ℕ,hitsBudget online s P d m k (budgetAt P d n N) → N≤m+J := by
  have hu := (pivot_range P d hQ.1).2
  have h₀ : radBase 1=2 := by simpa using base_power (show 0<1 by decide)
  obtain ⟨J,hJ⟩ := priced_terminal (online:=online) P
    (by linarith only [hu] : pivotSlope P d n<11/20) (by norm_num)
    hQ (by decide : 0<1) (by decide : 0<2) (by rw [h₀];norm_num [pivotRatio])
  refine ⟨J,?_⟩
  intro N m h
  have hh := hJ N m h
  unfold copies at hh
  split at hh <;> omega

theorem uniform_convergence (hn : 0<n) (h : paidFloor P d n<C) :
    ∃ m : ℕ,0<m ∧ uniformBill P d n m<C := by
  let z := √(priceScale P d*floorCost d.both n)
  let δ:=C-paidFloor P d n
  have hz : 0≤z := Real.sqrt_nonneg _
  have hz' : z^2=priceScale P d*floorCost d.both n :=
    Real.sq_sqrt (mul_pos (price_pos _ _) (floor_pos _ hn)).le
  have hd : 0<δ := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*z+2)/δ)
  have hp : (0:ℝ)<m := lt_trans (by positivity) hm
  have hp' : 0<m := by exact_mod_cast hp
  have h₀ : 2*z+2<δ*(2*m) := by
    have h₁ := (div_lt_iff₀ hd).mp hm
    linarith only [h₁,mul_pos hp hd]
  have h₂ : 1/(2*(m:ℝ))≤1 := (div_le_one (by positivity)).mpr
    (by linarith only [show (1:ℝ)≤m by exact_mod_cast hp'])
  have hh : (2*z+2)*(1/(2*(m:ℝ)))<δ := by
    rw [←mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    exact h₀
  refine ⟨m,hp',?_⟩
  change d.offset+(1/(2*(m:ℝ)))^2+(z+1/(2*m))^2<C
  unfold δ paidFloor at hh
  linarith only [hh,hz',mul_le_of_le_one_right (by positivity : (0:ℝ)≤1/(2*m)) h₂]

theorem strictly_attainable (hQ : tightTier s d k n) :
    (∃ m : ℕ,hitsBudget online s P d m k C) ↔ paidFloor P d n<C := by
  constructor
  · rintro ⟨m,h⟩
    by_contra! hc
    obtain ⟨J,hJ⟩ := generic_linear P hQ online
    have hu := hJ (m+J+1) m (raise_limits h le_rfl le_rfl
      (hc.trans (budget_above _ _ _ _).le))
    omega
  intro hc
  obtain ⟨m,hm,hu⟩ := uniform_convergence hQ.1 hc
  have h : hitsBudget online s P d (copies s m) (tier s d n) (uniformBill P d n m) := by
    refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,_,?_,?_,?_,
      uniform_attained P s online d hQ.1 hm⟩
    · rw [copied_size,Fintype.card_fin]
    · rw [address_count];exact le_rfl
    rw [final_card];exact le_rfl
  exact ⟨_,raise_limits h le_rfl hQ.2.1 hu.le⟩

theorem least_exact (P : Model) (hQ : tightTier s d k n) (N m : ℕ) :
    leastNames online s P d k n N≤m ↔
      hitsBudget online s P d m k (budgetAt P d n N) := by
  refine ⟨?_,least_le⟩
  have h := (strictly_attainable (online:=online) hQ).mpr (budget_above P d n N)
  intro hm
  exact raise_limits (Nat.sInf_mem
    (s:={a : ℕ | hitsBudget online s P d a k (budgetAt P d n N)}) h) hm le_rfl le_rfl

end StrictFloor

end Feedback

#print axioms Feedback.next_cell
#print axioms Feedback.desk_exists
#print axioms Feedback.desk_serves
#print axioms Feedback.desk_cost
#print axioms Feedback.twin_works
#print axioms Feedback.extra_capacity
#print axioms Feedback.extra_desk
#print axioms Feedback.common_coefficient
#print axioms Feedback.mild_grid
#print axioms Feedback.any_terminal
#print axioms Feedback.serve_terminal
#print axioms Feedback.serve_online
#print axioms Feedback.many_pos
#print axioms Feedback.copy_count
#print axioms Feedback.copies_product
#print axioms Feedback.density_pos
#print axioms Feedback.density_lower
#print axioms Feedback.density_upper
#print axioms Feedback.ratio_increase
#print axioms Feedback.ratio_decrease
#print axioms Feedback.integer_ratio
#print axioms Feedback.terminal_grows
#print axioms Feedback.online_grows
#print axioms Feedback.eventually_positive
#print axioms Feedback.tiny_error
#print axioms Feedback.rate_from_below
#print axioms Feedback.rate_from_above
#print axioms Feedback.fraction_margin
#print axioms Feedback.density_sandwich
#print axioms Feedback.least_le
#print axioms Feedback.least_terminal
#print axioms Feedback.least_online
#print axioms Feedback.inflate_upper
#print axioms Feedback.terminal_limit
#print axioms Feedback.online_limit
#print axioms Feedback.raise_limits
#print axioms Feedback.generic_linear
#print axioms Feedback.uniform_convergence
#print axioms Feedback.strictly_attainable
#print axioms Feedback.least_exact
