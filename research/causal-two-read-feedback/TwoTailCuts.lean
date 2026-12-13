import TwoCycles

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section TailCut

variable {M : Type} {F : Process M} {x : ℝ} {m : M}

def levels (F : Process M) := envelope F.run false

def upperEnds [Fintype M] (F : Process M) := insert 0 (ends (levels F) true)

theorem level_live (h : (levels F).active m true) : unitPt ((levels F).hi m true) :=
  (endpoint_in h isClosed_Icc (trace_range _ _ _ _)).2

theorem level_at (F : Process M) (w : Word) :
    holds (levels F) (F.run w) true (coord w) :=
  trace_holds (show coord w∈traces F.run false (F.run w) true from
    ⟨w,rfl,(word_valid false w).resolve_left Bool.false_ne_true,rfl⟩)

theorem level_move (h : (levels F).active m true) (a : Letter) :
    step ((levels F).hi m true) a.1≤(levels F).hi (F.update m a) true := by
  have hh : traces F.run false m true ⊆
      (fun x => step x a.1) ⁻¹' Set.Iic ((levels F).hi (F.update m a) true) := by
    rintro _ ⟨w,rfl,_,rfl⟩
    exact (level_at F (a::w)).2.2
  exact (endpoint_in h (isClosed_Iic.preimage (step_continuous a.1)) hh).2

theorem level_pred [Finite M] (h : (levels F).active m true)
    (hp : 0<(levels F).hi m true) :
    ∃ j, (levels F).active j true ∧ ∃ i,step ((levels F).hi j true) i=
      (levels F).hi m true := by
  let T := {u : M × Letter // (levels F).active u.1 true ∧ F.update u.1 u.2=m}
  let S := Set.Iic (0:ℝ) ∪ ⋃ u : T,Set.Iic (step ((levels F).hi u.val.1 true) u.val.2.1)
  have hh : IsClosed S := isClosed_Iic.union (isClosed_iUnion_of_finite fun _ => isClosed_Iic)
  have hv : traces F.run false m true⊆S := by
    rintro _ ⟨w,hw,_,rfl⟩
    cases w with
    | nil => exact Or.inl (le_refl (0:ℝ))
    | cons a w =>
      have hu := level_at F w
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨(F.run w,a),hu.1,hw⟩,step_mono hu.2.2 _⟩)
  have hu := (endpoint_in h hh hv).2
  obtain ⟨u,hw⟩ := Set.mem_iUnion.mp (hu.resolve_left hp.not_ge)
  have ht := level_move u.property.1 u.val.2
  rw [u.property.2] at ht
  exact ⟨_,u.property.1,_,le_antisymm ht hw⟩

theorem step_digit (x : ℝ) (i : Bool) : stripDigit (step x i) 1=stripDigit x 0 := by
  cases i
  · rw [stripDigit,show 2^1*step x false=x by norm_num [step];ring,stripDigit,pow_zero,one_mul]
  have hh : 2^1*step x true=x+(1:ℤ) := by norm_num [step];ring
  rw [stripDigit,hh,Int.floor_add_intCast,stripDigit,pow_zero,one_mul]
  push_cast
  ring

theorem level_closed [Fintype M] (F : Process M) : ClosedCuts (upperEnds F) := by
  refine ⟨Finset.mem_insert_self _ _,?_,?_,?_⟩
  · obtain ⟨m,hm⟩ := trace_span F.run false true (Or.inr rfl) 1 atOne
    have he : (levels F).hi m true=1 := le_antisymm (level_live hm.1).2 hm.2.2
    exact Finset.mem_insert_of_mem (he ▸ end_present (I:=levels F) hm.1)
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact atZero
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    exact level_live (in_row.mp hm)
  intro a ha k hl hu
  rw [←digit_exact (i:=1) (y:=a) k (by ring : 2^1*a=(2*a-(k:ℝ))+k) ⟨hl,hu⟩]
  rcases Finset.mem_insert.mp ha with rfl|h
  · simp [stripDigit,upperEnds]
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
  have hw := in_row.mp hm
  rcases (level_live hw).1.eq_or_lt with hh|hh
  · rw [←hh];simp [stripDigit,upperEnds]
  obtain ⟨j,hj,i,he⟩ := level_pred hw hh
  rw [←he,step_digit]
  rcases (level_live hj).2.eq_or_lt with ht|ht
  · rw [ht];simp [stripDigit,upperEnds]
  rw [digit_zero (level_live hj).1 ht]
  exact Finset.mem_insert_of_mem (end_present hj)

end TailCut

section ConstantCode

variable {M : Type} {F : Process M} {I : Panel M} {s e f : Bool} {m : M} {x : ℝ}

def pinMethod (e : Bool) : Word → Word
  | [] => [(false,e)]
  | a::w => (a.1,e)::pinMethod e w

def constantMethod (F : Process M) (e : Bool) : Process M where
  beginAt := F.update F.beginAt (false,e)
  update n a := F.update n (a.1,e)

theorem pin_position (e : Bool) (w : Word) : coord (pinMethod e w)=coord w := by
  induction w with
  | nil => simp [pinMethod,coord,step]
  | cons a w ih => rw [pinMethod,coord,ih];rfl

theorem pin_context (he : enabled s e) (w : Word) : signAt s (pinMethod e w)=e := by
  cases w <;> exact valid_method he

theorem pin_memory (F : Process M) (e : Bool) (w : Word) :
    F.run (pinMethod e w)=(constantMethod F e).run w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [pinMethod,Process.run,ih];rfl

theorem pin_holds (he : enabled s e)
    (h : holds (levels (constantMethod F e)) m true x) :
    holds (envelope F.run s) m e x := by
  have hh : traces (constantMethod F e).run false m true⊆
      {x | holds (envelope F.run s) m e x} := by
    rintro _ ⟨w,rfl,_,rfl⟩
    exact trace_holds (show coord w∈traces F.run s ((constantMethod F e).run w) e from
      ⟨pinMethod e w,pin_memory _ _ _,pin_context he _,pin_position _ _⟩)
  obtain ⟨hl,hr⟩ := endpoint_in h.1 (closed_holds _ _ _) hh
  exact ⟨hl.1,hl.2.1.trans h.2.1,h.2.2.trans hr.2.2⟩

theorem pin_rows [Fintype M] (he : enabled s e) (F : Process M) :
    (upperEnds (constantMethod F e)).card≤(rows (envelope F.run s) e).card+1 := by
  refine (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((ends_cap _ _).trans (Finset.card_le_card ?_)))
  intro j hj
  obtain ⟨x,w,hw,_,_⟩ := in_row.mp hj
  exact in_row.mpr ⟨_,pinMethod e w,(pin_memory _ _ _).trans hw,pin_context he _,rfl⟩

end ConstantCode

section CurvedSupport

variable {A B : Rack} {n : ℕ} {x a b c t w C : ℝ} {dual : Bool}

theorem curved_square (ha : a≤b) (ht : 1-t≤c) (hw : w≤1-b) :
    (1-b)^2-2*(1-b)*(1-t)+(1-t)^2-(c-w)^2≤(t-a)^2 := by
  rcases le_total b t with h|h
  · nlinarith only [ha,h,sq_nonneg (c-w)]
  have hs : (b-t)^2≤(c-w)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith only [ht,hw]) 2
  linarith only [hs,sq_nonneg (t-a)]

theorem curved_lens {u v : ℝ} (ha : a≤u) (hu : u≤1) (hb : b≤v) (hv : v≤1)
    (ht : 1-t≤c) :
    lens u v 1-2*(1-center u v)*(1-t)+
      ((1-t)^2-((1-center u v)-c)^2)/2≤lens a b t := by
  have hw : 1-center u v≤1-u ∨ 1-center u v≤1-v := by
    unfold center
    rcases le_total u v with h|h
    · exact Or.inl (by linarith only [h])
    exact Or.inr (by linarith only [h])
  unfold lens center at *
  rcases hw with hw|hw
  · linarith only [curved_square ha ht hw,support_sq hb hv t]
  linarith only [support_sq ha hu t,curved_square hb ht hw]

theorem curved_cover (hn : 0<n) (h : sweeps A B C) (hAB : dual=false → A=B)
    (hs : slots dual A B≤n) (ha : a∈A.pts) (hb : b∈B.pts)
    (ht : 1-t≤contact dual n) (hl : t≤1)
    (hw : 1-center A.hi B.hi≤w) :
    floorCost dual n-3*n*(C-floorCost dual n)-2*w*(1-t)+(1-t)^2/2≤lens a b t := by
  obtain ⟨h₀,h₁⟩ := cover_contact hn h hAB hs
  have hh := curved_lens (le_hi ha) (A.safe _ (hi_in A)).2
    (le_hi hb) (B.safe _ (hi_in B)).2 ht
  linarith only [hh,h₀,h₁,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hl)]

theorem mixed_square {v : ℝ} (hv : 0<v) (u r b : ℝ) :
    u*r*b≤v/4*b^2+u^2/v*r^2 := by
  have hh := sq_nonneg (v*b-2*u*r)
  field_simp
  linarith only [hh]

end CurvedSupport

section QuarticEnergy

variable {M K : Type} [Fintype M] {I : Panel M} {s e : Bool} {B : Book M K} {m : M}
    {P : Model} {d : Profile} {n N : ℕ} {x r : ℝ}

def baseDebt (P : Model) (d : Profile) (n : ℕ) :=
  priceScale P d*(3*n+1)+(dilation P d*drift n)^2/pivotPower P d

def coreRadius (P : Model) (d : Profile) (n : ℕ) :=
  √(contact d.both n*P.c^2/2)

def quarticBill (P : Model) (d : Profile) (n N : ℕ) (r : ℝ) :=
  (pivotSlope P d n)^2*r^2 - pivotPower P d/4*(r^2)^2 + baseDebt P d n*(pix N)^2

theorem debt_pos (P : Model) (d : Profile) (n : ℕ) : 0<baseDebt P d n := by
  unfold baseDebt
  have hh := price_pos P d
  have hp := power_pos P d
  positivity

theorem core_pos (P : Model) (d : Profile) (hn : 0<n) : 0<coreRadius P d n :=
  Real.sqrt_pos.mpr (half_pos (mul_pos (contact_pos _ hn) (sq_pos_of_pos (pivot_pos P))))

theorem core_near (hn : 0<n) (hr : (x-P.c)^2=r^2) (hu : r≤coreRadius P d n)
    (hp : 0≤r) : 1-P.shape x≤contact d.both n := by
  have hh := pow_le_pow_left₀ hp hu 2
  rw [coreRadius,Real.sq_sqrt (half_pos (mul_pos (contact_pos d.both hn)
    (sq_pos_of_pos (pivot_pos P)))).le] at hh
  rw [Model.shape,hr,sub_sub_cancel]
  exact (div_le_iff₀ (sq_pos_of_pos (pivot_pos P))).mpr (by linarith only [hh])

theorem pivot_lower (h : spans I s)
    (hv : valid I B P d (budgetAt P d n N)) (he : enabled s e)
    (hn : 0<n) (hk : billWidth I B d e≤n) (hm : holds I m e x)
    (ht : 1-P.shape x≤contact d.both n) :
    floorCost d.both n-3*n*(pix N)^2-
      2*(contact d.both n+drift n*pix N)*(1-P.shape x)+(1-P.shape x)^2/2≤
      realized P d B m x := by
  have hs := rack_sweep h hv he
  have hA := rack_same (d:=d) B h he
  have hB := (rack_size B d h he).trans hk
  have hh := drift_upper (cover_contact hn hs hA hB).2
  have hx := (shape_range P (holds_in hv hm)).2
  have hu := curved_cover hn hs hA hB (actual_mem B h he hm.1 (d.lane false))
    (actual_mem B h he hm.1 (d.lane true)) ht hx hh
  rw [budget_ceiling,add_sub_cancel_left] at hu
  exact hu

theorem quartic_energy (h : spans I s)
    (hv : valid I B P d (budgetAt P d n N)) (he : enabled s e)
    (hn : 0<n) (hk : billWidth I B d e≤n) (hm : holds I m e x)
    (hr : (x-P.c)^2=r^2) (hu : r≤coreRadius P d n) (hp : 0≤r) :
    ((B.start m).val-x)^2≤quarticBill P d n N r := by
  have hh := pivot_lower h hv he hn hk hm (core_near hn hr hu hp)
  have hj := (lens_price P d B m x e).trans (holds_pay hv hm)
  rw [Model.shape,hr] at hh
  rw [budgetAt,paidFloor] at hj
  have hw : ((B.start m).val-x)^2≤(pivotSlope P d n)^2*r^2-
      pivotPower P d/2*(r^2)^2+priceScale P d*(3*n+1)*(pix N)^2+
      dilation P d*drift n*pix N*r^2 := by
    rw [pivot_sq P d hn,pivotPower,dilation]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hj,mul_le_mul_of_nonneg_left hh (price_pos P d).le]
  unfold quarticBill baseDebt
  linarith only [hw,mixed_square (power_pos P d) (dilation P d*drift n) (pix N) (r^2)]

end QuarticEnergy

section PivotGuard

variable {M K : Type} [Fintype M] {F : Process M} {s e f : Bool} {B : Book M K}
    {P : Model} {d : Profile} {n N p i : ℕ} {l h R t : ℝ}

def worksOn (P : Model) (d : Profile) (n N p : ℕ) (l h R : ℝ) :=
  ∃ t : ℝ,0<t ∧ t<1 ∧ R=pivotRatio t ∧
    ∀ r,l*pix p≤r → r≤h → quarticBill P d n N r≤(t*r)^2

def guardedAt (P : Model) (d : Profile) (n N p : ℕ) (E : Finset ℝ) :=
  ClosedCuts E ∧ ∀ i,0< i → i≤p → ∀ l h R : ℝ, h≤stripDigit P.c i →
    h≤1-stripDigit P.c i → h≤coreRadius P d n →
    worksOn P d n N p l h R → RingHits E (stripDigit P.c i) R l h

theorem price_guard (hv : valid (envelope F.run s) B P d (budgetAt P d n N))
    (he : enabled s e) (hf : enabled s f)
    (hn : 0<n) (hk : billWidth (envelope F.run s) B d e≤n)
    (hi : 0< i) (hip : i≤p)
    (hc : h≤coreRadius P d n) (ht : 0<t) (hu : t<1)
    (hw : ∀ r,l*pix p≤r → r≤h → quarticBill P d n N r≤(t*r)^2) :
    stressed (levels (constantMethod F f)) true (stripDigit P.c i) (pivotRatio t) l h := by
  intro σ u v h₀ h₁ h₂ hg m hm hm'
  have hs := trace_span F.run s
  have hR := opening_large ht hu
  have h₃ := (le_mul_of_one_le_left h₀.le hR.le).trans_lt hg
  obtain ⟨j,hj,hj'⟩ := pull_radius (trace_stable s F) he (fun h => (hi.ne' h).elim)
    σ (pin_holds hf hm) (pin_holds hf hm')
  rw [digit_zero (pivot_pos P).le P.right] at hj hj'
  have hh {r : ℝ} (hr : 0<r) (hl : l≤r) (hr' : r≤h)
      (hz : holds (envelope F.run s) j e (radPt P.c σ (r*pix i))) :
      |(B.start j).val-radPt P.c σ (r*pix i)|≤t*(r*pix i) := by
    have hv' := (mul_le_of_le_one_right hr.le (pix_zero i)).trans hr'
    have hp := mul_pos hr (pix_pos i)
    have ha := quartic_energy hs hv he hn hk hz
      (by rw [radPt,add_sub_cancel_left,mul_pow (sg σ),sg_sq,one_mul] :
        (radPt P.c σ (r*pix i)-P.c)^2=(r*pix i)^2) (hv'.trans hc) hp.le
    have he' := hw _ (mul_le_mul hl (pix_le hip) (pix_pos _).le hr.le) hv'
    exact (sq_le_sq.mp (ha.trans he')).trans_eq (abs_of_pos (mul_pos ht hp))
  have hl := abs_le.mp (hh h₀ h₁ (h₃.le.trans h₂) hj)
  have hr := abs_le.mp (hh (h₀.trans h₃) (h₁.trans h₃.le) h₂ hj')
  have hd := mul_lt_mul_of_pos_right ((opening_order hu).mp hg) (pix_pos i)
  cases σ <;> simp only [radPt,sg,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul]
    at hl hr <;> linarith only [hl,hr,hd]

theorem energy_guard (hv : valid (envelope F.run s) B P d (budgetAt P d n N))
    (he : enabled s e) (hf : enabled s f)
    (hn : 0<n) (hk : billWidth (envelope F.run s) B d e≤n) (p : ℕ) :
    guardedAt P d n N p (upperEnds (constantMethod F f)) := by
  refine ⟨level_closed _,?_⟩
  rintro i hi hip l h R h₀ h₁ hc ⟨t,ht,hu,rfl,hw⟩
  have hh := price_guard hv he hf hn hk hi hip hc ht hu hw
  have hs := stress_hit (trace_span _ _) (Or.inr rfl) h₀ h₁ (opening_large ht hu).le hh
  intro σ u v hl hw' hv' hg
  obtain ⟨r,hr,hr'⟩ := hs σ u v hl hw' hv' hg
  exact ⟨r,hr,Finset.mem_insert_of_mem hr'⟩

end PivotGuard

section GuardCharge

variable {P : Model} {d : Profile} {s : Bool} {n N p k m Q J : ℕ}

theorem active_panel (h : hitsBudget true s P d m k (budgetAt P d n N)) (hn : 0<n) :
    ∃ (M K : Type) (_ : Fintype M) (_ : Fintype K) (F : Process M) (B : Book M K) (z : Bool),
      Fintype.card M≤m ∧ Fintype.card K≤k ∧
      valid (envelope F.run s) B P ⟨d.both,z⟩ (budgetAt P d n N) := by
  obtain ⟨M,K,L,iM,iK,iL,D,hm,hk,hl,u,hu,hF⟩ := h
  obtain ⟨z,hz⟩ := pick_side D hl
  obtain ⟨F,rfl⟩ := hF rfl
  exact ⟨M,K,iM,iK,F,extract D,z,hm,hk,
    trace_valid hz (by linarith only [budget_small P d hn N,offset_le d]) hu⟩

theorem guard_charge (hQ : tightTier s d k n)
    (hh : ∀ E : Finset ℝ,guardedAt P d n N p E → Q≤E.card+J)
    (h : hitsBudget true s P d m k (budgetAt P d n N)) :
    copies s Q≤m+2*(J+1) := by
  obtain ⟨M,K,iM,iK,F,B,z,hm,hk,hv⟩ := active_panel h hQ.1
  let g : Profile := ⟨d.both,z⟩
  obtain ⟨e,he,hw⟩ := spend_quota (d:=g) (trace_span F.run s) hv hQ.1 (hk.trans_lt hQ.2.2)
  have hu := (budget_rows (d:=g) hv hQ.1).trans hm
  have hh' (f : Bool) (hf : enabled s f) :
      Q≤(rows (envelope F.run s) f).card+1+J :=
    (hh _ (energy_guard (d:=g) hv he hf hQ.1 hw p)).trans (Nat.add_le_add_right (pin_rows hf F) _)
  have h₀ := hh' true (Or.inr rfl)
  cases s
  · change Q≤_
    omega
  have h₁ := hh' false (Or.inl rfl)
  change 2*Q≤_
  omega

theorem guard_minimal (hQ : tightTier s d k n)
    (hh : ∀ E : Finset ℝ,guardedAt P d n N p E → Q≤E.card+J) :
    copies s Q≤leastNames true s P d k n N+2*(J+1) :=
  guard_charge hQ hh ((least_exact P hQ _ _).mp le_rfl)

end GuardCharge

section CyclicNet

variable {A B : Finset ℝ} {F R S a b u v w t : ℝ} {j : ℕ}

def wraps (F t a : ℝ) := t=a ∨ F*t=a

/-- A point in the preceding band can be read forward. This forces a
representative in the current band, even for the interval across its seam. -/
structure CyclicNet (A : Finset ℝ) (F R : ℝ) : Prop where
  inside : ∀ a∈A,1≤a ∧ a<F
  covers : ∀ u v : ℝ,1/F≤u → v≤F → R*u<v →
    ∃ t, u<t ∧ t<v ∧ ∃ b∈A,wraps F t b

theorem cycle_live (h : CyclicNet A F R) (hF : 1<F) (hR : R<F^2) :
    A.Nonempty := by
  have hp := zero_lt_one.trans hF
  have hu : R*(1/F)<F := by
    rw [←mul_div_assoc,mul_one,div_lt_iff₀ hp]
    linarith only [hR]
  obtain ⟨_,_,_,b,hb,_⟩ := h.covers _ _ le_rfl le_rfl hu
  exact ⟨b,hb⟩

theorem wrap_distinct (hF : 1<F) (h₀ : 0<u)
    (hl : a/F<u) (hr : v≤a) (hh : u<v) (hb : wraps F u b) :
    ¬wraps F v b := by
  have hv := h₀.trans hh
  have hu := (div_lt_iff₀ (zero_lt_one.trans hF)).mp hl
  have hp := mul_lt_mul_of_pos_left hh (zero_lt_one.trans hF)
  have ht := mul_lt_mul_of_pos_right hF hv
  intro h
  rcases hb with h₁|h₁ <;> rcases h with h₂|h₂ <;>
    linarith only [h₁,h₂,hh,hr,hu,hp,ht]

theorem band_chain (h : CyclicNet A F R) (hF : 1<F) (hR : 1≤R)
    (ha : a∈A) (hl : a/F≤u) (hu : R^j*u<a) :
    ∃ B : Finset ℝ,B⊆A ∧ B.card=j+1 ∧
      ∀ b∈B,∃ v, u<v ∧ v≤a ∧ wraps F v b := by
  obtain ⟨ha',ha''⟩ := h.inside a ha
  have hp := zero_lt_one.trans hF
  have hr := zero_lt_one.trans_le hR
  have hu' := (div_pos (zero_lt_one.trans_le ha') hp).trans_le hl
  induction j generalizing u with
  | zero =>
    rw [pow_zero,one_mul] at hu
    refine ⟨{a},Finset.singleton_subset_iff.mpr ha,by simp,?_⟩
    intro b hb
    exact ⟨a,hu,le_rfl,Or.inl (Finset.mem_singleton.mp hb).symm⟩
  | succ j ih =>
    have ht : R*u<a/R^j := (lt_div_iff₀ (pow_pos hr _)).mpr (by
      rw [pow_succ] at hu
      linarith only [hu])
    have he : a/R^j≤F := (div_le_self (zero_le_one.trans ha')
      (one_le_pow₀ hR)).trans ha''.le
    obtain ⟨w,hw,hw',b,hb,he'⟩ := h.covers _ _
      ((div_le_div_of_nonneg_right ha' hp.le).trans hl) he ht
    have hs : R^j*w<a := by
      rw [mul_comm]
      exact (lt_div_iff₀ (pow_pos hr j)).mp hw'
    obtain ⟨T,hT,hc,hg⟩ := ih (hl.trans hw.le) hs (hu'.trans hw)
    have hn : b∉T := by
      intro hz
      obtain ⟨v,hv,hv',hj⟩ := hg b hz
      exact wrap_distinct hF (hu'.trans hw) (hl.trans_lt hw) hv' hv he' hj
    refine ⟨insert b T,Finset.insert_subset hb hT,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hn,hc]
    intro c hc'
    rcases Finset.mem_insert.mp hc' with rfl|hc'
    · exact ⟨w,hw,hw'.le.trans (div_le_self (zero_le_one.trans ha')
        (one_le_pow₀ hR)),he'⟩
    obtain ⟨v,hv,hv',hh'⟩ := hg c hc'
    exact ⟨_,hw.trans hv,hv',hh'⟩

end CyclicNet

section CyclicPrice

variable {A B : Finset ℝ} {F R S a b u v w t : ℝ} {j : ℕ}

theorem cyclic_floor (h : CyclicNet A F R) (hF : 1<F) (hR : 1≤R)
    (hr : R<F^2) (hj : R^j<F) : j+1≤A.card := by
  obtain ⟨a,ha⟩ := cycle_live h hF hr
  have hp := zero_lt_one.trans hF
  have ha' := zero_lt_one.trans_le (h.inside a ha).1
  have hu : R^j*(a/F)<a := by
    rw [←mul_div_assoc,div_lt_iff₀ hp,mul_comm a]
    exact mul_lt_mul_of_pos_right hj ha'
  obtain ⟨B,hB,hc,_⟩ := band_chain h hF hR ha le_rfl hu
  exact hc ▸ Finset.card_le_card hB

theorem empty_arc (h : CyclicNet A F R) (hF : 1<F) (hR : 1≤R)
    (hj : A.card=j+1) (ha : a∈A) (ht : a/F<t) (hv : t<a/R^j)
    (hb : b∈A) (hw : wraps F t b) : False := by
  have hp := zero_lt_one.trans hF
  have hu : R^j*t<a := by
    rw [mul_comm]
    exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hR) j)).mp hv
  obtain ⟨T,hT,hc,hg⟩ := band_chain h hF hR ha ht.le hu
  have he := Finset.eq_of_subset_of_card_le hT ((hj.trans hc.symm).le)
  obtain ⟨v,h₀,h₁,h₂⟩ := hg b (by rwa [he])
  have ht' := (div_pos (zero_lt_one.trans_le (h.inside _ ha).1) hp).trans ht
  exact wrap_distinct hF ht' ht h₁ h₀ hw h₂

def extraArc (F R : ℝ) (j : ℕ) (a b : ℝ) :=
  ∃ t,a/F<t ∧ t<a/R^j ∧ wraps F t b

theorem extra_arc (h : CyclicNet A F R) (g : CyclicNet B F S)
    (hF : 1<F) (hR : 1≤R) (hj : A.card=j+1) (hs : S*R^j<F)
    (ha : a∈A) : ∃ b∈B \ A,extraArc F R j a b := by
  obtain ⟨hl,hr⟩ := h.inside a ha
  have hp := zero_lt_one.trans hF
  have ht : S*(a/F)<a/R^j := by
    rw [←mul_div_assoc,div_lt_div_iff₀ hp (pow_pos (zero_lt_one.trans_le hR) _)]
    linarith only [mul_lt_mul_of_pos_right hs (zero_lt_one.trans_le hl)]
  obtain ⟨t,h₀,h₁,b,hb,hw⟩ := g.covers _ _ (div_le_div_of_nonneg_right hl hp.le)
    ((div_le_self (zero_le_one.trans hl) (one_le_pow₀ hR)).trans hr.le) ht
  exact ⟨_,Finset.mem_sdiff.mpr ⟨hb,fun hh =>
    empty_arc h hF hR hj ha h₀ h₁ hh hw⟩,t,h₀,h₁,hw⟩

end CyclicPrice

section ArcInjection

variable {A B : Finset ℝ} {F R S a a' b u v : ℝ} {j : ℕ}

theorem arc_separate (h : CyclicNet A F R) (hF : 1<F) (hR : 1≤R)
    (hj : A.card=j+1) (ha : a∈A) (ha' : a'∈A) (he : a<a')
    (hb : extraArc F R j a b) (hb' : extraArc F R j a' b) : False := by
  obtain ⟨u,h₀,h₁,hu⟩ := hb
  obtain ⟨v,h₂,h₃,hv⟩ := hb'
  obtain ⟨hl,hr⟩ := h.inside _ ha
  obtain ⟨hl',hr'⟩ := h.inside _ ha'
  have hp := zero_lt_one.trans hF
  have hh : u≠v := by
    intro hz
    exact empty_arc h hF hR hj ha (div_lt_div_of_pos_right he hp)
      (h₂.trans (hz ▸ h₁)) ha' (Or.inr (mul_div_cancel₀ _ hp.ne'))
  have hw := (div_lt_iff₀ hp).mp h₀
  have hw' := (div_lt_iff₀ hp).mp h₂
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact hh (hu.trans hv.symm)
  · exact empty_arc h hF hR hj ha
      (((div_lt_one hp).mpr hr).trans_le hl') (lt_trans
        (by linarith only [hu,hv,hw'] : a'<u) h₁) ha' (Or.inl rfl)
  · exact empty_arc h hF hR hj ha'
      (((div_lt_one hp).mpr hr').trans_le hl) (lt_trans
        (by linarith only [hu,hv,hw] : a<v) h₃) ha (Or.inl rfl)
  exact hh (mul_left_cancel₀ hp.ne' (hu.trans hv.symm))

theorem paired_cover (h : CyclicNet A F R) (g : CyclicNet B F S) (hAB : A⊆B)
    (hF : 1<F) (hR : 1≤R) (hj : A.card=j+1) (hs : S*R^j<F) :
    2*A.card≤B.card := by
  have hh (a : ↥A) : ∃ b : ↥(B \ A),extraArc F R j a.val b.val := by
    obtain ⟨b,hb,hw⟩ := extra_arc h g hF hR hj hs a.property
    exact ⟨⟨_,hb⟩,hw⟩
  choose f hf using hh
  have hinj : Function.Injective f := by
    intro a c he
    have hc := hf c
    rw [←he] at hc
    rcases lt_trichotomy a.val c.val with h'|h'|h'
    · exact (arc_separate h hF hR hj a.property c.property h' (hf a) hc).elim
    · exact Subtype.ext h'
    exact (arc_separate h hF hR hj c.property a.property h' hc (hf a)).elim
  have hu := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe,Fintype.card_coe,Finset.card_sdiff_of_subset hAB] at hu
  have hc := Finset.card_le_card hAB
  omega

theorem paired_floor (h : CyclicNet A F R) (g : CyclicNet B F S) (hAB : A⊆B)
    (hF : 1<F) (hR : 1≤R) (hS : 1≤S)
    (hr : R<F^2) (hs : S<F^2) (hj : 0<j)
    (hf : R^j<F) (hc : S^(j+1)<F) (hm : S*R^j<F) :
    2*(j+2)≤A.card+B.card := by
  have h₀ := cyclic_floor h hF hR hr hf
  have h₁ := cyclic_floor g hF hS hs hc
  by_cases he : A.card=j+1
  · have ht := paired_cover h g hAB hF hR he hm
    omega
  omega

end ArcInjection

section LocalPhase

variable {E : Finset ℝ} {x y t u F R D H : ℝ} {p : ℕ} {s : Bool}

/-- The normalized phase of a cut in a half-open radial band. -/
def atPhase (x D : ℝ) (s : Bool) (y : ℝ) := sg s*(y-x)/D

def bandCells (E : Finset ℝ) (x F D : ℝ) (s : Bool) :=
  E.filter (fun y => atPhase x D s y∈Set.Ico (1:ℝ) F)

def phases (E : Finset ℝ) (x F D : ℝ) (s : Bool) :=
  (bandCells E x F D s).image (atPhase x D s)

theorem back_phase (hD : 0<D) (x t : ℝ) (s : Bool) :
    atPhase x D s (radPt x s (D*t))=t := by
  unfold atPhase radPt
  cases s <;> simp [sg] <;> field_simp

theorem back_cell (hD : 0<D) (x y : ℝ) (s : Bool) :
    radPt x s (D*atPhase x D s y)=y := by
  unfold atPhase radPt
  cases s <;> simp [sg] <;> field_simp <;> ring

theorem phase_iff (hD : 0<D) : t∈phases E x F D s ↔
    1≤t ∧ t<F ∧ radPt x s (D*t)∈E := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h₀,h₁,h₂⟩ := Finset.mem_filter.mp hy
    exact ⟨h₁,h₂,by rwa [back_cell hD]⟩
  rintro ⟨h₀,h₁,h₂⟩
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨h₂,
    by rw [back_phase hD];exact ⟨h₀,h₁⟩⟩,back_phase hD _ _ _⟩

theorem expand_point (h : ClosedCuts E) (hx : stripDigit x p=x)
    (hy : radPt x s t∈E) (hl : H≤x) (hr : H≤1-x)
    (ht : 0<t) (hu : (2:ℝ)^p*t<H) :
    radPt x s (2^p*t)∈E := by
  have hh : (2:ℝ)^p*radPt x s t=radPt x s (2^p*t)+⌊(2:ℝ)^p*x⌋ := by
    unfold stripDigit at hx
    unfold radPt
    linarith only [hx]
  have hv := rad_inside hl hr (by positivity : (0:ℝ)<2^p*t) hu s
  exact (digit_exact _ hh hv) ▸ closed_strip h hy p

theorem phase_bill (E : Finset ℝ) (x F D : ℝ) (s : Bool) :
    (phases E x F D s).card≤(bandCells E x F D s).card :=
  Finset.card_image_le

end LocalPhase

section PhaseNets

variable {E : Finset ℝ} {x D R : ℝ} {p : ℕ}

theorem phase_net (h : ClosedCuts E) (hx : stripDigit x p=x) (hD : 0<D)
    (hl : D*2^p≤x) (hr : D*2^p≤1-x)
    (he : RingHits E x R (D*pix p) (D*2^p)) (s : Bool) :
    CyclicNet (phases E x (2^p) D s) (2^p) R := by
  refine ⟨fun t ht => ⟨((phase_iff hD).mp ht).1,((phase_iff hD).mp ht).2.1⟩,?_⟩
  intro u v hu hv hg
  have hp : (0:ℝ)<2^p := by positivity
  obtain ⟨w,⟨hw,hw'⟩,hh⟩ := he s (D*u) (D*v)
    (mul_pos hD ((pix_pos p).trans_le hu)) (mul_le_mul_of_nonneg_left hu hD.le)
    (mul_le_mul_of_nonneg_left hv hD.le) (by
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hg hD)
  let t := w/D
  have ht : u<t := (lt_div_iff₀ hD).mpr ((mul_comm _ _).trans_lt hw)
  have ht' : t<v := (div_lt_iff₀ hD).mpr (hw'.trans_eq (mul_comm _ _))
  have h₀ : D*t=w := mul_div_cancel₀ _ hD.ne'
  have h₁ : 0<t := ((pix_pos p).trans_le hu).trans ht
  refine ⟨t,ht,ht',?_⟩
  rcases le_or_gt 1 t with hl'|hl'
  · exact ⟨_,(phase_iff hD).mpr ⟨hl',ht'.trans_le hv,by rwa [h₀]⟩,Or.inl rfl⟩
  have hy : 1<2^p*t := by
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp (hu.trans_lt ht)
  have hz : 2^p*t<2^p := mul_lt_of_lt_one_right hp hl'
  have ha : radPt x s (D*t)∈E := by rwa [h₀]
  have hb : (2:ℝ)^p*(D*t)<D*2^p := by
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hz hD
  have hc := expand_point h hx ha hl hr (mul_pos hD h₁) hb
  rw [mul_left_comm] at hc
  exact ⟨_,(phase_iff hD).mpr ⟨hy.le,hz,hc⟩,Or.inr rfl⟩

theorem next_phase (h : ClosedCuts E) (hx : stripDigit x p=x) (hD : 0<D)
    (hl : D*2^p≤x) (hr : D*2^p≤1-x) (s : Bool) :
    phases E x (2^p) (D*pix p) s⊆phases E x (2^p) D s := by
  intro t ht
  have hh := mul_pos hD (pix_pos p)
  obtain ⟨h₀,h₁,h₂⟩ := (phase_iff hh).mp ht
  have he : (2:ℝ)^p*(D*pix p*t)=D*t := by
    rw [←mul_assoc,mul_left_comm ((2:ℝ)^p),pix_mul,mul_one]
  have hu : (2:ℝ)^p*(D*pix p*t)<D*2^p := by
    rw [he]
    exact mul_lt_mul_of_pos_left h₁ hD
  have ha := expand_point h hx h₂ hl hr (mul_pos hh (zero_lt_one.trans_le h₀)) hu
  exact (phase_iff hD).mpr ⟨h₀,h₁,by rwa [he] at ha⟩

end PhaseNets

end Feedback

#print axioms Feedback.level_live
#print axioms Feedback.level_at
#print axioms Feedback.level_move
#print axioms Feedback.level_pred
#print axioms Feedback.step_digit
#print axioms Feedback.level_closed
#print axioms Feedback.pin_position
#print axioms Feedback.pin_context
#print axioms Feedback.pin_memory
#print axioms Feedback.pin_holds
#print axioms Feedback.pin_rows
#print axioms Feedback.curved_square
#print axioms Feedback.curved_lens
#print axioms Feedback.curved_cover
#print axioms Feedback.mixed_square
#print axioms Feedback.debt_pos
#print axioms Feedback.core_pos
#print axioms Feedback.core_near
#print axioms Feedback.pivot_lower
#print axioms Feedback.quartic_energy
#print axioms Feedback.price_guard
#print axioms Feedback.energy_guard
#print axioms Feedback.active_panel
#print axioms Feedback.guard_charge
#print axioms Feedback.guard_minimal
#print axioms Feedback.cycle_live
#print axioms Feedback.wrap_distinct
#print axioms Feedback.band_chain
#print axioms Feedback.cyclic_floor
#print axioms Feedback.empty_arc
#print axioms Feedback.extra_arc
#print axioms Feedback.arc_separate
#print axioms Feedback.paired_cover
#print axioms Feedback.paired_floor
#print axioms Feedback.back_phase
#print axioms Feedback.back_cell
#print axioms Feedback.phase_iff
#print axioms Feedback.expand_point
#print axioms Feedback.phase_bill
#print axioms Feedback.phase_net
#print axioms Feedback.next_phase
