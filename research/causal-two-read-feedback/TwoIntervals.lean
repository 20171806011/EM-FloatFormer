import TwoAlignment

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section Blend

def mix (x y r : ℝ) := (1-r)*x+r*y

def variance (x y r : ℝ) := r*(1-r)*(x-y)^2

variable {x y r t : ℝ} {P : Model}

theorem mix_bound (hr : unitPt r) {l u : ℝ} (hx : x∈Set.Icc l u)
    (hy : y∈Set.Icc l u) : mix x y r∈Set.Icc l u := by
  have hv := sub_nonneg.mpr hr.2
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 hv,mul_le_mul_of_nonneg_left hy.1 hr.1]
  linarith only [mul_le_mul_of_nonneg_left hx.2 hv,mul_le_mul_of_nonneg_left hy.2 hr.1]

theorem blend_in (hr : unitPt r) (hx : unitPt x) (hy : unitPt y) :
    unitPt (mix x y r) := mix_bound hr hx hy

theorem mix_le (hr : unitPt r) (hx : x≤t) (hy : y≤t) : mix x y r≤t := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left hy hr.1]

theorem blend_between {z : ℝ} (h : z∈Set.Icc x y) :
    ∃ r, unitPt r ∧ mix x y r=z := by
  rcases (h.1.trans h.2).eq_or_lt with he|he
  · exact ⟨0,by norm_num [unitPt],by unfold mix;linarith only [h.1,h.2,he]⟩
  have hh := sub_pos.mpr he
  refine ⟨(z-x)/(y-x),⟨div_nonneg (sub_nonneg.mpr h.1) hh.le,
    (div_le_one hh).mpr (by linarith only [h.2])⟩,?_⟩
  unfold mix
  field_simp
  ring

theorem var_nonneg (hr : unitPt r) : 0≤variance x y r :=
  mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) (sq_nonneg _)

theorem mix_square (x y r t : ℝ) :
    (t-mix x y r)^2=mix ((t-x)^2) ((t-y)^2) r-variance x y r := by
  unfold mix variance
  ring

theorem blend_shape (P : Model) (x y r : ℝ) :
    P.shape (mix x y r)=mix (P.shape x) (P.shape y) r+2*variance x y r/P.c^2 := by
  have hc := pivot_pos P
  unfold Model.shape mix variance
  field_simp
  ring

theorem square_shift (ht : bounded t) (hx : bounded x) (hy : bounded y) (he : x≤y) :
    (t-y)^2≤(t-x)^2+4*(y-x) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr he)
    (show 0≤4-y-x+2*t by linarith only [ht.1,hx.2,hy.2])]

end Blend

section ChargeConvex

variable {x y r C : ℝ} {P : Model}

theorem shape_mix_square (P : Model) (hr : unitPt r) (hx : unitPt x) (hy : unitPt y)
    {t : ℝ} (ht : bounded t) :
    P.β*(t-P.shape (mix x y r))^2 ≤
      P.β*mix ((t-P.shape x)^2) ((t-P.shape y)^2) r+variance x y r/2 := by
  have hb : bounded (mix (P.shape x) (P.shape y) r) :=
    mix_bound hr (shape_range P hx) (shape_range P hy)
  have hv := var_nonneg (x:=x) (y:=y) hr
  have hc := pivot_pos P
  have he : mix (P.shape x) (P.shape y) r≤P.shape (mix x y r) := by
    rw [blend_shape]
    exact le_add_of_nonneg_right (by positivity)
  have hu := square_shift ht hb (shape_range P (blend_in hr hx hy)) he
  rw [blend_shape,mix_square,add_sub_cancel_left] at hu
  have hf : P.β*(4*(2*variance x y r/P.c^2))≤variance x y r/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right P.small hv]
  rw [blend_shape]
  linarith only [mul_le_mul_of_nonneg_left hu P.weight.le,hf,
    mul_nonneg P.weight.le (var_nonneg (x:=P.shape x) (y:=P.shape y) hr)]

theorem toll_mix (P : Model) (hr : unitPt r) (hx : unitPt x) (hy : unitPt y)
    (e z : Bool) (b : Probe) :
    P.toll (mix x y r) e z b ≤
      mix (P.toll x e z b) (P.toll y e z b) r+variance x y r/2 := by
  have he := shape_mix_square P hr hx hy b.hfocus
  unfold Model.toll
  unfold mix at he ⊢
  linarith only [he]

theorem charge_mix (P : Model) (hr : unitPt r) (hx : unitPt x) (hy : unitPt y)
    (d : Profile) (e : Bool) (a : Action) (b : Bool → Probe) :
    charge P d (mix x y r) e a b+variance x y r/2≤
      mix (charge P d x e a b) (charge P d y e a b) r := by
  have he (i : Bool) := mul_le_mul_of_nonneg_left
    (toll_mix P hr hx hy e (d.lane i) (b (d.lane i))) (mass_pos d).1.le
  have hf := mul_le_mul_of_nonneg_right (mass_pos d).2.1 (var_nonneg (x:=x) (y:=y) hr)
  have h₀ := he false
  have h₁ := he true
  unfold charge fair
  rw [mix_square]
  unfold mix at *
  linarith only [hf,h₀,h₁]

theorem endpoint_test (P : Model) (hx : unitPt x) (hy : unitPt y) (d : Profile)
    (e : Bool) (a : Action) (b : Bool → Probe)
    (hl : charge P d x e a b≤C) (hu : charge P d y e a b≤C)
    {u : ℝ} (h : u∈Set.Icc x y) :
    charge P d u e a b≤C := by
  obtain ⟨r,hr,rfl⟩ := blend_between h
  linarith only [charge_mix P hr hx hy d e a b,mix_le hr hl hu,
    var_nonneg (x:=x) (y:=y) hr]

theorem charge_continuous (P : Model) (d : Profile)
    (e : Bool) (a : Action) (b : Bool → Probe) :
    Continuous (fun x => charge P d x e a b) := by
  unfold charge fair Model.toll Model.shape
  fun_prop (disch:=first | exact pow_ne_zero _ (pivot_pos P).ne' | positivity)

end ChargeConvex

section Words

abbrev Letter := Bool × Bool
abbrev Word := List Letter

/-- Histories are stored with newest symbol first, for induction only. -/
def coord : Word → ℝ
  | [] => 0
  | a::w => step (coord w) a.1

def method (split : Bool) (e : Bool) : Bool := if split then e else true

def signAt (split : Bool) : Word → Bool
  | [] => true
  | a::_ => method split a.2

def enabled (split e : Bool) := split=true ∨ e=true

theorem method_valid (s e : Bool) : enabled s (method s e) := by
  cases s <;> simp [enabled,method]

theorem valid_method {s e : Bool} (h : enabled s e) : method s e=e := by
  rcases h with (rfl|rfl) <;> simp [method]

theorem word_valid (s : Bool) (w : Word) : enabled s (signAt s w) := by
  cases w
  · exact Or.inr rfl
  exact method_valid _ _

theorem step_in {x : ℝ} (h : unitPt x) (i : Bool) : unitPt (step x i) := by
  cases i <;> simp [step,unitPt] <;> constructor <;> linarith only [h.1,h.2]

theorem step_mono {x y : ℝ} (h : x≤y) (i : Bool) : step x i≤step y i := by
  unfold step
  linarith only [h]

theorem step_continuous (i : Bool) : Continuous (fun x => step x i) := by
  unfold step
  fun_prop

theorem coord_in (w : Word) : unitPt (coord w) := by
  induction w with
  | nil => norm_num [coord,unitPt]
  | cons a w ih => exact step_in ih a.1

theorem step_shrink (x y : ℝ) (i : Bool) : |step x i-step y i|=|x-y|/2 := by
  unfold step
  rw [←sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem step_onto {x : ℝ} (h : unitPt x) : ∃ i u,unitPt u ∧ step u i=x := by
  by_cases hl : x≤1/2
  · exact ⟨false,2*x,⟨by linarith only [h.1],by linarith only [hl]⟩,by simp [step]⟩
  exact ⟨true,2*x-1,⟨by linarith only [hl],by linarith only [h.2]⟩,
    by simp [step]⟩

theorem word_pixel {s e : Bool} (he : enabled s e) (n : ℕ) {x : ℝ} (h : unitPt x) :
    ∃ w : Word,signAt s w=e ∧ |x-coord w|≤pix n := by
  induction n generalizing x with
  | zero =>
    refine ⟨[(false,e)],valid_method he,?_⟩
    have hx := h.1
    simpa [coord,step,pix,abs_of_nonneg hx] using h.2
  | succ n ih =>
    obtain ⟨i,u,hu,rfl⟩ := step_onto h
    obtain ⟨w,_,hw⟩ := ih hu
    refine ⟨(i,e)::w,valid_method he,?_⟩
    rw [coord,step_shrink,show pix (n+1)=pix n/2 by unfold pix;rw [pow_succ];ring]
    exact div_le_div_of_nonneg_right hw (by norm_num)

end Words

section Panels

variable {M K L : Type} {split e : Bool} {x C : ℝ}

def obeys (split : Bool) (P : Model) (C : ℝ) (D : Device M K L) (name : Word → M) :=
  ∀ w : Word,regret P (coord w) (signAt split w) (row D (name w))≤C

structure Process (M : Type) where
  beginAt : M
  update : M → Letter → M

def Process.run (F : Process M) : Word → M
  | [] => F.beginAt
  | a::w => F.update (F.run w) a

/-- Each row can own an interval per orientation. A transition must work
on every interval of its source row without seeing the old orientation. -/
structure Panel (M : Type) where
  active : M → Bool → Prop
  lo : M → Bool → ℝ
  hi : M → Bool → ℝ

def holds (I : Panel M) (m : M) (e : Bool) (x : ℝ) :=
  I.active m e ∧ x∈Set.Icc (I.lo m e) (I.hi m e)

def spans (I : Panel M) (split : Bool) :=
  ∀ e,enabled split e → ∀ x,unitPt x → ∃ m,holds I m e x

def valid (I : Panel M) (B : Book M K) (P : Model) (d : Profile) (C : ℝ) :=
  ∀ m e,I.active m e →
    unitPt (I.lo m e) ∧ unitPt (I.hi m e) ∧ I.lo m e≤I.hi m e ∧ readable B m ∧
    B.bill P d (I.lo m e) e m≤C ∧ B.bill P d (I.hi m e) e m≤C

def forwards (I : Panel M) (split : Bool) (m : M) (a : Letter) (n : M) :=
  ∀ e,I.active m e → I.active n (method split a.2) ∧
    I.lo n (method split a.2)≤step (I.lo m e) a.1 ∧
    step (I.hi m e) a.1≤I.hi n (method split a.2)

def stable (I : Panel M) (split : Bool) := ∀ m a,∃ n,forwards I split m a n

def traces (u : Word → M) (split : Bool) (m : M) (e : Bool) :=
  {x | ∃ w,u w=m ∧ signAt split w=e ∧ coord w=x}

def envelope (u : Word → M) (split : Bool) : Panel M where
  active m e := (traces u split m e).Nonempty
  lo m e := sInf (traces u split m e)
  hi m e := sSup (traces u split m e)

theorem trace_range (u : Word → M) (s : Bool) (m : M) (e : Bool) :
    traces u s m e⊆Set.Icc (0:ℝ) 1 := by
  rintro _ ⟨w,_,_,rfl⟩
  exact coord_in w

theorem trace_lo (u : Word → M) (s : Bool) (m : M) (e : Bool) :
    BddBelow (traces u s m e) := ⟨0,fun _ h => (trace_range u s m e h).1⟩

theorem trace_hi (u : Word → M) (s : Bool) (m : M) (e : Bool) :
    BddAbove (traces u s m e) := ⟨1,fun _ h => (trace_range u s m e h).2⟩

theorem trace_holds {u : Word → M} {m : M} (h : x∈traces u split m e) :
    holds (envelope u split) m e x :=
  ⟨⟨x,h⟩,csInf_le (trace_lo u split m e) h,le_csSup (trace_hi u split m e) h⟩

end Panels

section Envelope

variable {M K L : Type} {s e : Bool} {x C : ℝ} {P : Model} {d : Profile}
    {m : M} {u : Word → M} {D : Device M K L}

theorem dense_extend {S : Set ℝ} (he : enabled s e) (hS : IsClosed S)
    (hf : ∀ w,signAt s w=e → coord w∈S) (hx : unitPt x) : x∈S := by
  apply hS.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hd
  obtain ⟨n,hn⟩ := pick_depth hd
  obtain ⟨w,hw,ht⟩ := word_pixel he n hx
  exact ⟨coord w,hf w hw,by rw [Real.dist_eq];exact ht.trans_lt hn⟩

theorem closed_holds (I : Panel M) (m : M) (e : Bool) :
    IsClosed {x | holds I m e x} := by
  by_cases h : I.active m e
  · simpa only [holds,h,true_and,Set.ofPred_mem_eq] using (isClosed_Icc (a:=I.lo m e) (b:=I.hi m e))
  simp [holds,h]

theorem trace_span [Finite M] (u : Word → M) (s : Bool) :
    spans (envelope u s) s := by
  intro e he x hx
  let T (m : M) := {x | holds (envelope u s) m e x}
  have hh : ∀ w,signAt s w=e → coord w∈⋃ m,T m := by
    intro w hw
    refine Set.mem_iUnion.mpr ⟨u w,?_⟩
    exact trace_holds (show coord w∈traces u s (u w) e from ⟨w,rfl,hw,rfl⟩)
  exact Set.mem_iUnion.mp (dense_extend he
    (isClosed_iUnion_of_finite fun m => closed_holds (envelope u s) m e) hh hx)

theorem endpoint_in {S : Set ℝ} (h : (envelope u s).active m e)
    (hs : IsClosed S) (ht : traces u s m e⊆S) :
    (envelope u s).lo m e∈S ∧ (envelope u s).hi m e∈S :=
  ⟨closure_minimal ht hs (csInf_mem_closure h (trace_lo u s m e)),
    closure_minimal ht hs (csSup_mem_closure h (trace_hi u s m e))⟩

theorem trace_valid (hd : compatible D d) (hC : C<31) (h : obeys s P C D u) :
    valid (envelope u s) (extract D) P d C := by
  intro m e ha
  obtain ⟨x,w,hw,he,hx⟩ := ha
  subst m e x
  have ho := h w
  have hm := (extract_bill P (coord_in w) hd (ho.trans_lt hC)).1
  have ht := trace_holds (show coord w∈traces u s (u w) (signAt s w) from
    ⟨w,rfl,rfl,rfl⟩)
  have he := endpoint_in ht.1 isClosed_Icc (trace_range _ _ _ _)
  refine ⟨he.1,he.2,ht.2.1.trans ht.2.2,hm,?_⟩
  have hg : Continuous (fun x => (extract D).bill P d x (signAt s w) (u w)) :=
    charge_continuous _ _ _ _ _
  apply endpoint_in ht.1 (isClosed_le hg continuous_const)
  rintro x ⟨w',hu,he',rfl⟩
  change (extract D).bill P d (coord w') (signAt s w) (u w)≤C
  rw [←hu,←he']
  exact (extract_bill P (coord_in w') hd ((h w').trans_lt hC)).2.trans (h w')

end Envelope

section Flow

variable {M K L : Type} {s e : Bool} {x C : ℝ} {P : Model} {d : Profile}
    {m n : M} {I : Panel M} {D : Device M K L} {B : Book M K}

theorem trace_stable (s : Bool) (F : Process M) : stable (envelope F.run s) s := by
  intro m a
  refine ⟨F.update m a,?_⟩
  intro e h
  let I:=envelope F.run s
  let n:=F.update m a
  let g:=method s a.2
  have hh : traces F.run s m e⊆(fun x => step x a.1) ⁻¹' {u | holds I n g u} := by
    rintro _ ⟨w,hw,_,rfl⟩
    exact trace_holds (show step (coord w) a.1∈traces F.run s n g from
      ⟨a::w,by simp only [Process.run,hw,n],rfl,rfl⟩)
  have ht := endpoint_in h (IsClosed.preimage (step_continuous a.1)
    (closed_holds I n g)) hh
  have h₀ : holds I n g (step (I.lo m e) a.1) := ht.1
  have h₁ : holds I n g (step (I.hi m e) a.1) := ht.2
  exact ⟨h₀.1,h₀.2.1,h₁.2.2⟩

theorem forward_holds {a : Letter} (hu : forwards I s m a n)
    (h : holds I m e x) :
    holds I n (method s a.2) (step x a.1) :=
  ⟨(hu e h.1).1,(hu e h.1).2.1.trans (step_mono h.2.1 a.1),
    (step_mono h.2.2 a.1).trans (hu e h.1).2.2⟩

theorem deploy_holds (h : valid I B P d C) (hm : holds I m e x) :
    regret P x e (row (deploy d B) m)≤C := by
  obtain ⟨hx,hy,_,hr,hl,hu⟩ := h _ _ hm.1
  rw [deploy_bill P d x e hr]
  exact endpoint_test P hx hy d e _ _ hl hu hm.2

theorem build_process (hs : spans I s) (ht : stable I s) :
    ∃ F : Process M, ∀ w,holds I (F.run w) (signAt s w) (coord w) := by
  obtain ⟨m,hm⟩ := hs true (Or.inr rfl) 0 (by norm_num [unitPt])
  unfold stable at ht
  choose f hf using ht
  refine ⟨⟨m,f⟩,?_⟩
  intro w
  induction w with
  | nil => exact hm
  | cons a w ih => exact forward_holds (hf _ a) ih

theorem online_sound (hs : spans I s) (ht : stable I s) (hv : valid I B P d C) :
    ∃ F : Process M,obeys s P C (deploy d B) F.run := by
  obtain ⟨F,hF⟩ := build_process hs ht
  exact ⟨F,fun w => deploy_holds hv (hF w)⟩

theorem terminal_sound (hs : spans I s) (hv : valid I B P d C) :
    ∃ u : Word → M,obeys s P C (deploy d B) u := by
  choose u hu using fun w => hs _ (word_valid s w) _ (coord_in w)
  exact ⟨u,fun w => deploy_holds hv (hu w)⟩

end Flow

section Certificate

variable {M K L R : Type} {s online : Bool} {C : ℝ} {P : Model} {d : Profile}
    {I : Panel M} {D : Device M K L} {B : Book M K}

def serves (online s : Bool) (P : Model) (C : ℝ) (D : Device M K L) :=
  ∃ u : Word → M, obeys s P C D u ∧ (online=true → ∃ F : Process M, F.run=u)

def admissible (l : ℕ) (d : Profile) :=
  (d=double ∧ 4≤l) ∨ (d.both=false ∧ l=3)

def certified (online s : Bool) (P : Model) (C : ℝ) (d : Profile)
    (I : Panel M) (B : Book M K) :=
  spans I s ∧ (online=true → stable I s) ∧ valid I B P d C

def extendFinal [Nonempty R] (f : R ↪ L) (D : Device M K R) : Device M K L where
  first := D.first
  hand := D.hand
  second := D.second
  save j y := f (D.save j y)
  reply l := D.reply (Function.invFun f l)

theorem row_same [Nonempty R] (f : R ↪ L) (D : Device M K R) (m : M) :
    row (extendFinal f D) m=row D m := by
  have h : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun f.injective
  unfold row via
  simp [extendFinal,show ∀ r,Function.invFun f (f r)=r from h]

theorem admissible_out [Fintype L] (D : Device M K L) (hL : 3≤Fintype.card L) :
    ∃ d,admissible (Fintype.card L) d ∧ compatible D d := by
  by_cases h : 4≤Fintype.card L
  · exact ⟨double,Or.inl ⟨rfl,h⟩,Or.inl rfl⟩
  obtain ⟨z,hz⟩ := not_full D (by omega)
  exact ⟨mono z,Or.inr ⟨rfl,by omega⟩,Or.inr hz⟩

theorem build_certificate [Finite M] (h : serves online s P C D)
    (hd : compatible D d) (hc : C<31) :
    ∃ I,certified online s P C d I (extract D) := by
  obtain ⟨u,hu,hF⟩ := h
  refine ⟨envelope u s,trace_span _ _,?_,trace_valid hd hc hu⟩
  intro ho
  obtain ⟨F,rfl⟩ := hF ho
  exact trace_stable s F

theorem deploy_certificate (h : certified online s P C d I B) :
    serves online s P C (deploy d B) := by
  by_cases ho : online=true
  · obtain ⟨F,hF⟩ := online_sound h.1 (h.2.1 ho) h.2.2
    exact ⟨F.run,hF,fun _ => ⟨F,rfl⟩⟩
  obtain ⟨u,hu⟩ := terminal_sound h.1 h.2.2
  exact ⟨u,hu,fun h' => (ho h').elim⟩

theorem certificate_iff (M K L : Type) [Fintype M] [Fintype L]
    (hL : 3≤Fintype.card L) (hc : C<31) (P : Model) (online s : Bool) :
    (∃ D : Device M K L, serves online s P C D) ↔
    ∃ (d : Profile) (I : Panel M) (B : Book M K), admissible (Fintype.card L) d ∧ certified online s P C d I B := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨d,ha,hd⟩ := admissible_out D hL
    obtain ⟨I,hI⟩ := build_certificate hD hd hc
    exact ⟨d,I,extract D,ha,hI⟩
  rintro ⟨d,I,B,ha,h⟩
  have hs : Fintype.card (Final d)≤Fintype.card L := by
    rw [final_card]
    rcases ha with ⟨rfl,hh⟩|⟨hh,he⟩
    · exact hh
    simp [hh,he]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hs
  let _ : Nonempty (Final d) := ⟨record d true true⟩
  obtain ⟨u,hu,hF⟩ := deploy_certificate h
  refine ⟨extendFinal f (deploy d B),u,?_,hF⟩
  intro w
  rw [row_same]
  exact hu w

end Certificate

section NoHoles

variable {M : Type} {s e : Bool}

def noHoles (I : Panel M) (s : Bool) :=
  ∀ e,enabled s e →
    (∃ m,holds I m e 0) ∧
    ∀ m,I.active m e → 0≤I.hi m e → I.hi m e<1 →
      ∃ n,I.active n e ∧ I.lo n e≤I.hi m e ∧ I.hi m e<I.hi n e

theorem right_room [Finite M] {I : Panel M} (h : spans I s)
    (he : enabled s e) {x : ℝ} (hx : 0≤x) (hu : x<1) :
    ∃ n,I.active n e ∧ I.lo n e≤x ∧ x<I.hi n e := by
  classical
  let S := ⋃ n : {m : M // x<I.hi m e}, {y | holds I n.val e y}
  have hc : IsClosed S :=
    isClosed_iUnion_of_finite fun n => closed_holds I n.val e
  have hx' : x∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro r hr
    let t:=min (1-x) (r/2)
    have ht : 0<t := lt_min (sub_pos.mpr hu) (by positivity)
    have ht' : t≤1-x := min_le_left _ _
    obtain ⟨m,hm⟩ := h e he (x+t) ⟨by linarith only [hx,ht],by linarith only [ht']⟩
    have hm' : x<I.hi m e := lt_of_lt_of_le (by linarith only [ht]) hm.2.2
    refine ⟨x+t,Set.mem_iUnion.mpr ⟨⟨m,hm'⟩,hm⟩,?_⟩
    rw [Real.dist_eq,show x-(x+t)= -t by ring,abs_neg,abs_of_pos ht]
    exact (min_le_right _ _).trans_lt (by linarith only [hr])
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hc.closure_subset hx')
  change holds I n.val e x at hn
  exact ⟨n.val,hn.1,hn.2.1,n.property⟩

theorem spans_iff [Fintype M] (I : Panel M) (s : Bool) :
    spans I s ↔ noHoles I s := by
  constructor
  · intro h e he
    exact ⟨h e he 0 (by norm_num [unitPt]), fun _ _ hx hu => right_room h he hx hu⟩
  intro h e he x hx
  classical
  obtain ⟨⟨n,hn⟩,hu⟩ := h e he
  let S := Finset.univ.filter fun m : M => I.active m e ∧ I.lo m e≤x
  have hn' : n∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn.1,hn.2.1.trans hx.1⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image S (fun m => I.hi m e) ⟨n,hn'⟩
  obtain ⟨ha,hl⟩ := (Finset.mem_filter.mp hm).2
  refine ⟨m,ha,hl,?_⟩
  by_contra! hh
  obtain ⟨j,hj,hj',hw⟩ := hu m ha (hn.2.2.trans (hmax _ hn')) (hh.trans_le hx.2)
  exact hw.not_ge (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hj'.trans hh.le⟩))

end NoHoles

end Feedback

#print axioms Feedback.mix_bound
#print axioms Feedback.blend_in
#print axioms Feedback.mix_le
#print axioms Feedback.blend_between
#print axioms Feedback.var_nonneg
#print axioms Feedback.mix_square
#print axioms Feedback.blend_shape
#print axioms Feedback.square_shift
#print axioms Feedback.shape_mix_square
#print axioms Feedback.toll_mix
#print axioms Feedback.charge_mix
#print axioms Feedback.endpoint_test
#print axioms Feedback.charge_continuous
#print axioms Feedback.method_valid
#print axioms Feedback.valid_method
#print axioms Feedback.word_valid
#print axioms Feedback.step_in
#print axioms Feedback.step_mono
#print axioms Feedback.step_continuous
#print axioms Feedback.coord_in
#print axioms Feedback.step_shrink
#print axioms Feedback.step_onto
#print axioms Feedback.word_pixel
#print axioms Feedback.trace_range
#print axioms Feedback.trace_lo
#print axioms Feedback.trace_hi
#print axioms Feedback.trace_holds
#print axioms Feedback.dense_extend
#print axioms Feedback.closed_holds
#print axioms Feedback.trace_span
#print axioms Feedback.endpoint_in
#print axioms Feedback.trace_valid
#print axioms Feedback.trace_stable
#print axioms Feedback.forward_holds
#print axioms Feedback.deploy_holds
#print axioms Feedback.build_process
#print axioms Feedback.online_sound
#print axioms Feedback.terminal_sound
#print axioms Feedback.row_same
#print axioms Feedback.admissible_out
#print axioms Feedback.build_certificate
#print axioms Feedback.deploy_certificate
#print axioms Feedback.certificate_iff
#print axioms Feedback.right_room
#print axioms Feedback.spans_iff
