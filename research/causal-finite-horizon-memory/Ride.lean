import Renew
noncomputable section
namespace Marginal

variable (K : Kit) {t : Fin K.P} {l : Bool} {s w a b x y c z : ℝ}

theorem clock_multiple (l : Bool) (h : 0 < cap K l) : multiple K.P (cap K l) := by
  cases l
  · change 0 < K.β at h
    exact K.sync (h.trans_le K.beta)
  exact ⟨1,by simp [cap]⟩

theorem neutral_extra (l : Bool) : multiple (extra K l) (cap K l) := by
  cases l
  · exact ⟨1,by simp [extra,cap]⟩
  exact ⟨0,by simp [extra,cap]⟩

theorem front_after (_ha : 0 ≤ a) (hb : 0 ≤ b) (ba : b ≤ a)
    (hs : 0 < s) (hx : 0 < x) (h : x ≤ phi K.p s) :
    glide K.p a x ≤ phi K.p (s+b) := by
  have j := inv_anti K.p hx h
  rw [inv_phi (pos_p K) hs] at j
  exact phi_anti (pos_p K) (by positivity) (by linarith)

theorem shift_image (h : Live K t l s w) (hb : 0 ≤ b)
    (ha : 1 ≤ a) (ba : b ≤ a) (budget : (a-b)*phi K.p (s+w) ≤ K.r)
    (e : window K l s w x) :
    window K l (s+b) w (glide K.p a x) := by
  obtain ⟨x0,x1,xs,lo⟩ := e
  have ha0 : 0 ≤ a := by linarith
  have p0 := pos_p K
  refine ⟨phi_pos _ _,(glide_small p0 ha0 x0).trans x1,
    front_after K ha0 hb ba h.phase_ok.size.1 x0 xs,?_⟩
  have q := glide_guard p0 ha x0 (phi_pos _ _) (phi_cap p0 h.end_ok) K.rp.le
    (available K l).1 lo hb ba budget
  rw [glide,inv_phi p0 (zero_lt_one.trans_le h.end_ok)] at q
  rw [show s+b+w=s+w+b by ring]
  exact q

theorem ride (h : Live K t l s w) (hb : 0 ≤ b)
    (ha : 1 ≤ a) (ba : b ≤ a) (budget : (a-b)*phi K.p (s+w) ≤ K.r)
    (step : multiple (b-1) (cap K l)) :
    ∃ q, legal K (tick t) q ∧ ∀ x, window K l s w x → around K q (glide K.p a x) := by
  have f := h.phase_ok
  have g := shrink_period f.depth
  have e := cyclic_shift t f.loc (mult_trans g (clock_multiple K l h.cap_ok))
    (mult_trans g step)
  rw [show 1+(b-1)=b by ring] at e
  have temp : Patch K.p (tick t).val (cap K l) K.r (s+b) w :=
    ⟨f.depth,e,later f.size K.rp.le (le_add_of_nonneg_right hb)⟩
  obtain ⟨u,v,f',i,j⟩ := promote (pos_p K) h.cap_ok K.rp temp
  have k : s+w ≤ u+v := by linarith
  have g' := later_gap K h.gap_ok (zero_lt_one.trans_le h.end_ok) k
  obtain ⟨q,m,d⟩ := refresh K (t:=tick t) f' (h.end_ok.trans k) h.cap_ok g'
  refine ⟨q,m,?_⟩
  intro x hx
  obtain ⟨x0,x1,xs,lo⟩ := shift_image K h hb ha ba budget hx
  apply d
  have p0 := pos_p K
  have edge := h.end_ok.trans (show s+w ≤ s+b+w by linarith)
  exact ⟨x0,x1,xs.trans (phi_anti p0 f'.size.1 i),
    by linarith [phi_anti p0 (zero_lt_one.trans_le edge) j]⟩

theorem hold_plan (h : Live K t l s w) :
    ∃ q, legal K (tick t) q ∧ ∀ x, window K l s w x → around K q (glide K.p 1 x) :=
  ride K (b:=1) h zero_le_one le_rfl le_rfl (by simpa using K.rp.le) ⟨0,by simp⟩

theorem fast_plan (h : Live K t l s w) :
    ∃ q, legal K (tick t) q ∧ ∀ x, window K l s w x →
      around K q (glide K.p (1+K.η) x) := by
  have ep : 0 ≤ extra K l := by
    cases l
    · exact h.cap_ok.le
    exact le_rfl
  apply ride K (b:=1+extra K l) h (by linarith) (le_add_of_nonneg_right K.ep)
  · linarith [lower_gap K l]
  · rw [show 1+K.η-(1+extra K l)=K.η-extra K l by ring]
    exact h.gap_ok
  rw [add_sub_cancel_left]
  exact neutral_extra K l

theorem center_bounds (e : Record) : 0 < centerAt K e ∧ centerAt K e ≤ 1 := by
  cases e
  · next k =>
      have hp := K.index
      have hr := K.rp
      exact ⟨phi_pos _ _,phi_cap (show 0 < K.p-1 by omega)
        (le_add_of_nonneg_right (by positivity))⟩
  · exact ⟨phi_pos _ _,phi_cap (pos_p K) (le_max_left _ _)⟩
  exact ⟨K.rp,(unit_lt_one K).le⟩

theorem load_plan (h : 1/4 ≤ c) (cc : c ≤ 1/2) (e : Record) (m : legal K t e) :
    ∃ q, legal K (tick t) q ∧ ∀ x, around K e x →
      around K q (loadAt K.p c x) := by
  obtain ⟨v0,v1⟩ := center_bounds K e
  have p0 := pos_p K
  have y := (load_bounds p0 h cc v0 le_rfl v1).2.1
  obtain ⟨q,g,f⟩ := restart K (tick t) (show 0 < loadAt K.p c (centerAt K e) from phi_pos _ _) y
  refine ⟨q,g,?_⟩
  intro x hx
  obtain ⟨x0,xu,_,err⟩ := all_estimates K t e m x hx
  obtain ⟨z,_,d⟩ := load_bounds p0 h cc x0 xu v1
  apply f
  refine ⟨phi_pos _ _,z,?_⟩
  have cap1 : (loadAt K.p c (centerAt K e))^K.p ≤ 1 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ loadAt K.p c (centerAt K e) from
      (phi_pos _ _).le) y K.p
  unfold allowance
  linarith [mul_le_mul_of_nonneg_left cap1 K.rp.le,small_unit K,K.rp]

theorem top_plan (k : ℕ) (ha : 1 ≤ a) (t : Fin K.P) :
    ∃ q, legal K (tick t) q ∧ ∀ x, around K (.high k) x →
      around K q (glide K.p a x) := by
  obtain ⟨u0,u1⟩ := center_bounds K (.high k)
  change 0 < point K k at u0
  have a0 : 0 ≤ a := by linarith
  have m := glide_small (pos_p K) a0 u0
  have z0 : 0 < glide K.p a (point K k) := phi_pos _ _
  obtain ⟨q,v,f⟩ := restart K (tick t) z0 (m.trans u1)
  refine ⟨q,v,?_⟩
  intro x hx
  obtain ⟨x0,xu,_,err⟩ := hx
  apply f
  refine ⟨phi_pos _ _,glide_mono (pos_p K) a0 x0 xu,?_⟩
  have d := attenuation (pos_p K) ha x0 u0 u1 (by have h := K.rp; positivity)
    (residual_space K) err
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0.le m K.p)
    (by have h := K.rp; positivity : 0 ≤ 4*K.r)
  linarith

theorem advance (t : Fin K.P) (e : Record) (m : legal K t e) (i : Input) :
    ∃ q, legal K (tick t) q ∧ ∀ x, around K e x →
      around K q (system K.p K.η i x) := by
  cases i with
  | lo => exact load_plan K le_rfl (by norm_num) e m
  | hi => exact load_plan K (by norm_num) le_rfl e m
  | idle =>
    cases e with
    | high k => exact top_plan K k le_rfl t
    | clock _ _ _ => exact hold_plan K m
    | overflow =>
      refine ⟨.overflow,True.intro,?_⟩
      intro x h
      exact ⟨phi_pos _ _,(glide_small (pos_p K) zero_le_one h.1).trans h.2⟩
  | more =>
    cases e with
    | high k => exact top_plan K k (le_add_of_nonneg_right K.ep) t
    | clock _ _ _ => exact fast_plan K m
    | overflow =>
      refine ⟨.overflow,True.intro,?_⟩
      intro x h
      have z : 0 ≤ 1+K.η := by linarith [K.ep]
      exact ⟨phi_pos _ _,(glide_small (pos_p K) z h.1).trans h.2⟩

theorem realize : ∃ c : RingTest K.P (CardCode K) K.p K.η K.δ,
    twoPost c.toRingMachine := by
  obtain ⟨u,h,j⟩ := restart K (phase K.period 0) zero_lt_one le_rfl
  have r : reserve K 1 1 := by
    unfold reserve allowance
    rw [one_pow]
    exact ⟨zero_lt_one,le_rfl,by linarith [small_unit K,K.rp]⟩
  let C : Chart K.P K.p K.η K.δ Record (CardCode K) :=
    ⟨K.period,u,legal K,around K,centerAt K,encode K,⟨h,j 1 r⟩,
      code_unique K,advance K,all_estimates K⟩
  exact compile_chart C (pos_p K) K.ep

end Marginal
#print axioms Marginal.clock_multiple
#print axioms Marginal.neutral_extra
#print axioms Marginal.front_after
#print axioms Marginal.shift_image
#print axioms Marginal.ride
#print axioms Marginal.hold_plan
#print axioms Marginal.fast_plan
#print axioms Marginal.center_bounds
#print axioms Marginal.load_plan
#print axioms Marginal.top_plan
#print axioms Marginal.advance
#print axioms Marginal.realize
