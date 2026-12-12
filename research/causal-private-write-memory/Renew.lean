import State
noncomputable section
namespace Marginal

def admitSet (K : Kit) (t : Fin K.P) (F : ℝ → Prop) :=
  ∃ u, legal K t u ∧ ∀ x, F x → around K u x

variable (K : Kit) {l : Bool} {s w x y a z : ℝ} {t : Fin K.P}

theorem accept_smaller {F G : ℝ → Prop} (h : admitSet K t F) (g : ∀ x, G x → F x) :
    admitSet K t G := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨u,v,fun x hx => e x (g x hx)⟩

theorem lower_gap (l : Bool) : 0 ≤ K.η - extra K l := by
  cases l
  · exact sub_nonneg.mpr K.beta
  simpa [extra] using K.ep

theorem later_gap (h : gapOK K l a) (ha : 0 < a) (e : a ≤ y) : gapOK K l y :=
  (mul_le_mul_of_nonneg_left (phi_anti (pos_p K) ha e) (lower_gap K l)).trans h

theorem anchor (h : fits K.p K.r s w) (i : s ≤ a) (j : a ≤ s+w)
    (e : tracks (due K l) (phi K.p a) x) : window K l s w x := by
  obtain ⟨x0,xz,z1,g⟩ := e
  exact ⟨x0,xz.trans z1,xz.trans (phi_anti (pos_p K) h.1 i),
    by linarith [phi_anti (pos_p K) (h.1.trans_le i) j]⟩

theorem no_more (t : Fin K.P) (ha : 1 ≤ a) (fresh : K.r^K.p*a ≤ 1)
    (h : K.η*phi K.p a ≤ K.r) :
    admitSet K t (tracks (due K true) (phi K.p a)) := by
  have a0 := zero_lt_one.trans_le ha
  obtain ⟨s,w,f,i,j⟩ := largest (t.val:ℝ) (pos_p K) (period_pos K) K.rp a0
  have c := (mul_le_mul_of_nonneg_left i (pow_nonneg K.rp.le K.p)).trans fresh
  have g : gapOK K true a := by simpa [gapOK,extra] using h
  have ok : Live K t true s w :=
    ⟨period_pos K,f,ha.trans j.le,c,later_gap K g a0 j.le⟩
  exact ⟨.clock true s w,ok,fun _ e => anchor K f.size i j.le e⟩

/-- The switch may change the root width. It uses a new anchor, not an
    unrecorded timestamp or an assumption of nesting between two trees. -/
theorem change_lane (t : Fin K.P) (h : fits K.p K.r s w) (b : 1 ≤ s+w)
    (small : K.r^K.p*s ≤ 1) (old : K.η^K.p ≤ K.r^K.p*s) :
    admitSet K t (window K false s w) := by
  let a := max 1 s
  have i : 1 ≤ a := le_max_left _ _
  have j : s ≤ a := le_max_right _ _
  have a0 := zero_lt_one.trans_le i
  have p0 := pos_p K
  have c : K.r^K.p*a ≤ 1 := by
    rcases le_total 1 s with e|e
    · simpa [a,max_eq_right e] using small
    simpa [a,max_eq_left e] using pow_le_pow_left₀ K.rp.le (unit_lt_one K).le K.p
  have d : K.η*phi K.p a ≤ K.r := by
    apply le_of_pow_le_pow_left₀ p0.ne' K.rp.le
    rw [mul_pow]
    have y := old.trans (mul_le_mul_of_nonneg_left j (pow_nonneg K.rp.le _))
    have m := mul_le_mul_of_nonneg_right y (pow_nonneg (phi_pos K.p a).le K.p)
    rw [mul_assoc,phi_law p0 a0,mul_one] at m
    exact m
  apply accept_smaller K (no_more K t i c d)
  intro x e
  obtain ⟨z,x1,u,v⟩ := e
  obtain ⟨upper,error⟩ := radial_error K h b
  refine ⟨z,in_radius K h.1 x1 u,upper,?_⟩
  change phi K.p a-phi K.p (s+w) ≤ K.r at error
  change phi K.p (s+w)-x ≤ allowance K at v
  change phi K.p a-x ≤ allowance K+K.r
  linarith

theorem refresh (f : Full K.p t.val (cap K l) K.r s w) (b : 1 ≤ s+w)
    (q : 0 < cap K l) (g : gapOK K l (s+w)) :
    admitSet K t (window K l s w) := by
  rcases le_total 1 (K.r^K.p*s) with big|small
  · refine ⟨.overflow,True.intro,?_⟩
    intro x e
    have d := overflow (pos_p K) K.rp f.size.1 (phi_law (pos_p K) f.size.1) big
    exact ⟨e.1,e.2.2.1.trans d⟩
  rcases le_total (K.r^K.p*s) (lengthCap K l) with young|old
  · exact ⟨.clock l s w,show Live K t l s w from ⟨q,f,b,young,g⟩,fun _ e => e⟩
  cases l with
  | false => exact change_lane K t f.size b small old
  | true => exact ⟨.clock true s w,show Live K t true s w from ⟨q,f,b,small,g⟩,fun _ e => e⟩

theorem start_lane (t : Fin K.P) (l : Bool) (h : 0 < cap K l)
    (hz : 0 < z) (u : z ≤ 1) (guard : (K.η-extra K l)*z ≤ K.r) :
    admitSet K t (tracks (allowance K) z) := by
  have a0 := inv_pos K.p hz
  have a1 := inv_cap K.p hz u
  have eq := phi_inv (pos_p K) hz
  obtain ⟨s,w,f,i,j⟩ := largest (t.val:ℝ) (pos_p K) h K.rp a0
  have g : gapOK K l (invAge K.p z) := by unfold gapOK; rwa [eq]
  apply accept_smaller K (refresh K (t:=t) f (a1.trans j.le) h (later_gap K g a0 j.le))
  intro x e
  apply anchor K f.size i j.le
  rw [eq]
  obtain ⟨x0,xz,q,v⟩ := e
  refine ⟨x0,xz,q,v.trans ?_⟩
  cases l
  · exact le_rfl
  exact le_add_of_nonneg_right K.rp.le

/-- Applies to the exact computed anchor z. In the high regime the extra
    margin 4*r*z^p pays for rounding without any side register. -/
def reserve (K : Kit) (z x : ℝ) :=
  0 < x ∧ x ≤ z ∧ z-x + 4*K.r*z^K.p ≤ allowance K

theorem restart (t : Fin K.P) (hz : 0 < z) (u : z ≤ 1) :
    admitSet K t (reserve K z) := by
  rcases lt_or_ge K.r ((K.η-K.β)*z) with early|late
  · obtain ⟨k,a,b,c,d⟩ := gridpoint_exists K hz u early
    refine ⟨.high k,a,?_⟩
    intro x e
    obtain ⟨x0,xi,r⟩ := e
    exact ⟨x0,xi.trans b,c,by linarith⟩
  have plan : admitSet K t (tracks (allowance K) z) := by
    rcases eq_or_lt_of_le K.ep with e|e
    · exact start_lane K t true (period_pos K) hz u
        (by simp [extra,← e,K.rp.le])
    exact start_lane K t false (beta_pos K e) hz u late
  apply accept_smaller K plan
  intro x e
  obtain ⟨x0,xi,r⟩ := e
  exact ⟨x0,xi,u,le_trans (le_add_of_nonneg_right (by have h := K.rp; positivity)) r⟩

end Marginal
#print axioms Marginal.accept_smaller
#print axioms Marginal.lower_gap
#print axioms Marginal.later_gap
#print axioms Marginal.anchor
#print axioms Marginal.no_more
#print axioms Marginal.change_lane
#print axioms Marginal.refresh
#print axioms Marginal.start_lane
#print axioms Marginal.restart
