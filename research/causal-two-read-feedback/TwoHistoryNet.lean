import TwoFrames

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section HistoryNet

/-- Every occurrence of `a::w` means the symbol `a` arrived after the history `w`. -/
structure Writer (I M : Type) where
  start : M
  move : M → I → M

variable {I M K L : Type}

def Writer.atWord (P : Writer I M) : List I → M
  | [] => P.start
  | a::w => P.move (P.atWord w) a

def writes (online : Bool) (f : List I → M) :=
  online=true → ∃ P : Writer I M,P.atWord=f

def achieves (online : Bool) (W : List I → Frame) (C : ℝ) (D : SDevice M K L) :=
  ∃ f : List I → M, writes online f ∧
    ∀ w,frameGap (W w) (testRow D (f w))≤C

def sameTests (online : Bool) (W : List I → Frame) (δ : ℝ) (x y : List I) :=
  ∀ s : List I, online=true ∨ s=[] →
    dist (front (W (s++x))) (front (W (s++y)))≤δ

def earlyNet (M : Type) (online : Bool) (W : List I → Frame) (δ : ℝ) :=
  ∃ rep : M → List I, ∀ w,∃ m,sameTests online W δ w (rep m)

def innerNet {X Y : Type} [PseudoMetricSpace Y] (K : Type) (f : X → Y) (δ : ℝ) :=
  ∃ rep : K → X, ∀ x,∃ j, dist (f x) (f (rep j))≤δ

def middleImage (W : List I → Frame) (x : List I × Bool) := focus (W x.1) x.2
def finalImage (W : List I → Frame) (x : (List I × Bool) × Bool) :=
  projectionAt (middleImage W x.1) x.2

theorem write_next (P : Writer I M) {x y : List I} (h : P.atWord x=P.atWord y)
    (s : List I) : P.atWord (s++x)=P.atWord (s++y) := by
  induction s with
  | nil => exact h
  | cons a s ih => exact congrArg (fun m => P.move m a) ih

theorem fresh_rep {X : Type} [Nonempty X] (f : X → M) :
    ∃ g : M → X,∀ x,f (g (f x))=f x := by
  classical
  let g (m : M) := if h : ∃ x,f x=m then Classical.choose h else Classical.arbitrary X
  refine ⟨g,fun x => ?_⟩
  have hx : ∃ y,f y=f x := ⟨x,rfl⟩
  rw [show g (f x)=Classical.choose hx from dite_eq_left hx]
  exact Classical.choose_spec hx

theorem internal_net {X Y : Type} [Nonempty X] [PseudoMetricSpace Y]
    {f : X → Y} {δ : ℝ} (route : X → K) (c : K → Y)
    (h : ∀ x,dist (f x) (c (route x))≤δ) : innerNet K f (2*δ) := by
  obtain ⟨g,hg⟩ := fresh_rep route
  refine ⟨g,fun x => ⟨route x,?_⟩⟩
  have he := h (g (route x))
  rw [hg,dist_comm] at he
  exact (dist_triangle _ _ _).trans ((add_le_add (h x) he).trans_eq (two_mul _).symm)

theorem written_tests {online : Bool} {W : List I → Frame} {δ : ℝ}
    {f : List I → M} (hf : writes online f) (c : M → V9)
    (h : ∀ w,dist (front (W w)) (c (f w))≤δ) {x y : List I} (he : f x=f y) :
    sameTests online W (2*δ) x y := by
  intro s hs
  have hw : f (s++x)=f (s++y) := by
    rcases hs with ho|rfl
    · obtain ⟨P,rfl⟩ := hf ho
      exact write_next _ he _
    exact he
  have hi := h (s++x)
  rw [hw] at hi
  have hj := h (s++y)
  rw [dist_comm] at hj
  exact (dist_triangle _ _ _).trans ((add_le_add hi hj).trans_eq (two_mul _).symm)

theorem written_net {online : Bool} {W : List I → Frame} {δ : ℝ}
    {f : List I → M} (hf : writes online f) (c : M → V9)
    (h : ∀ w,dist (front (W w)) (c (f w))≤δ) : earlyNet M online W (2*δ) := by
  obtain ⟨g,hg⟩ := fresh_rep f
  exact ⟨g,fun w => ⟨f w,written_tests hf c h (hg w).symm⟩⟩

end HistoryNet

section ThreeNecessary

variable {I M K L : Type} {W : List I → Frame} {κ δ : ℝ}
    {D : SDevice M K L} {online : Bool}

def pointTap (D : SDevice M K L) (j : K) := tap (D.next j) (reported D j)

def routeNow (D : SDevice M K L) (W : List I → Frame) (f : List I → M)
    (x : List I × Bool) :=
  D.write (f x.1) (chooseZ (W x.1) (testRow D (f x.1)) x.2)

def decodeNow (D : SDevice M K L) (W : List I → Frame) (f : List I → M)
    (x : (List I × Bool) × Bool) :=
  D.save (routeNow D W f x.1) (chooseY (reported D (routeNow D W f x.1)) x.2)

theorem three_necessary (hκ : 0≤κ) (hl : κ<1) (hw : ∀ x,dominates (W x) κ) (hδ : 0≤δ)
    (h : achieves online W ((1-κ)*δ^2) D) :
    earlyNet M online W (2*δ) ∧ innerNet K (middleImage W) (4*δ) ∧
    innerNet L (finalImage W) (6*δ) := by
  obtain ⟨f,hf,hh⟩ := h
  have he (w) := budget_fee hκ hl (hw w) (hh w)
  refine ⟨written_net hf (fun m => devicePoint (testRow D m)) (fun w => early_radius hδ (he w)),
    ?_,?_⟩
  · rw [show 4*δ=2*(2*δ) by ring]
    apply internal_net (routeNow D W f) (pointTap D)
    intro x
    exact middle_radius hδ (he x.1) x.2
  rw [show 6*δ=2*(3*δ) by ring]
  apply internal_net (decodeNow D W f) (fun l => asAnswer (D.answer l))
  intro x
  exact final_radius hδ (he x.1.1) x.1.2 x.2

end ThreeNecessary

section ComposeTables

theorem transfer_dist {Y : Type} [PseudoMetricSpace Y] {p q r : Y} {a b t : ℝ}
    (hb : 0≤b) (ht : 0≤t) (h : dist p q≤a) (hu : dist r q^2+t≤b^2) :
    dist r p^2+t≤(a+b)^2 := by
  have he := dist_triangle r q p
  rw [dist_comm q p] at he
  have hr : dist r q≤b := (sq_le_sq₀ dist_nonneg hb).mp
    ((le_add_of_nonneg_right ht).trans hu)
  have ha : 0≤a := dist_nonneg.trans h
  have hd := pow_le_pow_left₀ dist_nonneg (he.trans (add_le_add_right h _)) 2
  linarith only [hd,hu,mul_le_mul_of_nonneg_left hr ha]

theorem committed_fee {W : Frame} {T : Test} {c : Bool → V3} {a b : ℝ}
    (hb : 0≤b) (hv : T.a=W.v) (hf : ∀ z,T.b z=face (c z))
    (hk : ∀ z,dist (focus W z) (c z)≤a)
    (hl : ∀ z y,dist (projectionAt (c z) y) (asAnswer (T.output z y))≤b) :
    mismatchFee W T≤(a+b)^2 := by
  rw [fee_average]
  apply fair_le
  intro z
  rw [load,miss_at hv]
  apply transfer_dist hb (surplus_nonneg _) (hk z)
  rw [fired,hf,tap_isometry]
  exact fair_le fun y => pow_le_pow_left₀ dist_nonneg
    (by rw [dist_comm];exact hl z y) 2

theorem transferred_fee {W U : Frame} {T : Test} {a b : ℝ}
    (hb : 0≤b) (ha : dist (front W) (front U)≤a) (h : mismatchFee U T≤b^2) :
    mismatchFee W T≤(a+b)^2 :=
  transfer_dist hb (spill_nonneg T) ha h

variable {I M K L : Type} {W : List I → Frame} {online : Bool} {a b c κ : ℝ}

def lookup (W : List I → Frame) (rep : M → List I) (item : K → List I × Bool)
    (result : L → (List I × Bool) × Bool)
    (capture : List I × Bool → K) (finish : (List I × Bool) × Bool → L) : SDevice M K L where
  first m := (W (rep m)).v
  write m z := capture (rep m,z)
  next j := face (middleImage W (item j))
  save j y := finish (item j,y)
  answer l := emit (middleImage W (result l).1) (result l).2

def representable (M : Type) (online : Bool) (W : List I → Frame) (δ : ℝ) :=
  ∃ (rep : M → List I) (f : List I → M),writes online f ∧
    ∀ w,dist (front (W w)) (front (W (rep (f w))))≤δ

theorem compose_tables (hκ : 0≤κ) (hw : ∀ x,dominates (W x) κ) (hb : 0≤b) (hc : 0≤c)
    (hm : representable M online W a)
    (hk : innerNet K (middleImage W) b) (hl : innerNet L (finalImage W) c) :
    ∃ D : SDevice M K L,achieves online W ((1+κ)*(a+(b+c))^2) D := by
  obtain ⟨rep,f,hf,hr⟩ := hm
  obtain ⟨item,hi⟩ := hk
  obtain ⟨result,hj⟩ := hl
  choose capture ht using hi
  choose finish hu using hj
  let D := lookup W rep item result capture finish
  refine ⟨D,f,hf,?_⟩
  intro w
  refine (two_sided hκ (hw w) _).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine transferred_fee (add_nonneg hb hc) (hr w) ?_
  apply committed_fee (c:=fun z => middleImage W (item (capture (rep (f w),z)))) hc
    rfl (fun _ => rfl)
  · exact fun z => ht (rep (f w),z)
  exact fun z y => hu (item (capture (rep (f w),z)),y)

theorem terminal_rep (hm : earlyNet M false W a) : representable M false W a := by
  obtain ⟨rep,hp⟩ := hm
  choose f hf using hp
  refine ⟨rep,f,fun h => (Bool.false_ne_true h).elim,fun w => ?_⟩
  exact hf w [] (Or.inr rfl)

end ComposeTables

section ShortTests

variable {I M : Type} {W : List I → Frame} {q δ η : ℝ} {H : ℕ} {x y z : List I}

def shortClose (W : List I → Frame) (H : ℕ) (δ : ℝ) (x y : List I) :=
  ∀ s : List I, s.length≤H →
    dist (front (W (s++x))) (front (W (s++y)))≤δ

def recent (W : List I → Frame) (H : ℕ) (q δ : ℝ) (x y : List I) :=
  ∀ s : List I,s.length≤H →
    dist (front (W (s++x))) (front (W (s++y)))≤q^s.length*δ

/-- A finite family of suffix types dominates the next suffix length.
This is an inequality on the experiment, without any controller quantifier. -/
def shortRule (W : List I → Frame) (H : ℕ) (q : ℝ) :=
  ∀ x y δ,0≤δ → shortClose W H δ x y → ∀ s : List I,s.length=H+1 →
    dist (front (W (s++x))) (front (W (s++y)))≤q^(H+1)*δ

def shortNet (M : Type) (W : List I → Frame) (H : ℕ) (δ : ℝ) :=
  ∃ rep : M → List I,∀ w,∃ m,shortClose W H δ w (rep m)

theorem short_needed (h : earlyNet M true W δ) (H : ℕ) : shortNet M W H δ := by
  obtain ⟨rep,hr⟩ := h
  refine ⟨rep,fun w => ?_⟩
  obtain ⟨m,hm⟩ := hr w
  exact ⟨m,fun s _ => hm s (Or.inl rfl)⟩

theorem short_recent (hq : 0≤q) (hu : q≤1) (hδ : 0≤δ)
    (h : shortClose W H (q^H*δ) x y) : recent W H q δ x y := by
  intro s hs
  exact (h s hs).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hu hs) hδ)

theorem recent_short (hq : 0≤q) (hu : q≤1) (hδ : 0≤δ)
    (h : recent W H q δ x y) : shortClose W H δ x y := by
  intro s hs
  exact (h s hs).trans (mul_le_of_le_one_left hδ (pow_le_one₀ hq hu))

theorem recent_same (h : recent W H q δ x y) : dist (front (W x)) (front (W y))≤δ := by
  simpa using h [] (Nat.zero_le _)

theorem recent_add (h : recent W H q δ x y) (h' : recent W H q η y z) :
    recent W H q (δ+η) x z := by
  intro s hs
  rw [mul_add]
  exact (dist_triangle _ _ _).trans (add_le_add (h s hs) (h' s hs))

theorem recent_next (hq : 0≤q) (hu : q≤1) (hδ : 0≤δ) (hc : shortRule W H q)
    (h : recent W H q δ x y) (a : I) : recent W H q (q*δ) (a::x) (a::y) := by
  intro s hs
  have hh : dist (front (W ((s++[a])++x))) (front (W ((s++[a])++y)))≤q^(s++[a]).length*δ := by
    by_cases ht : (s++[a]).length≤H
    · exact h _ ht
    have he : (s++[a]).length=H+1 := by
      simp only [List.length_append,List.length_singleton] at ht ⊢
      omega
    rw [he]
    exact hc _ _ _ hδ (recent_short hq hu hδ h) _ he
  simpa [pow_succ,mul_assoc] using hh

theorem recent_all (hq : 0≤q) (hu : q≤1) (hδ : 0≤δ) (hc : shortRule W H q)
    (h : recent W H q δ x y) (s : List I) :
    recent W H q (q^s.length*δ) (s++x) (s++y) := by
  induction s with
  | nil => simpa using h
  | cons a s ih =>
    simpa only [List.length_cons,List.cons_append,pow_succ',mul_assoc] using
      recent_next hq hu (by positivity) hc ih a

theorem short_exact (hq : 0≤q) (hu : q≤1) (hδ : 0≤δ) (hc : shortRule W H q)
    (h : shortClose W H (q^H*δ) x y) : sameTests true W δ x y := by
  intro s _
  have he := recent_same (recent_all hq hu hδ hc (short_recent hq hu hδ h) s)
  exact he.trans (mul_le_of_le_one_left hδ (pow_le_one₀ hq hu))

end ShortTests

section Represent

variable {I M K L : Type} {W : List I → Frame} {q δ κ a b c : ℝ} {H : ℕ}

def compileWriter (rep : M → List I) (select : List I → M) : Writer I M where
  start := select []
  move m a := select (a::rep m)

theorem writer_keeps (hq : 0≤q) (hu : q≤1) (hδ : 0≤δ) (hc : shortRule W H q)
    {rep : M → List I} {select : List I → M}
    (h : ∀ x, recent W H q ((1-q)*δ) x (rep (select x))) (w : List I) :
    recent W H q δ w (rep ((compileWriter rep select).atWord w)) := by
  induction w with
  | nil =>
    intro s hs
    have he : (1-q)*δ≤δ := mul_le_of_le_one_left hδ (by linarith only [hq])
    exact (h [] s hs).trans (mul_le_mul_of_nonneg_left he (pow_nonneg hq _))
  | cons a w ih =>
    have hi := recent_next hq hu hδ hc ih a
    have hj := recent_add hi (h _)
    rw [show q*δ+(1-q)*δ=δ by ring] at hj
    exact hj

theorem online_rep (hq : 0≤q) (hu : q≤1) (hδ : 0≤δ) (hc : shortRule W H q)
    (h : shortNet M W H (q^H*((1-q)*δ))) : representable M true W δ := by
  obtain ⟨rep,hr⟩ := h
  choose select hs using hr
  have hi (w : List I) := short_recent hq hu (mul_nonneg (sub_nonneg.mpr hu) hδ) (hs w)
  exact ⟨rep,(compileWriter rep select).atWord,fun _ => ⟨_,rfl⟩,
    fun w => recent_same (writer_keeps hq hu hδ hc hi w)⟩

theorem three_online (hκ : 0≤κ) (hw : ∀ x,dominates (W x) κ) (hq : 0≤q) (hu : q≤1)
    (hW : shortRule W H q) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hm : shortNet M W H (q^H*((1-q)*a)))
    (hk : innerNet K (middleImage W) b) (hl : innerNet L (finalImage W) c) :
    ∃ D : SDevice M K L,achieves true W ((1+κ)*(a+(b+c))^2) D :=
  compose_tables hκ hw hb hc (online_rep hq hu ha hW hm) hk hl

theorem three_terminal (hκ : 0≤κ) (hw : ∀ x,dominates (W x) κ) (hb : 0≤b) (hc : 0≤c)
    (hm : earlyNet M false W a)
    (hk : innerNet K (middleImage W) b) (hl : innerNet L (finalImage W) c) :
    ∃ D : SDevice M K L,achieves false W ((1+κ)*(a+(b+c))^2) D :=
  compose_tables hκ hw hb hc (terminal_rep hm) hk hl

theorem three_zero (hκ : 0≤κ) (hl : κ<1) (hw : ∀ x,dominates (W x) κ)
    (hq : 0≤q) (hu : q≤1) (hW : shortRule W H q) :
    (∃ D : SDevice M K L,achieves true W 0 D) ↔
    shortNet M W H 0 ∧ innerNet K (middleImage W) 0 ∧ innerNet L (finalImage W) 0 := by
  constructor
  · rintro ⟨D,h⟩
    have hr := three_necessary (D:=D) hκ hl hw (le_refl (0:ℝ))
      (by simpa using h : achieves true W ((1-κ)*0^2) D)
    simp only [mul_zero] at hr
    exact ⟨short_needed hr.1 H,hr.2⟩
  rintro ⟨hm,hk,hf⟩
  simpa using three_online hκ hw hq hu hW (le_refl (0:ℝ)) (le_refl _) (le_refl _)
    (M:=M) (by simpa using hm) hk hf

end Represent

section StateEquality

variable {I M K L : Type} {W : List I → Frame} {κ : ℝ}

theorem same_zero {x y : List I} :
    sameTests true W 0 x y ↔ ∀ s : List I,front (W (s++x))=front (W (s++y)) := by
  constructor
  · exact fun h s => dist_eq_zero.mp (le_antisymm (h s (Or.inl rfl)) dist_nonneg)
  intro h s _
  exact (dist_eq_zero.mpr (h s)).le

theorem exact_rep (h : earlyNet M true W 0) : representable M true W 0 := by
  obtain ⟨rep,hr⟩ := h
  choose f hf using hr
  have he (w s : List I) :
      front (W (s++w))=front (W (s++rep ((compileWriter rep f).atWord w))) := by
    induction w generalizing s with
    | nil => exact same_zero.mp (hf []) s
    | cons a w ih =>
      rw [List.append_cons,ih,List.append_assoc,List.singleton_append]
      exact same_zero.mp (hf _) s
  exact ⟨rep,(compileWriter rep f).atWord,fun _ => ⟨_,rfl⟩,fun w =>
    (dist_eq_zero.mpr (he w [])).le⟩

theorem exact_three_cuts (hκ : 0≤κ) (hl : κ<1) (hw : ∀ x,dominates (W x) κ) (online : Bool) :
    (∃ D : SDevice M K L,achieves online W 0 D) ↔
    earlyNet M online W 0 ∧ innerNet K (middleImage W) 0 ∧
      innerNet L (finalImage W) 0 := by
  constructor
  · rintro ⟨D,h⟩
    simpa using three_necessary hκ hl hw (le_refl (0:ℝ))
      (by simpa using h : achieves online W ((1-κ)*0^2) D)
  rintro ⟨hm,hk,hf⟩
  have he : representable M online W 0 := by
    cases online
    · exact terminal_rep hm
    exact exact_rep hm
  simpa using compose_tables hκ hw (le_refl _) (le_refl _) he hk hf

end StateEquality

end Feedback

#print axioms Feedback.write_next
#print axioms Feedback.fresh_rep
#print axioms Feedback.internal_net
#print axioms Feedback.written_tests
#print axioms Feedback.written_net
#print axioms Feedback.three_necessary
#print axioms Feedback.transfer_dist
#print axioms Feedback.committed_fee
#print axioms Feedback.transferred_fee
#print axioms Feedback.compose_tables
#print axioms Feedback.terminal_rep
#print axioms Feedback.short_needed
#print axioms Feedback.short_recent
#print axioms Feedback.recent_short
#print axioms Feedback.recent_same
#print axioms Feedback.recent_add
#print axioms Feedback.recent_next
#print axioms Feedback.recent_all
#print axioms Feedback.short_exact
#print axioms Feedback.writer_keeps
#print axioms Feedback.online_rep
#print axioms Feedback.three_online
#print axioms Feedback.three_terminal
#print axioms Feedback.three_zero
#print axioms Feedback.same_zero
#print axioms Feedback.exact_rep
#print axioms Feedback.exact_three_cuts
