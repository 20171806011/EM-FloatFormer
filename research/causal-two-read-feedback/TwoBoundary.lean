import TwoGridBill

open scoped InnerProductSpace Topology
open Real Filter
noncomputable section
namespace Feedback

section EdgeLag

def edgeFree (x : ℝ) (i J : ℕ) :=
  pix J<stripDigit x i ∧ pix J<1-stripDigit x i

open Classical in
def edgeLag (x : ℝ) (i : ℕ) : ℕ :=
  if h : ∃ J, edgeFree x i J then Nat.find h else 0

def cleanLag (x : ℝ) (i : ℕ) := max (recordLag x i) (edgeLag x i)

variable {x : ℝ} {k i J : ℕ}

theorem edge_depth (hx : ¬∃ u : ℚ, (u:ℝ)=x) (i : ℕ) :
    ∃ J, edgeFree x i J := by
  have ht : 0<stripDigit x i := by
    refine lt_of_le_of_ne (digit_bounds x i).1 ?_
    intro he
    apply hx
    apply same_tail_rational (Nat.lt_succ_self i)
    rw [←strip_twice,←he]
    norm_num [twice]
  obtain ⟨J,hJ⟩ := pick_depth (lt_min ht (sub_pos.mpr (digit_bounds x i).2))
  exact ⟨J,lt_min_iff.mp hJ⟩

theorem edge_le (he : edgeFree x i J) : edgeLag x i≤J := by
  classical
  rw [edgeLag,dite_eq_left (show ∃ l,edgeFree x i l from ⟨J,he⟩)]
  exact Nat.find_min' _ he

theorem edge_free (hx : ¬∃ u : ℚ, (u:ℝ)=x) (i : ℕ) :
    edgeFree x i (cleanLag x i) := by
  classical
  have hh : edgeFree x i (edgeLag x i) := by
    rw [edgeLag,dite_eq_left (edge_depth hx i)]
    exact Nat.find_spec _
  have hu := pix_le (le_max_right (recordLag x i) (edgeLag x i))
  exact ⟨hu.trans_lt hh.1,hu.trans_lt hh.2⟩

theorem shift_far (hx : ¬∃ u : ℚ, (u:ℝ)=x) (hk : k< i) (m : ℤ) :
    pix (recordLag x i)< |stripDigit x i-stripDigit x k-m| := by
  have h := record_far hx hk (⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^k*x⌋+m)
  push_cast at h
  unfold stripDigit
  rw [show (2:ℝ)^i*x-⌊(2:ℝ)^i*x⌋-(2^k*x-⌊(2:ℝ)^k*x⌋)-m =
    2^i*x-2^k*x-(⌊(2:ℝ)^i*x⌋-⌊(2:ℝ)^k*x⌋+m:ℝ) by ring]
  exact h

theorem clean_far (hx : ¬∃ u : ℚ, (u:ℝ)=x) (hk : k< i) :
    pix (cleanLag x i)< |stripDigit x i-stripDigit x k| := by
  apply lt_of_le_of_lt (pix_le (le_max_left _ _))
  simpa using shift_far hx hk 0

end EdgeLag

section PreviousEdge

variable {x : ℝ} {k i J : ℕ}

theorem edge_repeat (hx : ¬∃ u : ℚ, (u:ℝ)=x) (hk : k< i)
    (he : recordLag x i+1<edgeLag x i) :
    edgeLag x k≤recordLag x i+1 := by
  let J := recordLag x i+1
  have hn : ¬edgeFree x i J := fun h => he.not_ge (edge_le h)
  have ha := digit_bounds x i
  have hb := digit_bounds x k
  have hc : 2*pix J=pix (recordLag x i) := by
    unfold J pix
    rw [pow_succ]
    ring
  apply edge_le
  by_contra hu
  unfold edgeFree at hn hu
  push Not at hn hu
  have hi : stripDigit x i≤pix J ∨ 1-stripDigit x i≤pix J := by
    exact or_iff_not_imp_left.mpr fun h => hn (lt_of_not_ge h)
  have hj : stripDigit x k≤pix J ∨ 1-stripDigit x k≤pix J := by
    exact or_iff_not_imp_left.mpr fun h => hu (lt_of_not_ge h)
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · apply (shift_far hx hk 0).not_ge
    rw [Int.cast_zero,sub_zero,abs_le]
    constructor <;> linarith
  · apply (shift_far hx hk (-1)).not_ge
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · apply (shift_far hx hk 1).not_ge
    push_cast
    rw [abs_le]
    constructor <;> linarith
  apply (shift_far hx hk 0).not_ge
  rw [Int.cast_zero,sub_zero,abs_le]
  constructor <;> linarith

end PreviousEdge

section EdgeBill

def edgePeak (x : ℝ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (edgePeak x N i) (min N (edgeLag x i))

variable {x : ℝ} {N j K : ℕ}

theorem peak_bound (x : ℝ) (N j : ℕ) : edgePeak x N j≤N := by
  induction j with
  | zero => simp [edgePeak]
  | succ j ih => rw [edgePeak];omega

theorem peak_prefix (h : ∀ k<j, edgeLag x k≤K) (N : ℕ) : edgePeak x N j≤K := by
  induction j with
  | zero => simp [edgePeak]
  | succ j ih =>
    rw [edgePeak]
    have ht := h j (by omega)
    have hu := ih (fun k hk => h k (by omega))
    omega

theorem boundary_step (hx : ¬∃ u : ℚ, (u:ℝ)=x) (N j : ℕ) :
    (N-j-recordLag x j)+edgePeak x N j≤
      (N-j-cleanLag x j)+1+edgePeak x N (j+1) := by
  rw [edgePeak,cleanLag]
  by_cases h : recordLag x j+1<edgeLag x j
  · have ht := peak_prefix (fun k hk => edge_repeat hx hk h) N
    omega
  omega

theorem boundary_bill (hx : ¬∃ u : ℚ, (u:ℝ)=x) (N : ℕ) :
    recordSum (recordLag x) N ≤ recordSum (cleanLag x) N+2*N := by
  have h : ∀ j, (∑ k ∈ Finset.range j,(N-k-recordLag x k))≤
      (∑ k ∈ Finset.range j,(N-k-cleanLag x k))+j+edgePeak x N j := by
    intro j
    induction j with
    | zero => simp [edgePeak]
    | succ j ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have hu := boundary_step hx N j
      omega
  unfold recordSum
  have hh := h N
  have hu := peak_bound x N N
  omega

end EdgeBill

section RingOrbit

variable {x y R A h h' : ℝ} {N i : ℕ} {E : Finset ℝ}

theorem closed_strip (he : ClosedCuts E) (hy : y∈E) (i : ℕ) :
    stripDigit y i∈E := by
  induction i with
  | zero =>
    obtain ⟨hl,hu⟩ := he.2.2.1 _ hy
    rcases hu.eq_or_lt with rfl|hr
    · simpa [stripDigit] using he.1
    rwa [digit_zero hl hr]
  | succ i ih =>
    obtain ⟨k,hk⟩ := digit_hop y i
    have hu := digit_bounds y (i+1)
    rcases hu.1.eq_or_lt with hh|hh
    · rw [←hh];exact he.1
    have hg : 2*stripDigit y i-k=stripDigit y (i+1) := by linarith
    exact hg ▸ he.2.2.2 _ ih k (by rwa [hg]) (by rw [hg];exact hu.2)

theorem digit_exact {z : ℝ} (k : ℤ) (he : 2^i*y=z+k) (hz : z∈Set.Ioo (0:ℝ) 1) :
    stripDigit y i=z := by
  rw [stripDigit,he,Int.floor_add_intCast,Int.floor_eq_zero_iff.mpr ⟨hz.1.le,hz.2⟩]
  push_cast
  ring

theorem ring_orbit (he : ClosedCuts E) (hf : RingHits E x R (A*pix N) h)
    (hR : 1≤R) (hi : i≤N) (hh : h'≤h) (hl : h'≤stripDigit x i) (hr : h'≤1-stripDigit x i) :
    RingHits E (stripDigit x i) R (A*pix (N-i)) h' := by
  intro s u v hu hw hv hk
  have hp := pix_pos i
  have hv' : 0<v := (mul_pos (zero_lt_one.trans_le hR) hu).trans hk
  have h₁ : A*pix N≤u*pix i := by
    rw [show pix N=pix (N-i)*pix i by rw [←zoom_add,Nat.sub_add_cancel hi],←mul_assoc]
    exact mul_le_mul_of_nonneg_right hw hp.le
  have h₂ := (mul_le_of_le_one_right hv'.le (pix_zero i)).trans (hv.trans hh)
  obtain ⟨w,hw',hz⟩ := hf s _ _ (mul_pos hu hp) h₁ h₂ (by
    rw [←mul_assoc];exact mul_lt_mul_of_pos_right hk hp)
  have hw₀ : u<w/pix i := (lt_div_iff₀ hp).mpr hw'.1
  have hw₁ : w/pix i<v := (div_lt_iff₀ hp).mpr hw'.2
  have hj := rad_inside hl hr (hu.trans hw₀) (hw₁.trans_le hv) s
  refine ⟨w/pix i,⟨hw₀,hw₁⟩,?_⟩
  have ht : 2^i*radPt x s w=radPt (stripDigit x i) s (w/pix i)+⌊(2:ℝ)^i*x⌋ := by
    unfold radPt stripDigit pix
    rw [div_div_eq_mul_div,div_one]
    ring
  rw [←digit_exact _ ht hj]
  exact closed_strip he hz i

end RingOrbit

section AnnulusPack

def insideBand (p : ℝ × ℝ) (t : ℝ) := p.1<t ∧ t<p.2

def radialBand (x : ℝ) (s : Bool) (u v : ℝ) : ℝ × ℝ :=
  if s then (x+u,x+v) else (x-v,x-u)

def wideAt (R x : ℝ) (p : ℝ × ℝ) :=
  ∀ t, insideBand p t → (R-1)*|t-x|≤R*(p.2-p.1)

structure PaidPack (E : Finset ℝ) (P : Finset (ℝ × ℝ)) : Prop where
  pays : ∀ p∈P, ∃ t∈E, insideBand p t
  free : ∀ p∈P, ∀ d∈P, ∀ t, insideBand p t → insideBand d t → p=d

variable {E : Finset ℝ} {P T : Finset (ℝ × ℝ)} {p : ℝ × ℝ}
  {R x u v t : ℝ} {s : Bool}

theorem radial_in (h : t∈Set.Ioo u v) (x : ℝ) (s : Bool) :
    insideBand (radialBand x s u v) (radPt x s t) := by
  cases s <;> simp [insideBand,radialBand,radPt,sg] <;> constructor <;> linarith [h.1,h.2]

theorem radial_range (hu : 0<u) (h : insideBand (radialBand x s u v) t) :
    |t-x|∈Set.Ioo u v ∧ (s=true ↔ x<t) := by
  cases s
  · simp [insideBand,radialBand] at h
    rw [abs_of_neg (by linarith : t-x<0)]
    simp
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  simp [insideBand,radialBand] at h
  rw [abs_of_pos (by linarith : 0<t-x)]
  simp
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem radial_wide (hR : 1<R) (hu : 0<u) (hv : R*u<v) (x : ℝ) (s : Bool) :
    wideAt R x (radialBand x s u v) := by
  intro t ht
  have hh := (radial_range hu ht).1.2
  have hw : (radialBand x s u v).2-(radialBand x s u v).1=v-u := by
    cases s <;> simp [radialBand]
  rw [hw]
  linarith only [hv,mul_lt_mul_of_pos_left hh (sub_pos.mpr hR)]

theorem paid_size (h : PaidPack E P) : P.card≤E.card := by
  choose! f hf hg using h.pays
  exact Finset.card_le_card_of_injOn f (fun _ hp => hf _ hp) (fun p hp d hd he =>
    h.free p hp d hd (f p) (hg p hp) (by rw [he];exact hg d hd))

theorem paid_subset (h : PaidPack E P) (ht : T⊆P) : PaidPack E T :=
  ⟨fun p hp => h.pays p (ht hp), fun p hp d hd => h.free p (ht hp) d (ht hd)⟩

end AnnulusPack

section PackUnion

variable {E : Finset ℝ} {P T : Finset (ℝ × ℝ)}

theorem paid_outside (h : PaidPack E P) (x : ℝ) :
    ∃ U⊆P, P.card≤U.card+1 ∧ ∀ p ∈ U, ¬insideBand p x := by
  classical
  let C := fun p => insideBand p x
  have hc : (P.filter C).card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp d hd
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
    exact h.free p hp d hd x hp' hd'
  have hh := Finset.card_filter_add_card_filter_not (s:=P) C
  refine ⟨P.filter (fun p => ¬C p),Finset.filter_subset _ _,by omega,?_⟩
  exact fun _ hp => (Finset.mem_filter.mp hp).2

theorem paid_union (h : PaidPack E P) (g : PaidPack E T)
    (hh : ∀ p∈P, ∀ d∈T, ∀ x, insideBand p x → insideBand d x → False) :
    PaidPack E (P∪T) ∧ (P∪T).card=P.card+T.card := by
  constructor
  · refine ⟨fun p hp => (Finset.mem_union.mp hp).elim (h.pays p) (g.pays p),?_⟩
    intro p hp d hd x hu hv
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hd with hd|hd
    · exact h.free p hp d hd x hu hv
    · exact (hh _ hp _ hd x hu hv).elim
    · exact (hh _ hd _ hp x hv hu).elim
    exact g.free p hp d hd x hu hv
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro p hp hd
  obtain ⟨x,_,hu⟩ := h.pays p hp
  exact hh _ hp _ hd x hu hu

end PackUnion

section PackGrow

variable {R x y d r t : ℝ} {p : ℝ × ℝ} {E : Finset ℝ} {P T : Finset (ℝ × ℝ)}

theorem wide_clears (hR : 1<R) (hr : 0<r)
    (hs : 4*R*r<(R-1)*d) (hd : d< |x-y|) (hw : wideAt R y p)
    (hl : ¬insideBand p (x-r)) (hu : ¬insideBand p (x+r))
    (ht : |t-x|<r) (hp : insideBand p t) : False := by
  have hf : p.2-p.1≤2*r := by
    rw [abs_lt] at ht
    have hh : x-r≤p.1 := le_of_not_gt fun he => hl ⟨he,by linarith [hp.2]⟩
    have hg : p.2≤x+r := le_of_not_gt fun he => hu ⟨by linarith [hp.1],he⟩
    linarith only [hh,hg]
  have hd' : d<r+|t-y| := by
    have hh := abs_sub_le x t y
    rw [abs_sub_comm x t] at hh
    linarith only [hh,hd,ht]
  have hR' := zero_lt_one.trans hR
  linarith only [hw t hp,mul_le_mul_of_nonneg_left hf hR'.le,hs,
    mul_lt_mul_of_pos_left hd' (sub_pos.mpr hR),mul_pos hR' hr,hr]

theorem pack_grow (hR : 1<R) (hr : 0<r) (hs : 4*R*r<(R-1)*d)
    (hp : PaidPack E P) (ht : PaidPack E T)
    (hw : ∀ p∈P, ∃ y, d< |x-y| ∧ wideAt R y p)
    (hn : ∀ p∈T, ∀ t, insideBand p t → |t-x|<r) :
    ∃ U⊆P, PaidPack E (U∪T) ∧ P.card+T.card≤(U∪T).card+2 := by
  obtain ⟨L,hL,h₁,hl⟩ := paid_outside hp (x-r)
  obtain ⟨U,hU,h₂,hu⟩ := paid_outside (paid_subset hp hL) (x+r)
  have hi := Finset.Subset.trans hU hL
  have hh : ∀ p∈U, ∀ a∈T, ∀ t, insideBand p t → insideBand a t → False := by
    intro p hp a ha t hpt hat
    obtain ⟨y,hy,hg⟩ := hw _ (hi hp)
    exact wide_clears hR hr hs hy hg (hl _ (hU hp)) (hu _ hp) (hn a ha t hat) hpt
  obtain ⟨hf,hc⟩ := paid_union (paid_subset hp hi) ht hh
  exact ⟨U,hi,hf,by omega⟩

end PackGrow

section ScaledAnnuli

def shellRadius (q a J k : ℕ) := rayScale q (q*J+a*k)

def shellBand (x : ℝ) (q a J : ℕ) (p : ℕ × Bool) :=
  radialBand x p.2 (shellRadius q a J (p.1+1)) (shellRadius q a J p.1)

variable {q a J k m N D : ℕ} {R A x : ℝ}

theorem shell_peak (hq : 0<q) (a J : ℕ) : shellRadius q a J 0=pix J := by
  rw [shellRadius,Nat.mul_zero,Nat.add_zero,ray_power hq]

theorem shell_pos (q a J k : ℕ) : 0<shellRadius q a J k := ray_pos _ _

theorem shell_drop (hq : 0<q) (a J : ℕ) : Antitone (shellRadius q a J) := by
  intro k j hj
  exact ray_monotone hq (Nat.add_le_add_left (Nat.mul_le_mul_left a hj) _)

theorem shell_ratio (hg : R<radBase q^a) (J k : ℕ) :
    R*shellRadius q a J (k+1)<shellRadius q a J k := by
  refine (mul_lt_mul_of_pos_right hg (shell_pos _ _ J (k+1))).trans_eq ?_
  rw [shellRadius,Nat.mul_succ,←Nat.add_assoc,ray_times,shellRadius]

theorem shell_floor (hq : 0<q) (ha : 0<a) (hD : A≤2^D)
    (hk : k<q*(N-J-D)/a) : A*pix N≤shellRadius q a J (k+1) := by
  have hh : a*(k+1)≤q*(N-J-D) := by
    rw [Nat.mul_comm a]
    exact (Nat.le_div_iff_mul_le ha).mp hk
  have hh' : 0<a*(k+1) := Nat.mul_pos ha (Nat.succ_pos k)
  have hn : J+D≤N := by
    by_contra! he
    rw [show N-J-D=0 by omega,Nat.mul_zero] at hh
    exact hh'.not_ge hh
  have ht : q*J+a*(k+1)≤q*(N-D) := by
    refine (Nat.add_le_add_left hh _).trans ?_
    rw [←Nat.mul_add,show J+(N-J-D)=N-D by omega]
  refine (mul_le_mul_of_nonneg_right hD (pix_pos N).le).trans ?_
  have hz : (2:ℝ)^D*pix N=pix (N-D) := by
    nth_rw 1 [show N=D+(N-D) by omega]
    exact pix_shift _ _
  rw [hz,←ray_power hq]
  exact ray_monotone hq ht

theorem count_covered (q : ℕ) (ha : 0<a) (N W : ℕ) :
    q*N≤a*(q*(N-W)/a)+q*W+a := by
  have hh := Nat.div_add_mod (q*(N-W)) a
  have hm := Nat.mod_lt (q*(N-W)) ha
  have ht := Nat.mul_le_mul_left q (show N≤N-W+W by omega)
  rw [Nat.mul_add] at ht
  omega

end ScaledAnnuli

section ShellSeparation

variable {q a J k m N D : ℕ} {R A x t : ℝ} {p p' : ℕ × Bool} {E : Finset ℝ}

theorem shell_disjoint (hq : 0<q) (h : insideBand (shellBand x q a J p) t)
    (h' : insideBand (shellBand x q a J p') t) : p=p' := by
  obtain ⟨hb,hs⟩ := radial_range (shell_pos _ _ _ _) h
  obtain ⟨hb',hs'⟩ := radial_range (shell_pos _ _ _ _) h'
  apply Prod.ext
  · rcases lt_trichotomy p.1 p'.1 with hk|hk|hk
    · exact False.elim (hb.1.not_ge (hb'.2.le.trans (shell_drop hq a J hk)))
    · exact hk
    exact False.elim (hb'.1.not_ge (hb.2.le.trans (shell_drop hq a J hk)))
  exact Bool.eq_iff_iff.mpr (hs.trans hs'.symm)

theorem shell_inside (hq : 0<q) (h : insideBand (shellBand x q a J p) t) :
    |t-x|<pix J := by
  have hh := (radial_range (shell_pos _ _ _ _) h).1.2
  rw [←shell_peak hq a]
  exact hh.trans_le (shell_drop hq _ _ (Nat.zero_le _))

theorem shell_paid (h : RingHits E x R (A*pix N) (pix J))
    (hq : 0<q) (ha : 0<a) (hD : A≤2^D) (hg : R<radBase q^a)
    (hk : p.1<q*(N-J-D)/a) :
    ∃ t∈E, insideBand (shellBand x q a J p) t := by
  have ht : shellRadius q a J p.1≤pix J := by
    rw [←shell_peak hq a]
    exact shell_drop hq a J (Nat.zero_le _)
  obtain ⟨w,hw,he⟩ := h p.2 _ _ (shell_pos _ _ _ _) (shell_floor hq ha hD hk)
    ht (shell_ratio hg _ _)
  exact ⟨_,he,radial_in hw x p.2⟩

end ShellSeparation

section ShellPack

variable {q a J N D : ℕ} {R A x : ℝ} {E : Finset ℝ}

theorem shell_pack (h : RingHits E x R (A*pix N) (pix J))
    (hq : 0<q) (ha : 0<a) (hD : A≤2^D) (hg : R<radBase q^a) (hR : 1<R) :
    ∃ T : Finset (ℝ × ℝ), PaidPack E T ∧
      T.card=2*(q*(N-J-D)/a) ∧
      (∀ p∈T, wideAt R x p) ∧ (∀ p∈T, ∀ t, insideBand p t → |t-x|<pix J) := by
  let Z := Finset.range (q*(N-J-D)/a) ×ˢ (Finset.univ : Finset Bool)
  let f := shellBand x q a J
  have he : ∀ p∈Z, ∃ t∈E, insideBand (f p) t := by
    intro p hp
    exact shell_paid h hq ha hD hg (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
  have hi : Set.InjOn f ↑Z := by
    intro p hp p' _ hh
    obtain ⟨t,_,ht⟩ := he p hp
    exact shell_disjoint hq ht (show insideBand (f p') t by rw [←hh];exact ht)
  refine ⟨Z.image f,⟨?_,?_⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
    exact he _ hw
  · intro p hp d hd t ht ht'
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w',_,rfl⟩ := Finset.mem_image.mp hd
    exact congrArg f (shell_disjoint hq ht ht')
  · rw [Finset.card_image_iff.mpr hi]
    simp [Z,Nat.mul_comm]
  · intro p hp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hp
    exact radial_wide hR (shell_pos _ _ _ _) (shell_ratio hg _ _) x w.2
  intro p hp t ht
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hp
  exact shell_inside hq ht

end ShellPack

section TerminalRing

variable {q a J N D : ℕ} {R A x h : ℝ} {E : Finset ℝ}

theorem ring_subrange (hf : RingHits E x R (A*pix N) h) (hh : pix J≤h) :
    RingHits E x R (A*pix N) (pix J) :=
  fun s u v hu hw hv hk => hf s u v hu hw (hv.trans hh) hk

theorem terminal_ring (A x : ℝ) (hh : 0<h) (hq : 0<q) (ha : 0<a)
    (hR : 1<R) (hg : R<radBase q^a) :
    ∃ K : ℕ, ∀ N : ℕ, ∀ E : Finset ℝ, RingHits E x R (A*pix N) h →
      2*q*N≤a*E.card+K := by
  obtain ⟨J,hJ⟩ := pick_depth hh
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ)<2)
  refine ⟨2*(q*(J+D)+a),?_⟩
  intro N E hf
  obtain ⟨T,ht,hc,_⟩ := shell_pack (ring_subrange hf hJ.le) hq ha hD.le hg hR
  have hu := Nat.mul_le_mul_left a (paid_size ht)
  rw [hc,Nat.sub_sub] at hu
  have hv := count_covered q ha N (J+D)
  nlinarith only [hu,hv]

end TerminalRing

section ShellNext

variable {q a C N D i : ℕ} {R A x h : ℝ} {E : Finset ℝ}

def earlierBands (R x : ℝ) (i : ℕ) (P : Finset (ℝ × ℝ)) :=
  ∀ p∈P, ∃ k< i, wideAt R (stripDigit x k) p

def orbitRings (E : Finset ℝ) (x R A h : ℝ) (N : ℕ) :=
  ∀ i,0< i → i<N →
    ∀ t≤h,t≤stripDigit x i → t≤1-stripDigit x i →
      RingHits E (stripDigit x i) R (A*pix (N-i)) t

theorem shell_next (hx : ¬∃ u : ℚ, (u:ℝ)=x) (hq : 0<q) (ha : 0<a)
    (hg : R<radBase q^a) (hR : 1<R) (hC : pix C≤h) (hs : 4*R*pix C<R-1) (hD : A≤2^D)
    (hf : orbitRings E x R A h N) (hi' : 0< i) (hi : i<N)
    {P : Finset (ℝ × ℝ)} (hp : PaidPack E P) (hw : earlierBands R x i P) :
    ∃ W : Finset (ℝ × ℝ), PaidPack E W ∧ earlierBands R x (i+1) W ∧
      P.card+2*(q*((N-i-cleanLag x i)-(C+D))/a)≤W.card+2 := by
  let J := cleanLag x i
  have ht := pix_le (Nat.le_add_right J C)
  have hj := edge_free hx i
  have hu := hf i hi' hi _
    ((pix_le (Nat.le_add_left C J)).trans hC) (ht.trans hj.1.le) (ht.trans hj.2.le)
  obtain ⟨T,hh,hT,hg',hn⟩ := shell_pack hu hq ha hD hg hR
  have hg'' : 4*R*pix (J+C)<(R-1)*pix J := by
    rw [Nat.add_comm,zoom_add,←mul_assoc]
    exact mul_lt_mul_of_pos_right hs (pix_pos _)
  have hz : ∀ p∈P, ∃ y, pix J< |stripDigit x i-y| ∧ wideAt R y p := by
    intro p h
    obtain ⟨k,hk,he⟩ := hw p h
    exact ⟨_,clean_far hx hk,he⟩
  obtain ⟨U,hU,he',hp'⟩ := pack_grow hR (pix_pos _) hg'' hp hh hz hn
  refine ⟨U∪T,he',?_,?_⟩
  · intro p h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨k,hk,ht⟩ := hw p (hU h)
      exact ⟨k,by omega,ht⟩
    exact ⟨i,by omega,hg' p h⟩
  rw [hT,show N-i-(J+C)-D=N-i-cleanLag x i-(C+D) by unfold J;omega] at hp'
  exact hp'

end ShellNext

section ShellAccount

variable {q a C N D : ℕ} {R A x h : ℝ} {E : Finset ℝ}

theorem shell_account (hx : ¬∃ u : ℚ, (u:ℝ)=x) (hq : 0<q) (ha : 0<a)
    (hg : R<radBase q^a) (hR : 1<R) (hC : pix C≤h) (hs : 4*R*pix C<R-1) (hD : A≤2^D)
    (hf : orbitRings E x R A h N) :
    2*q*recordSum (cleanLag x) N≤a*E.card+(2*q*(C+D)+4*a+2*q)*N := by
  let K := 2*q*(C+D)+4*a
  have h : ∀ j≤N, ∃ P : Finset (ℝ × ℝ), PaidPack E P ∧ earlierBands R x j P ∧
      2*q*(∑ i∈Finset.range j,(N-i-cleanLag x i))≤a*P.card+K*j+2*q*N := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨∅,⟨?_,?_⟩,?_,by simp⟩
      · simp
      · simp
      simp [earlierBands]
    | succ j ih =>
      obtain ⟨P,hp,hw,hj'⟩ := ih (by omega)
      by_cases hz : j=0
      · subst j
        refine ⟨∅,⟨by simp,by simp⟩,by simp [earlierBands],?_⟩
        rw [Finset.sum_range_succ]
        simp only [Finset.range_zero,Finset.sum_empty,zero_add,tsub_zero]
        exact le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      obtain ⟨W,hW,hw',ht⟩ := shell_next hx hq ha hg hR hC hs hD hf (by omega) hj hp hw
      refine ⟨W,hW,hw',?_⟩
      rw [Finset.sum_range_succ]
      have hu := count_covered q ha (N-j-cleanLag x j) (C+D)
      rw [Nat.mul_succ K]
      unfold K at *
      nlinarith only [hu,Nat.mul_le_mul_left a ht,hj']
  obtain ⟨P,hp,_,hj⟩ := h N le_rfl
  unfold K at hj
  unfold recordSum
  nlinarith only [hj,Nat.mul_le_mul_left a (paid_size hp)]

end ShellAccount

section RecordLower

variable {q a : ℕ} {R x h : ℝ}

/-- Streaming lower bound matching record_cover as a/q decreases to
the logarithmic ratio. All accounting is finite and pointwise. -/
theorem multi_record_lower (hx : ¬∃ u : ℚ, (u:ℝ)=x) (A : ℝ) (hh : 0<h)
    (hq : 0<q) (ha : 0<a) (hR : 1<R) (hg : R<radBase q^a) :
    ∃ K : ℕ, ∀ N : ℕ, ∀ E : Finset ℝ, orbitRings E x R A h N →
      2*q*recordSum (recordLag x) N≤a*E.card+K*N := by
  have hr := zero_lt_one.trans hR
  obtain ⟨C,hC⟩ := pick_depth (lt_min hh
    (div_pos (sub_pos.mpr hR) (show 0<4*R by positivity)))
  obtain ⟨hh',hs⟩ := lt_min_iff.mp hC
  rw [lt_div_iff₀ (by positivity),mul_comm] at hs
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ)<2)
  refine ⟨2*q*(C+D)+4*a+6*q,?_⟩
  intro N E hf
  have hu := shell_account hx hq ha hg hR hh'.le hs hD.le hf
  have h₀ := Nat.mul_le_mul_left (2*q) (boundary_bill hx N)
  nlinarith only [hu,h₀]


theorem record_lower (hx : ¬∃ u : ℚ, (u:ℝ)=x) (A : ℝ) (hh : 0<h)
    (hq : 0<q) (ha : 0<a) (hR : 1<R) (hg : R<radBase q^a) :
    ∃ K : ℕ, ∀ N : ℕ, ∀ E : Finset ℝ, ClosedCuts E → RingHits E x R (A*pix N) h →
      2*q*recordSum (recordLag x) N≤a*E.card+K*N := by
  obtain ⟨K,hK⟩ := multi_record_lower hx A hh hq ha hR hg
  refine ⟨K,fun N E he hf => hK N E ?_⟩
  intro i _ hi
  exact fun _ => ring_orbit he hf hR.le hi.le

end RecordLower

end Feedback

#print axioms Feedback.edge_depth
#print axioms Feedback.edge_le
#print axioms Feedback.edge_free
#print axioms Feedback.shift_far
#print axioms Feedback.clean_far
#print axioms Feedback.edge_repeat
#print axioms Feedback.peak_bound
#print axioms Feedback.peak_prefix
#print axioms Feedback.boundary_step
#print axioms Feedback.boundary_bill
#print axioms Feedback.closed_strip
#print axioms Feedback.digit_exact
#print axioms Feedback.ring_orbit
#print axioms Feedback.radial_in
#print axioms Feedback.radial_range
#print axioms Feedback.radial_wide
#print axioms Feedback.paid_size
#print axioms Feedback.paid_subset
#print axioms Feedback.paid_outside
#print axioms Feedback.paid_union
#print axioms Feedback.wide_clears
#print axioms Feedback.pack_grow
#print axioms Feedback.shell_peak
#print axioms Feedback.shell_pos
#print axioms Feedback.shell_drop
#print axioms Feedback.shell_ratio
#print axioms Feedback.shell_floor
#print axioms Feedback.count_covered
#print axioms Feedback.shell_disjoint
#print axioms Feedback.shell_inside
#print axioms Feedback.shell_paid
#print axioms Feedback.shell_pack
#print axioms Feedback.ring_subrange
#print axioms Feedback.terminal_ring
#print axioms Feedback.shell_next
#print axioms Feedback.shell_account
#print axioms Feedback.multi_record_lower
#print axioms Feedback.record_lower
