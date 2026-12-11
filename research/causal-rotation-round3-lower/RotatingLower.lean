import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- A. Geometry, causal refinement, finite-test lower certificates.
   Sets below are actual bounded fibers; no regularity of encoders is used. -/
noncomputable section
open Set Finset
open scoped BigOperators
namespace RotatingLower
abbrev P := ℝ × ℝ
def add (x z : P) : P := (x.1 + z.1, x.2 + z.2)
def mul (x y : P) : P := (x.1 * y.1, x.2 * y.2)
def Box (w z : P) : Prop := 0 ≤ z.1 ∧ z.1 ≤ w.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ w.2
def Near (r : ℝ) (x y : P) : Prop := |x.1-y.1| ≤ r ∧ |x.2-y.2| ≤ r

def area (x y : P) : ℝ := x.1 * y.2 - x.2 * y.1
def unit (x : P) : Prop := x.1^2 + x.2^2 = 1
def turn (x : P) : P := ((3*x.1-4*x.2)/5,(4*x.1+3*x.2)/5)
def dir : ℕ → P
  | 0 => (1,0)
  | k+1 => turn (dir k)

theorem dir_unit (k : ℕ) : unit (dir k) := by
  induction k with
  | zero => norm_num [dir, unit]
  | succ k ih =>
    simp only [dir, turn, unit] at ih ⊢
    nlinarith

theorem pair_det (k : ℕ) : area (dir (k+1)) (dir k) = -(4/5) := by
  have h := dir_unit k
  simp only [dir, turn, unit, area] at h ⊢
  nlinarith

theorem square_bound {T x : ℝ} (hT : 0 < T) (hx : 0 ≤ x)
    (h : x ≤ 9/(16*T)) : (T*x - 9/32)^2 ≤ (9/32:ℝ)^2 := by
  have hu := (le_div_iff₀ (by positivity : 0 < 16*T)).mp h
  have hl := mul_nonneg hT.le hx
  nlinarith [mul_nonneg hl (show 0 ≤ 9 - 16*T*x by linarith)]

theorem cramer_bound {a w : P} (ha : unit a)
    (hw : w.1^2+w.2^2 ≤ 4/25) : |area a w| ≤ 2/5 := by
  have h : (area a w)^2 + (a.1*w.1+a.2*w.2)^2 = w.1^2+w.2^2 := by
    unfold area
    rw [← one_mul (w.1^2+w.2^2), ← show a.1^2+a.2^2 = 1 from ha]
    ring
  have u : (area a w)^2 ≤ 4/25 := by nlinarith [sq_nonneg (a.1*w.1+a.2*w.2)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (area a w + 2/5)],
    by nlinarith [sq_nonneg (area a w - 2/5)]⟩

/-- Publicly recentered summand. Replacing the prefix by this frame changes
    no observable differences or label counts. -/
def part (a : P) (T u : ℝ) : P :=
  ((a.1*(u-1/2)+9/64)/T,(a.2*(u-1/2)+9/64)/T)
def block (T : ℝ) : P := (9/(16*T),9/(16*T))

theorem pair_word {T : ℝ} (hT : 0 < T) (k : ℕ) {z : P} (hz : Box (block T) z) :
    ∃ u ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1,
      add (part (dir (k+1)) T u) (part (dir k) T v) = z := by
  let a := dir (k+1)
  let b := dir k
  let w : P := (T*z.1 - 9/32, T*z.2 - 9/32)
  have hw : w.1^2+w.2^2 ≤ 4/25 := by
    dsimp [w]
    linarith [square_bound hT hz.1 hz.2.1, square_bound hT hz.2.2.1 hz.2.2.2]
  have ha : |area a w| ≤ 2/5 := cramer_bound (dir_unit _) hw
  have hb : |area b w| ≤ 2/5 := cramer_bound (dir_unit _) hw
  have hd : area a b = -(4/5) := pair_det k
  have hu := abs_le.mp hb
  have hv := abs_le.mp ha
  refine ⟨1/2 + 5/4 * area b w, ⟨by linarith, by linarith⟩,
          1/2 - 5/4 * area a w, ⟨by linarith, by linarith⟩, ?_⟩
  have hx : a.1*area b w - b.1*area a w = 4/5 * w.1 := by
    unfold area at hd ⊢
    nlinarith [congrArg (fun q : ℝ => q * w.1) hd]
  have hy : a.2*area b w - b.2*area a w = 4/5 * w.2 := by
    unfold area at hd ⊢
    nlinarith [congrArg (fun q : ℝ => q * w.2) hd]
  change add (part a _ _) (part b _ _) = _
  apply Prod.ext
  · simp only [part, add]
    field_simp
    dsimp only [w] at hx ⊢
    ring_nf at hx ⊢
    linarith only [hx]
  · simp only [part, add]
    field_simp
    dsimp only [w] at hy ⊢
    ring_nf at hy ⊢
    linarith only [hy]

variable {M N O : Type}
def WordStep (S : M → Set P) (U : N → Set P) (a : P) (T : ℝ) : Prop :=
  ∀ i u, u ∈ Icc (0:ℝ) 1 → ∃ j, ∀ x ∈ S i, add x (part a T u) ∈ U j

def Step (S : M → Set P) (U : N → Set P) (p : P) : Prop :=
  ∀ i z, Box p z → ∃ j, ∀ x ∈ S i, add x z ∈ U j

theorem pair_step {S : M → Set P} {U : N → Set P} {V : O → Set P} {T : ℝ}
    (hT : 0 < T) (k : ℕ) (h₁ : WordStep S U (dir (k+1)) T)
    (h₂ : WordStep U V (dir k) T) : Step S V (block T) := by
  intro i z hz
  obtain ⟨u,hu,v,hv,h⟩ := pair_word hT k hz
  obtain ⟨j,hj⟩ := h₁ i u hu
  obtain ⟨l,hl⟩ := h₂ j v hv
  refine ⟨l, fun x hx => ?_⟩
  rw [← h]
  simpa only [add, add_assoc] using hl _ (hj _ hx)

/- Exact causal lift through closed, possibly overlapping, coordinate bins. -/
def Sparse (S : Set P) (σ ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Near (2*σ) x y → Near (2*ε) x y

def Small (S : Set P) (ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Near (2*ε) x y

theorem near_symm {x y : P} {d : ℝ} (h : Near d x y) : Near d y x := by
  unfold Near at h ⊢
  rwa [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2]

theorem near_self (x : P) {σ : ℝ} (hs : 0 ≤ σ) : Near (2*σ) x x := by
  simp [Near, hs]

theorem near_add {x y : P} {r : ℝ} (d : Near r x y) (z : P) :
    Near r (add x z) (add y z) := by
  simpa only [Near, add, add_sub_add_right_eq_sub] using d

theorem near_triangle {x y z : P} {σ ε : ℝ}
    (he : 2*ε ≤ σ) (h : Near (2*ε) x y) (k : Near (2*ε) y z) :
    Near (2*σ) x z := by
  constructor
  · linarith [h.1,k.1,abs_sub_le x.1 y.1 z.1]
  · linarith [h.2,k.2,abs_sub_le x.2 y.2 z.2]

theorem sparse_trans {S : Set P} {σ ε : ℝ} {x y z : P} (he : 2*ε ≤ σ)
    (sp : Sparse S σ ε) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (h : Near (2*σ) x y) (k : Near (2*σ) y z) :
    Near (2*σ) x z := near_triangle he (sp x hx y hy h) (sp y hy z hz k)

variable {I J : Type}
def Bins (S : M → Set P) (b : M → I → Set P) (σ : ℝ) : Prop :=
  (∀ i x, x ∈ S i → ∃ j, x ∈ b i j) ∧
  (∀ i j x, x ∈ S i → x ∈ b i j → ∀ y, y ∈ S i → y ∈ b i j → Near (2*σ) x y)

def lift (S : M → Set P) (b : M → I → Set P) (σ : ℝ) (ij : M × I) : Set P :=
  {x | x ∈ S ij.1 ∧ ∃ y ∈ S ij.1, y ∈ b ij.1 ij.2 ∧ Near (2*σ) x y}

theorem lift_cover {S : M → Set P} {b : M → I → Set P} {σ : ℝ}
    (hb : Bins S b σ) (hs : 0 ≤ σ) {i : M} {x : P} (hx : x ∈ S i) :
    ∃ j, x ∈ lift S b σ (i,j) := by
  obtain ⟨j,hj⟩ := hb.1 i x hx
  exact ⟨j,hx,x,hx,hj,near_self x hs⟩

theorem lift_small {S : M → Set P} {b : M → I → Set P} {σ ε : ℝ}
    (he : 2*ε ≤ σ) (sp : ∀ i, Sparse (S i) σ ε) (hb : Bins S b σ)
    (ij : M × I) : Small (lift S b σ ij) ε := by
  rintro x ⟨hx,r,hr,hrb,hrx⟩ y ⟨hy,s,hs,hsb,hsy⟩
  have hrs := hb.2 ij.1 ij.2 r hr hrb s hs hsb
  have hxs := sparse_trans he (sp _) hx hr hs hrx hrs
  exact sp _ x hx y hy (sparse_trans he (sp _) hx hs hy hxs (near_symm hsy))

theorem lift_step [Nonempty J] {S : M → Set P} {U : N → Set P}
    {b : M → I → Set P} {c : N → J → Set P} {σ ε : ℝ} {p : P}
    (hs : 0 ≤ σ) (he : 2*ε ≤ σ) (sp : ∀ i, Sparse (S i) σ ε)
    (hb : Bins S b σ) (hc : Bins U c σ) (hu : Step S U p) :
    Step (lift S b σ) (lift U c σ) p := by
  intro ij z hz
  obtain ⟨k,hk⟩ := hu ij.1 z hz
  by_cases h : (lift S b σ ij).Nonempty
  · obtain ⟨r,hr⟩ := h
    have hr' := hk r hr.1
    obtain ⟨l,hl⟩ := hc.1 k _ hr'
    refine ⟨(k,l), fun x hx => ⟨hk x hx.1, add r z, hr', hl, ?_⟩⟩
    have d := lift_small he sp hb ij _ hx _ hr
    exact near_add ⟨by linarith [d.1], by linarith [d.2]⟩ _
  · exact ⟨(k,Classical.arbitrary J), fun x hx => False.elim (h ⟨x,hx⟩)⟩

/-- Each binned coordinate uses K closed cells. Equality at the top endpoint
    requires neither an extra label nor a strict-noise convention. -/
def slot {K : ℕ} (a σ : ℝ) (j : Fin K) (x : ℝ) : Prop :=
  a + (j.val:ℝ) * (2*σ) ≤ x ∧ x ≤ a + (j.val+1 : ℝ) * (2*σ)

theorem slot_cover {a σ x : ℝ} (_hs : 0 ≤ σ) (K : ℕ) (hk : 0 < K)
    (hl : a ≤ x) (hu : x ≤ a + (K:ℝ)*(2*σ)) :
    ∃ j : Fin K, slot a σ j x := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases h : a + (k:ℝ)*(2*σ) ≤ x
    · refine ⟨⟨k,Nat.lt_succ_self k⟩,h,?_⟩
      simpa only [Nat.cast_succ] using hu
    · have pk : 0 < k := by
        by_contra! hk'
        have hzero : k = 0 := by omega
        subst k
        simp_all
      obtain ⟨j,hj⟩ := ih pk (by linarith)
      exact ⟨j.castSucc,hj⟩

theorem slot_dist {K : ℕ} {a σ x y : ℝ} {j : Fin K}
    (hx : slot a σ j x) (hy : slot a σ j y) : |x-y| ≤ 2*σ := by
  unfold slot at hx hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def axis (b : Bool) (x : P) : ℝ := if b then x.1 else x.2
def thin (S : Set P) (b : Bool) (σ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |axis b x-axis b y| ≤ 2*σ → Near (2*σ) x y
def single {K : ℕ} (b : M → Bool) (a : M → ℝ) (σ : ℝ)
    (i : M) (j : Fin K) : Set P := {x | slot (a i) σ j (axis (b i) x)}

theorem single_bins {S : M → Set P} {b : M → Bool} {a : M → ℝ} {σ : ℝ} {K : ℕ}
    (hs : 0 ≤ σ) (hk : 0 < K) (hd : ∀ i, thin (S i) (b i) σ)
    (hr : ∀ i x, x ∈ S i → a i ≤ axis (b i) x ∧
      axis (b i) x ≤ a i + (K:ℝ)*(2*σ)) :
    Bins S (single (K:=K) b a σ) σ := by
  constructor
  · intro i x hx
    exact slot_cover hs K hk (hr i x hx).1 (hr i x hx).2
  · intro i j x hx hbx y hy hby
    exact hd i x hx y hy (slot_dist hbx hby)

def double {K L : ℕ} (a : P) (σ : ℝ) (_i : M) (j : Fin K × Fin L) : Set P :=
  {x | slot a.1 σ j.1 x.1 ∧ slot a.2 σ j.2 x.2}

theorem double_bins {S : M → Set P} {a : P} {σ : ℝ} {K L : ℕ}
    (hs : 0 ≤ σ) (hk : 0 < K) (hl : 0 < L)
    (hr : ∀ i x, x ∈ S i → (a.1 ≤ x.1 ∧ x.1 ≤ a.1 + (K:ℝ)*(2*σ)) ∧
      (a.2 ≤ x.2 ∧ x.2 ≤ a.2 + (L:ℝ)*(2*σ))) :
    Bins S (double (K:=K) (L:=L) a σ) σ := by
  constructor
  · intro i x hx
    obtain ⟨j,hj⟩ := slot_cover hs K hk (hr i x hx).1.1 (hr i x hx).1.2
    obtain ⟨k,hk'⟩ := slot_cover hs L hl (hr i x hx).2.1 (hr i x hx).2.2
    exact ⟨(j,k),hj,hk'⟩
  · intro i j x _ hbx y _ hby
    exact ⟨slot_dist hbx.1 hby.1, slot_dist hbx.2 hby.2⟩

/- Finite test potential. The low and high witnesses for different
   coordinates can be four different real histories. -/
def Tracks (S : Set P) (r : P) (g : ℝ) : Prop :=
  (∃ x ∈ S, x.1 ≤ r.1) ∧ (∃ y ∈ S, y.2 ≤ r.2) ∧
  ∃ u ∈ S, ∃ v ∈ S, g ≤ (u.1-r.1)+(v.2-r.2)

theorem track_start {S : Set P} (h : (0,0) ∈ S) :
    Tracks S (0,0) 0 :=
  ⟨⟨_,h,le_rfl⟩,⟨_,h,le_rfl⟩,_,h,_,h,by norm_num⟩

theorem track_end {S : Set P} {ε g : ℝ} {r : P}
    (h : Small S ε) (t : Tracks S r g) : g ≤ 4*ε := by
  obtain ⟨⟨x,hx,hxr⟩,⟨y,hy,hyr⟩,u,hu,v,hv,hg⟩ := t
  linarith [(abs_le.mp (h u hu x hx).1).2,(abs_le.mp (h v hv y hy).2).2]

theorem track_shift {S : M → Set P} {U : N → Set P} {p r a : P} {i : M} {g h : ℝ}
    (st : Step S U p) (t : Tracks (S i) r g) {d : P} (hz : Box p (add a d))
    (hd : d.1 + d.2 = h)
    (x : ∃ u ∈ S i, u.1 + d.1 ≤ r.1) (y : ∃ v ∈ S i, v.2 + d.2 ≤ r.2) :
    ∃ j, Tracks (U j) (add r a) (g+h) := by
  obtain ⟨j,hj⟩ := st i _ hz
  obtain ⟨u,hu,hux⟩ := x
  obtain ⟨v,hv,hvy⟩ := y
  obtain ⟨u',hu',v',hv',hg⟩ := t.2.2
  refine ⟨j,⟨_,hj _ hu,?_⟩,⟨_,hj _ hv,?_⟩,_,hj _ hu',_,hj _ hv',?_⟩ <;>
    simp only [add] <;> linarith

def Room (p a : P) (h : ℝ) : Prop :=
  0 ≤ a.1 ∧ a.1+h ≤ p.1 ∧ 0 ≤ a.2 ∧ a.2+h ≤ p.2

def Diff (r s : P) (h : ℝ) : Prop :=
  s.1+h ≤ r.1 ∨ s.2+h ≤ r.2

theorem track_idle {S : M → Set P} {U : N → Set P} {p r a : P} {i : M} {g h : ℝ}
    (st : Step S U p) (t : Tracks (S i) r g) (hn : 0 ≤ h) (ha : Room p a h) :
    ∃ j, Tracks (U j) (add r a) g := by
  have hz : Box p (add a (0,0)) := by
    simp only [Box,add]
    unfold Room at ha
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  simpa only [add_zero] using track_shift st t hz (add_zero _)
    (by simpa using t.1) (by simpa using t.2.1)

theorem track_gain {S : M → Set P} {U : N → Set P} {p r s a : P}
    {i : M} {g g' h : ℝ} (st : Step S U p)
    (t : Tracks (S i) r g) (t' : Tracks (S i) s g')
    (hn : 0 ≤ h) (ha : Room p a h) (hh : Diff r s h) :
    ∃ j, Tracks (U j) (add r a) (g+h) := by
  unfold Room at ha
  rcases hh with hx|hy
  · have hz : Box p (add a (h,0)) := by
      simp only [Box,add]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    obtain ⟨u,hu,hu'⟩ := t'.1
    exact track_shift st t hz (add_zero _) ⟨u,hu,by dsimp; linarith⟩
      (by simpa using t.2.1)
  · have hz : Box p (add a (0,h)) := by
      simp only [Box,add]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    obtain ⟨u,hu,hu'⟩ := t'.2.1
    exact track_shift st t hz (zero_add _) (by simpa using t.1)
      ⟨u,hu,by dsimp; linarith⟩

def Separated (r : I → P) (h : ℝ) : Prop :=
  ∀ i j, i ≠ j → Diff (r i) (r j) h ∨ Diff (r j) (r i) h

def Pot [Fintype I] (S : M → Set P) (r : I → P) (c : ℝ) : Prop :=
  ∃ g : I → ℝ, c ≤ ∑ i, g i ∧ ∀ i, ∃ j, Tracks (S j) (r i) (g i)

theorem potential_step [Fintype I] [Fintype M] {S : M → Set P} {U : N → Set P}
    {p : P} {r a : I → P} {c h : ℝ} (st : Step S U p) (old : Pot S r c)
    (hn : 0 ≤ h) (rooms : ∀ i, Room p (a i) h) (sep : Separated r h) :
    Pot U (fun i => add (r i) (a i))
      (c+((Fintype.card I:ℝ) - Fintype.card M)*h) := by
  classical
  obtain ⟨g,hg,m⟩ := old
  choose f hf using m
  let can (i : I) := ∃ j, f j = f i ∧ Diff (r i) (r j) h
  let blocked := Finset.univ.filter (fun i => ¬ can i)
  have inj : Set.InjOn f blocked := by
    intro i hi j hj e
    by_contra hne
    rcases sep i j hne with a' | b'
    · exact (Finset.mem_filter.mp hi).2 ⟨j,e.symm,a'⟩
    · exact (Finset.mem_filter.mp hj).2 ⟨i,e,b'⟩
  have bound : blocked.card ≤ Fintype.card M := by
    rw [← Finset.card_image_of_injOn inj]
    exact Finset.card_le_univ _
  let g' (i : I) := g i + h - if i ∈ blocked then h else 0
  refine ⟨g',?_,?_⟩
  · have z : (blocked.card:ℝ) ≤ Fintype.card M := by exact_mod_cast bound
    unfold g'
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    nlinarith [mul_le_mul_of_nonneg_right z hn]
  · intro i
    by_cases hbi : i ∈ blocked
    · simpa [g',hbi] using track_idle st (hf i) hn (rooms i)
    · have hc : can i := by
        by_contra h'
        exact hbi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
      obtain ⟨j,hj,d⟩ := hc
      have t := hf j
      rw [hj] at t
      simpa [g',hbi] using track_gain st (hf i) t hn (rooms i) d

/-- Arbitrarily varying alphabets; a test can choose zero gain at any cut.
    The right-hand side uses precisely the stated coordinate error. -/
theorem finite_test [Fintype I] {L : ℕ → Type} [∀ t, Fintype (L t)]
    (S : ∀ t, L t → Set P) (n : ℕ)
    (r a : ℕ → I → P) (p : ℕ → P) (h : ℕ → ℝ) {ε : ℝ}
    (ini : ∃ j, (0,0) ∈ S 0 j) (r₀ : ∀ i, r 0 i = (0,0))
    (st : ∀ t < n, Step (S t) (S (t+1)) (p t))
    (next : ∀ t < n, ∀ i, r (t+1) i = add (r t i) (a t i))
    (hn : ∀ t < n, 0 ≤ h t)
    (rooms : ∀ t < n, ∀ i, Room (p t) (a t i) (h t))
    (sep : ∀ t < n, Separated (r t) (h t))
    (endok : ∀ j, Small (S n j) ε) :
    (∑ t ∈ Finset.range n, ((Fintype.card I:ℝ) - Fintype.card (L t))*h t)
      ≤ Fintype.card I * (4*ε) := by
  have chain (k : ℕ) (hk : k ≤ n) :
      Pot (S k) (r k)
        (∑ t ∈ Finset.range k, ((Fintype.card I:ℝ) - Fintype.card (L t))*h t) := by
    induction k with
    | zero =>
      obtain ⟨j,hj⟩ := ini
      refine ⟨fun _ => 0, by simp, fun i => ⟨j,?_⟩⟩
      rw [r₀]
      exact track_start hj
    | succ k ih =>
      have hkn : k < n := hk
      rw [Finset.sum_range_succ, funext (next k hkn)]
      exact potential_step (st k hkn) (ih (by omega)) (hn k hkn) (rooms k hkn) (sep k hkn)
  obtain ⟨g,hg,good⟩ := chain n (le_refl _)
  have pointwise (i : I) : g i ≤ 4*ε := by
    obtain ⟨j,hj⟩ := good i
    exact track_end (endok j) hj
  apply hg.trans
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)).trans
    (by simp)

theorem lifted_test [Fintype I] {L A : ℕ → Type} [∀ t, Fintype (L t)]
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (S : ∀ t, L t → Set P) (b : ∀ t, L t → A t → Set P) (n : ℕ)
    (r a : ℕ → I → P) (p : ℕ → P) (h : ℕ → ℝ) {σ ε : ℝ}
    (hs : 0 ≤ σ) (he : 2*ε ≤ σ)
    (ini : ∃ j, (0,0) ∈ S 0 j) (r₀ : ∀ i, r 0 i = (0,0))
    (st : ∀ t < n, Step (S t) (S (t+1)) (p t))
    (next : ∀ t < n, ∀ i, r (t+1) i = add (r t i) (a t i))
    (hn : ∀ t < n, 0 ≤ h t)
    (rooms : ∀ t < n, ∀ i, Room (p t) (a t i) (h t))
    (sep : ∀ t < n, Separated (r t) (h t))
    (sp : ∀ t ≤ n, ∀ i, Sparse (S t i) σ ε)
    (hb : ∀ t ≤ n, Bins (S t) (b t) σ) :
    (∑ t ∈ Finset.range n, ((Fintype.card I:ℝ) -
      (Fintype.card (L t):ℝ) * Fintype.card (A t))*h t)
      ≤ Fintype.card I * (4*ε) := by
  have h0 : ∃ j, (0,0) ∈ lift (S 0) (b 0) σ j := by
    obtain ⟨i,hi⟩ := ini
    obtain ⟨j,hj⟩ := lift_cover (hb 0 (Nat.zero_le n)) hs hi
    exact ⟨(i,j),hj⟩
  have u := finite_test (L:=fun t => L t × A t) (fun t => lift (S t) (b t) σ)
    n r a p h h0 r₀
    (fun t ht => lift_step hs he (sp t ht.le) (hb t ht.le)
      (hb (t+1) ht) (st t ht)) next hn rooms sep
    (lift_small he (sp n le_rfl) (hb n le_rfl))
  simpa only [Fintype.card_prod, Nat.cast_mul] using u

def grid (β : ℝ) {K L : ℕ} (i : Fin K × Fin L) : P :=
  (β*(i.1.val:ℝ)/K,β*(i.2.val:ℝ)/L)

theorem grid_gap {K : ℕ} (i j : Fin K) (hij : i < j) {β B h : ℝ}
    (hb : 0 ≤ β) (hB : 0 ≤ B) (hu : (K:ℝ)*h ≤ B*β) :
    B*(β*(i.val:ℝ)/K)+h ≤ B*(β*(j.val:ℝ)/K) := by
  have hk : (0:ℝ) < K := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hd : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hB hb)]

theorem grid_sep {K L : ℕ} {β h : ℝ} {B : P}
    (hb : 0 ≤ β) (hB : 0 ≤ B.1 ∧ 0 ≤ B.2)
    (hx : (K:ℝ)*h ≤ B.1*β) (hy : (L:ℝ)*h ≤ B.2*β) :
    Separated (fun i : Fin K × Fin L => mul B (grid β i)) h := by
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with a|a|a
  · exact Or.inr (Or.inl (grid_gap _ _ a hb hB.1 hx))
  · rcases lt_trichotomy i.2 j.2 with b|b|b
    · exact Or.inr (Or.inr (grid_gap _ _ b hb hB.2 hy))
    · exact False.elim (hij (Prod.ext a b))
    · exact Or.inl (Or.inr (grid_gap _ _ b hb hB.2 hy))
  · exact Or.inl (Or.inl (grid_gap _ _ a hb hB.1 hx))

theorem fraction_room {K : ℕ} (i : Fin K) {β p h : ℝ}
    (hb : 0 ≤ β) (hp : 0 ≤ p) (hu : h ≤ (1-β)*p) :
    0 ≤ p*(β*(i.val:ℝ)/K) ∧ p*(β*(i.val:ℝ)/K)+h ≤ p := by
  have hk : (0:ℝ) < K := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ) ≤ K := by exact_mod_cast i.isLt.le
  have hq : β*(i.val:ℝ)/K ≤ β := (div_le_iff₀ hk).mpr (mul_le_mul_of_nonneg_left hi hb)
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hq hp]⟩

theorem grid_room {K L : ℕ} (i : Fin K × Fin L) {β h : ℝ} {p : P}
    (hb : 0 ≤ β) (hp : 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hx : h ≤ (1-β)*p.1) (hy : h ≤ (1-β)*p.2) :
    Room p (mul p (grid β i)) h := by
  have x := fraction_room i.1 hb hp.1 hx
  have y := fraction_room i.2 hb hp.2 hy
  exact ⟨x.1,x.2,y.1,y.2⟩

theorem net_added (B p r : P) : mul (add B p) r = add (mul B r) (mul p r) := by
  ext <;> simp only [mul, add] <;> ring

theorem net_zero (r : P) : mul (0,0) r = (0,0) := by simp [mul]

theorem fine_constant (ε : ℝ) (he : 0 < ε) :
    4*ε < (31/32) * (63/64) * (17/4) * ε := by linarith

theorem many_constant {T ε b : ℝ} (he : 0 < ε) (hT : 0 < T)
    (h : b * (3/4) * (288*ε/T) ≤ 4*ε) : b ≤ T/54 := by
  field_simp at h
  linarith

/-- Constant rectangular blocks, selected cuts, and a width threshold. -/
theorem selected_cuts {L : ℕ → Type} [∀ t, Fintype (L t)]
    (S : ∀ t, L t → Set P) (n K D : ℕ) {ε β h δ : ℝ} {p : P}
    (Q : Finset ℕ) (sub : Q ⊆ Finset.range n)
    (ini : ∃ j, (0,0) ∈ S 0 j) (st : ∀ t < n, Step (S t) (S (t+1)) p)
    (endok : ∀ j, Small (S n j) ε)
    (hk : 0 < K) (hd : 0 < D) (hp : 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hb : 0 ≤ β) (hn : 0 ≤ h) (hx : h ≤ (1-β)*p.1) (hy : h ≤ (1-β)*p.2)
    (rx : ∀ t ∈ Q, (K:ℝ)*h ≤ ((t:ℝ)*p.1)*β)
    (ry : ∀ t ∈ Q, (D:ℝ)*h ≤ ((t:ℝ)*p.2)*β)
    (hc : ∀ t ∈ Q, (Fintype.card (L t):ℝ) ≤ δ*((K:ℝ)*D)) :
    Q.card * (1-δ)*h ≤ 4*ε := by
  let r (t : ℕ) (i : Fin K × Fin D) := mul ((t:ℝ)*p.1,(t:ℝ)*p.2) (grid β i)
  let a (_t : ℕ) (i : Fin K × Fin D) := mul p (grid β i)
  let H (t : ℕ) := if t ∈ Q then h else 0
  have hroom (t : ℕ) (_ht : t < n) (i : Fin K × Fin D) :
      Room p (a t i) (H t) := by
    have qt : H t ≤ h := by unfold H; split <;> simp [*]
    exact grid_room _ hb hp (qt.trans hx) (qt.trans hy)
  have hsep (t : ℕ) (_ht : t < n) : Separated (r t) (H t) := by
    have nn : 0 ≤ (t:ℝ)*p.1 ∧ 0 ≤ (t:ℝ)*p.2 :=
      ⟨mul_nonneg (by positivity) hp.1,mul_nonneg (by positivity) hp.2⟩
    apply grid_sep (B:=((t:ℝ)*p.1,(t:ℝ)*p.2)) hb nn
    · by_cases ht : t ∈ Q
      · simpa [H,ht] using rx t ht
      · simpa [H,ht] using mul_nonneg nn.1 hb
    · by_cases ht : t ∈ Q
      · simpa [H,ht] using ry t ht
      · simpa [H,ht] using mul_nonneg nn.2 hb
  have nex (t : ℕ) (_ht : t < n) (i : Fin K × Fin D) :
      r (t+1) i = add (r t i) (a t i) := by
    unfold r a
    rw [← net_added]
    simp [add,add_mul]
  have U := finite_test S n r a (fun _ => p) H ini
    (by intro i; simp [r,mul]) st nex (by intro t _; unfold H; split <;> simp [*])
    hroom hsep endok
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,H,mul_ite,mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub] at U
  have aux : (∑ _t ∈ Q, ((K:ℝ)*D - δ*((K:ℝ)*D))*h) ≤
      (K:ℝ)*D*(4*ε) := by
    apply le_trans _ U
    exact Finset.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (hc t ht) _) hn
  simp only [Finset.sum_const,nsmul_eq_mul] at aux
  apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ)*D by positivity)
  linarith

theorem pack_last [Fintype N] {S : M → Set P} {U : N → Set P}
    {p : P} {ε h : ℝ} {K : ℕ}
    (ini : ∃ i x, x ∈ S i) (st : Step S U p) (endok : ∀ j, Small (U j) ε)
    (hh : 2*ε < h) (h0 : 0 < h)
    (hx : (K:ℝ)*h ≤ p.1) (hy : (K:ℝ)*h ≤ p.2) :
    K*K ≤ Fintype.card N := by
  obtain ⟨i,x,hi⟩ := ini
  let z (a : Fin K × Fin K) : P := ((a.1.val:ℝ)*h,(a.2.val:ℝ)*h)
  have words (a : Fin K × Fin K) : ∃ j, add x (z a) ∈ U j := by
    have ha : Box p (z a) := by
      unfold Box z
      have h1 : (a.1.val:ℝ) ≤ K := by exact_mod_cast a.1.isLt.le
      have h2 : (a.2.val:ℝ) ≤ K := by exact_mod_cast a.2.isLt.le
      exact ⟨by positivity,(mul_le_mul_of_nonneg_right h1 h0.le).trans hx,
        by positivity,(mul_le_mul_of_nonneg_right h2 h0.le).trans hy⟩
    obtain ⟨j,hj⟩ := st i _ ha
    exact ⟨j,hj x hi⟩
  choose f hf using words
  have singleIdx (a b : Fin K)
      (hab : |(a.val:ℝ)*h - (b.val:ℝ)*h| ≤ 2*ε) : a = b := by
    rcases lt_trichotomy a b with h1|h1|h1
    · have d : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast h1
      linarith [(abs_le.mp hab).1,mul_le_mul_of_nonneg_right d h0.le]
    · exact h1
    · have d : (b.val:ℝ)+1 ≤ a.val := by exact_mod_cast h1
      linarith [(abs_le.mp hab).2,mul_le_mul_of_nonneg_right d h0.le]
  have inj : Function.Injective f := by
    intro a b he
    have wa := hf a
    rw [he] at wa
    have hab := endok _ _ wa _ (hf b)
    simp only [Near,add,z,add_sub_add_left_eq_sub] at hab
    exact Prod.ext (singleIdx _ _ hab.1) (singleIdx _ _ hab.2)
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj


theorem cap_contradiction {n : ℕ} {T ε W : ℝ} (hT : T = 2*n) (hn : 64 ≤ n)
    (he : 0 < ε) (hu : ε ≤ 1/16) (hw : 1 ≤ W)
    (low : W < (T/(1048576*ε))^2)
    {L : ℕ → Type} [∀ t, Fintype (L t)] (S : ∀ t, L t → Set P)
    (ini : ∃ j, (0,0) ∈ S 0 j)
    (st : ∀ t < n, Step (S t) (S (t+1)) (block T))
    (endok : ∀ j, Small (S n j) ε)
    (cap : ∀ t ≤ n, (Fintype.card (L t):ℝ) ≤ W) : False := by
  have posT : 0 < T := by
    rw [hT]
    have : 0 < n := by omega
    positivity
  let Q := Finset.range n \ Finset.range ((n+63)/64)
  have sub : Q ⊆ Finset.range n := Finset.sdiff_subset
  have qcard : (31/32)* (T/2) ≤ (Q.card:ℝ) := by
    have ht : (n+63)/64 ≤ n := by omega
    have count : 31*n ≤ 32*Q.card := by
      unfold Q
      rw [Finset.card_sdiff_of_subset (Finset.range_mono ht),
        Finset.card_range,Finset.card_range]
      omega
    have counts : 31*(n:ℝ) ≤ 32*(Q.card:ℝ) := by exact_mod_cast count
    linarith
  have qt (t : ℕ) (ht : t ∈ Q) : T ≤ 128*(t:ℝ) := by
    have hlt := (Finset.mem_sdiff.mp ht).2
    have h' : n ≤ 64*t := by simp only [Finset.mem_range] at hlt; omega
    have h'' : (n:ℝ) ≤ 64*t := by exact_mod_cast h'
    linarith
  let R := T/(1048576*ε)
  have rr : 0 < R := by unfold R; positivity
  have r1 : 1 < R := by
    change W < R^2 at low
    by_contra! h
    nlinarith
  let K := ⌈8*R⌉₊
  have kub : (K:ℝ) ≤ 16*R := by
    have e : (K:ℝ) < 8*R+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have klb : 8*R ≤ (K:ℝ) := Nat.le_ceil _
  have kpos : 0 < K := by
    have kp : (0:ℝ) < K := by linarith
    exact_mod_cast kp
  have cap' (t : ℕ) (ht : t ∈ Q) :
      (Fintype.card (L t):ℝ) ≤ 1/64*((K:ℝ)*K) := by
    have v := cap t (Finset.mem_range.mp (sub ht)).le
    change W < R^2 at low
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 8*R) klb]
  let h := 17*ε/(2*T)
  have hh : 0 < h := by unfold h; positivity
  have room : h ≤ (1-1/32) * (9/(16*T)) := by
    unfold h
    field_simp
    linarith
  have spacing (t : ℕ) (ht : t ∈ Q) :
      (K:ℝ)*h ≤ ((t:ℝ)*(9/(16*T)))*(1/32) := by
    apply le_trans (mul_le_mul_of_nonneg_right kub hh.le)
    unfold h R
    field_simp
    linarith [qt t ht]
  have contradiction := selected_cuts S n K K Q sub ini st endok kpos kpos
    (by unfold block; constructor <;> dsimp <;> positivity)
    (by norm_num : (0:ℝ) ≤ 1/32) hh.le room room spacing spacing cap'
  have few := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right qcard (by norm_num : (0:ℝ) ≤ 1-1/64)) hh.le).trans contradiction
  unfold h at few
  field_simp at few
  linarith

/-- A fully quantified polynomial peak converse on arbitrary two-coordinate
    fiber traces, with no regularity assumptions and a uniform fine constant. -/
theorem block_lower {n : ℕ} {T ε W : ℝ} (hT : T = 2*n) (hn : 0 < n)
    (he : 0 < ε) (hu : ε ≤ 1/16)
    {L : ℕ → Type} [∀ t, Fintype (L t)] (S : ∀ t, L t → Set P)
    (ini : ∃ j, (0,0) ∈ S 0 j)
    (st : ∀ t < n, Step (S t) (S (t+1)) (block T))
    (endok : ∀ j, Small (S n j) ε)
    (cap : ∀ t ≤ n, (Fintype.card (L t):ℝ) ≤ W) :
    (T/(1048576*ε))^2 ≤ W := by
  have pt : 0 < T := by rw [hT]; positivity
  have hw : 1 ≤ W := by
    obtain ⟨j,_⟩ := ini
    have : 0 < Fintype.card (L 0) := Fintype.card_pos_iff.mpr ⟨j⟩
    have h : (1:ℝ) ≤ Fintype.card (L 0) := by exact_mod_cast this
    exact h.trans (cap 0 (Nat.zero_le n))
  by_contra! low
  by_cases hlarge : 64 ≤ n
  · exact cap_contradiction hT hlarge he hu hw low S ini st endok cap
  let R := T/(1048576*ε)
  have rr : 0 < R := by unfold R; positivity
  have r1 : 1 < R := by
    change W < R^2 at low
    by_contra! h
    nlinarith
  have reachable (t : ℕ) (ht : t ≤ n) : ∃ i x, x ∈ S t i := by
    induction t with
    | zero => obtain ⟨i,hi⟩ := ini; exact ⟨i,_,hi⟩
    | succ t ih =>
      obtain ⟨i,x,hx⟩ := ih (by omega)
      have hz : Box (block T) (0,0) := by
        simp only [Box,block]
        exact ⟨le_rfl,by positivity,le_rfl,by positivity⟩
      obtain ⟨j,hj⟩ := st t ht i _ hz
      exact ⟨j,_,hj _ hx⟩
  let K := ⌈R⌉₊
  have ku : (K:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one rr.le]
  have kl : R ≤ (K:ℝ) := Nat.le_ceil _
  have smallT : T ≤ 128 := by
    have h : (n:ℝ) ≤ 64 := by exact_mod_cast (show n ≤ 64 by omega)
    linarith
  have short : (K:ℝ)*(3*ε) ≤ 9/(16*T) := by
    apply le_trans (mul_le_mul_of_nonneg_right ku (by positivity : (0:ℝ) ≤ 3*ε))
    unfold R
    field_simp
    nlinarith
  have eq : n-1+1 = n := by omega
  have last : ∀ j, Small (S (n-1+1) j) ε := by rw [eq]; exact endok
  have pack := pack_last (reachable (n-1) (by omega)) (st (n-1) (by omega))
    last (by linarith : 2*ε < 3*ε) (by positivity) short short
  rw [eq] at pack
  have kp : (K:ℝ)*K ≤ Fintype.card (L n) := by exact_mod_cast pack
  change W < R^2 at low
  nlinarith [cap n le_rfl,mul_self_le_mul_self rr.le kl]

theorem lifted_lower {n : ℕ} {T ε W σ : ℝ} (hT : T = 2*n) (hn : 0 < n)
    (he : 0 < ε) (hu : ε ≤ 1/16) (hs : 2*ε ≤ σ)
    {L A : ℕ → Type} [∀ t, Fintype (L t)] [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (S : ∀ t, L t → Set P) (b : ∀ t, L t → A t → Set P)
    (ini : ∃ j, (0,0) ∈ S 0 j)
    (st : ∀ t < n, Step (S t) (S (t+1)) (block T))
    (sp : ∀ t ≤ n, ∀ i, Sparse (S t i) σ ε)
    (hb : ∀ t ≤ n, Bins (S t) (b t) σ)
    (cap : ∀ t ≤ n, (Fintype.card (L t):ℝ)*Fintype.card (A t) ≤ W) :
    (T/(1048576*ε))^2 ≤ W := by
  have ss : 0 ≤ σ := by linarith
  have h0 : ∃ j, (0,0) ∈ lift (S 0) (b 0) σ j := by
    obtain ⟨i,hi⟩ := ini
    obtain ⟨j,hj⟩ := lift_cover (hb 0 (Nat.zero_le n)) ss hi
    exact ⟨(i,j),hj⟩
  apply block_lower (L:=fun t => L t × A t) hT hn he hu
    (fun t => lift (S t) (b t) σ) h0
    (fun t ht => lift_step ss hs (sp t ht.le) (hb t ht.le) (hb (t+1) ht) (st t ht))
    (lift_small hs (sp n le_rfl) (hb n le_rfl))
  simpa only [Fintype.card_prod,Nat.cast_mul] using cap

/- From closed terminal readout intervals to causal, stage-dependent widths.
   A skipped read is represented by an ignored legal receipt. -/
def ReadOK (S : Set P) (a : Bool → Bool) (d : Bool → ℝ → ℝ) (σ ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ q r, |r-axis (a q) x| ≤ σ → |d q r-axis q x| ≤ ε

theorem incident {S : Set P} {a : Bool → Bool} {d : Bool → ℝ → ℝ}
    {σ ε : ℝ} {x y : P} (ok : ReadOK S a d σ ε)
    (hx : x ∈ S) (hy : y ∈ S) (q : Bool)
    (hh : |axis (a q) x-axis (a q) y| ≤ 2*σ) : |axis q x-axis q y| ≤ 2*ε := by
  let r := (axis (a q) x + axis (a q) y) / 2
  have ht := abs_le.mp hh
  have hu : |r-axis (a q) x| ≤ σ := by
    unfold r
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hv : |r-axis (a q) y| ≤ σ := by
    unfold r
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have u := abs_le.mp (ok x hx q r hu)
  have v := abs_le.mp (ok y hy q r hv)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem read_sparse {S : Set P} {a : Bool → Bool} {d : Bool → ℝ → ℝ} {σ ε : ℝ}
    (ok : ReadOK S a d σ ε) : Sparse S σ ε := by
  intro x hx y hy h
  have hh (b : Bool) : |axis b x-axis b y| ≤ 2*σ := by
    cases b
    · exact h.2
    · exact h.1
  exact ⟨incident ok hx hy true (hh _), incident ok hx hy false (hh _)⟩

theorem pre_thin {S : Set P} {b : Bool} {d : Bool → ℝ → ℝ} {σ ε : ℝ}
    (he : ε ≤ σ) (ok : ReadOK S (fun _ => b) d σ ε) : thin S b σ := by
  intro x hx y hy h
  have h1 : |x.1-y.1| ≤ 2*ε := incident ok hx hy true h
  have h2 : |x.2-y.2| ≤ 2*ε := incident ok hx hy false h
  exact ⟨by linarith,by linarith⟩

theorem comp_thin {S : Set P} {d : Bool → ℝ → ℝ} {σ ε : ℝ}
    (he : ε ≤ σ) (ok : ReadOK S Bool.not d σ ε) (b : Bool) : thin S b σ := by
  intro x hx y hy h
  cases b
  · have h1 : |x.1-y.1| ≤ 2*ε := incident ok hx hy true h
    exact ⟨by linarith, h⟩
  · have h2 : |x.2-y.2| ≤ 2*ε := incident ok hx hy false h
    exact ⟨h, by linarith⟩

/-- The zero here is a recentered admissible whole block, not an oracle for
    unknown partial sums. All past histories in one label share this suffix. -/
theorem zero_suffix {L : ℕ → Type} {n : ℕ} {T : ℝ}
    (S : ∀ t, L t → Set P) (hT : 0 < T)
    (st : ∀ t < n, Step (S t) (S (t+1)) (block T)) :
    ∀ t ≤ n, ∀ i, ∃ j, S t i ⊆ S n j := by
  have reach (m : ℕ) (hm : m ≤ n) : ∀ t ≤ m, ∀ i, ∃ j, S t i ⊆ S m j := by
    induction m with
    | zero =>
      intro t ht
      have : t = 0 := by omega
      subst t
      exact fun i => ⟨i,Set.Subset.rfl⟩
    | succ k ih =>
      intro t ht i
      by_cases h : t = k+1
      · subst t; exact ⟨i,Set.Subset.rfl⟩
      obtain ⟨j,hj⟩ := ih (by omega) t (by omega) i
      have hz : Box (block T) (0,0) := by
        simp only [Box,block]
        exact ⟨le_rfl,by positivity,le_rfl,by positivity⟩
      obtain ⟨l,hl⟩ := st k hm j _ hz
      refine ⟨l, fun x hx => ?_⟩
      simpa only [add,add_zero, Prod.mk.eta] using hl x (hj hx)
  exact reach n le_rfl

theorem sparse_suffix {L : ℕ → Type} {n : ℕ} {σ ε : ℝ}
    (S : ∀ t, L t → Set P) (inc : ∀ t ≤ n, ∀ i, ∃ j, S t i ⊆ S n j)
    (last : ∀ j, Sparse (S n j) σ ε) : ∀ t ≤ n, ∀ i, Sparse (S t i) σ ε := by
  intro t ht i x hx y hy hxy
  obtain ⟨j,hj⟩ := inc t ht i
  exact last _ _ (hj hx) _ (hj hy) hxy

/-- Same statement works for preselection with a different legal axis for
    each terminal label, either fixed probe, and complementary sensing. -/
theorem one_axis_lower {n K : ℕ} {T ε W σ : ℝ}
    (hT : T = 2*n) (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1/16) (hs : 2*ε ≤ σ)
    {L : ℕ → Type} [∀ t, Fintype (L t)]
    (S : ∀ t, L t → Set P) (ini : ∃ j, (0,0) ∈ S 0 j)
    (st : ∀ t < n, Step (S t) (S (t+1)) (block T))
    (last : ∀ j, Sparse (S n j) σ ε) (thinlast : ∀ j, ∃ b, thin (S n j) b σ)
    (hk : 0 < K) (lower : ℝ)
    (rang : ∀ j x, x ∈ S n j → ∀ b,
      lower ≤ axis b x ∧ axis b x ≤ lower + (K:ℝ)*(2*σ))
    (cap : ∀ t ≤ n, (Fintype.card (L t):ℝ) ≤ W) :
    (T/(1048576*ε))^2 ≤ W*K := by
  have inc := zero_suffix S (by rw [hT]; positivity) st
  have ex (t : ℕ) (i : L t) : ∃ b : Bool, t ≤ n → thin (S t i) b σ := by
    by_cases ht : t ≤ n
    · obtain ⟨j,hj⟩ := inc t ht i
      obtain ⟨b,hb⟩ := thinlast j
      exact ⟨b,fun _ x hx y hy h => hb x (hj hx) y (hj hy) h⟩
    · exact ⟨true,fun h => False.elim (ht h)⟩
  choose b hb using ex
  have : Nonempty (Fin K) := ⟨⟨0,hk⟩⟩
  apply lifted_lower (A:=fun _ => Fin K) hT hn he hu hs S
    (fun t => single (b t) (fun _ => lower) σ) ini st (sparse_suffix S inc last)
  · intro t ht
    refine single_bins (by linarith) hk (fun i => hb t i ht) ?_
    intro i x hx
    obtain ⟨j,hj⟩ := inc t ht i
    exact rang j x (hj hx) (b t i)
  · intro t ht
    simp only [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (cap t ht) (by positivity)

/-- Allows any axis table depending jointly on terminal label and query. -/
theorem two_axis_lower {n K D : ℕ} {T ε W σ : ℝ}
    (hT : T = 2*n) (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1/16) (hs : 2*ε ≤ σ)
    {L : ℕ → Type} [∀ t, Fintype (L t)]
    (S : ∀ t, L t → Set P) (ini : ∃ j, (0,0) ∈ S 0 j)
    (st : ∀ t < n, Step (S t) (S (t+1)) (block T))
    (last : ∀ j, Sparse (S n j) σ ε)
    (hk : 0 < K) (hd : 0 < D) (a : P)
    (rang : ∀ j x, x ∈ S n j → (a.1 ≤ x.1 ∧ x.1 ≤ a.1+(K:ℝ)*(2*σ)) ∧
      (a.2 ≤ x.2 ∧ x.2 ≤ a.2+(D:ℝ)*(2*σ)))
    (cap : ∀ t ≤ n, (Fintype.card (L t):ℝ) ≤ W) :
    (T/(1048576*ε))^2 ≤ W*(K*(D:ℝ)) := by
  have inc := zero_suffix S (by rw [hT]; positivity) st
  have : Nonempty (Fin K) := ⟨⟨0,hk⟩⟩
  have : Nonempty (Fin D) := ⟨⟨0,hd⟩⟩
  apply lifted_lower (A:=fun _ => Fin K × Fin D) hT hn he hu hs S
    (fun _ => double a σ) ini st (sparse_suffix S inc last)
  · intro t ht
    refine double_bins (by linarith) hk hd ?_
    intro i x hx
    obtain ⟨j,hj⟩ := inc t ht i
    exact rang j x (hj hx)
  · intro t ht
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (cap t ht) (by positivity)

/-- Short edges still confine a whole chain when 2ε > σ. -/
theorem short_chain {S : Set P} {σ ε : ℝ} (sp : Sparse S σ ε)
    {x y : P} (hx : x ∈ S) (he : 0 ≤ ε)
    (h : Relation.ReflTransGen (fun u v => v ∈ S ∧ Near (2*(σ-ε)) u v) x y) :
    Near (2*ε) x y := by
  induction h with
  | refl => exact near_self _ he
  | @tail b c _h hyz ih =>
    apply sp x hx c hyz.1
    constructor
    · linarith [abs_sub_le x.1 b.1 c.1,ih.1,hyz.2.1]
    · linarith [abs_sub_le x.2 b.2 c.2,ih.2,hyz.2.2]

theorem crossover :
    Near 4 (0,0) (3,0) ∧ Near 4 (3,0) (6,0) ∧ ¬ Near 4 (0,0) (6,0) := by
  norm_num [Near]

end RotatingLower
#print axioms RotatingLower.dir_unit
#print axioms RotatingLower.pair_det
#print axioms RotatingLower.square_bound
#print axioms RotatingLower.cramer_bound
#print axioms RotatingLower.pair_word
#print axioms RotatingLower.pair_step
#print axioms RotatingLower.near_symm
#print axioms RotatingLower.near_self
#print axioms RotatingLower.near_add
#print axioms RotatingLower.near_triangle
#print axioms RotatingLower.sparse_trans
#print axioms RotatingLower.lift_cover
#print axioms RotatingLower.lift_small
#print axioms RotatingLower.lift_step
#print axioms RotatingLower.slot_cover
#print axioms RotatingLower.slot_dist
#print axioms RotatingLower.single_bins
#print axioms RotatingLower.double_bins
#print axioms RotatingLower.track_start
#print axioms RotatingLower.track_end
#print axioms RotatingLower.track_shift
#print axioms RotatingLower.track_idle
#print axioms RotatingLower.track_gain
#print axioms RotatingLower.potential_step
#print axioms RotatingLower.finite_test
#print axioms RotatingLower.lifted_test
#print axioms RotatingLower.grid_gap
#print axioms RotatingLower.grid_sep
#print axioms RotatingLower.fraction_room
#print axioms RotatingLower.grid_room
#print axioms RotatingLower.net_added
#print axioms RotatingLower.net_zero
#print axioms RotatingLower.fine_constant
#print axioms RotatingLower.many_constant
#print axioms RotatingLower.selected_cuts
#print axioms RotatingLower.pack_last
#print axioms RotatingLower.cap_contradiction
#print axioms RotatingLower.block_lower
#print axioms RotatingLower.lifted_lower
#print axioms RotatingLower.incident
#print axioms RotatingLower.read_sparse
#print axioms RotatingLower.pre_thin
#print axioms RotatingLower.comp_thin
#print axioms RotatingLower.zero_suffix
#print axioms RotatingLower.sparse_suffix
#print axioms RotatingLower.one_axis_lower
#print axioms RotatingLower.two_axis_lower
#print axioms RotatingLower.short_chain
#print axioms RotatingLower.crossover
