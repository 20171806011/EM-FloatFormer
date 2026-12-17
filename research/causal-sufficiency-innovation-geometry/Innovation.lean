import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
A deterministic lock-after-read scalar tracking model.
Closed hulls need not be actual fibers. The proofs use only ordered-field
inequalities, so they apply to arbitrary real fibers admitting these hulls.
-/
namespace Innovation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {I : Type*}

def clip (x : R) := min 1 (max 0 x)

def physical (a x u : R) := clip (a*x+u)

def legal (η u y : R) : Prop := -1 ≤ u ∧ u ≤ 1 ∧ |y-u| ≤ η

def spread (a η w : R) := min 1 (a*w+2*η)

def next (L : R) (M : ℕ) := L + (1-L)/(M:R)

structure Hull (S : Set R) (l r : R) : Prop where
  nonneg : 0 ≤ l
  ordered : l ≤ r
  bounded : r ≤ 1
  contains : ∀ x ∈ S, l ≤ x ∧ x ≤ r
  approachL : ∀ δ : R, 0 < δ → ∃ x ∈ S, x < l+δ
  approachR : ∀ δ : R, 0 < δ → ∃ x ∈ S, r-δ < x

theorem clip_bounds (x : R) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

omit [IsStrictOrderedRing R] in
theorem clip_mono {x y : R} (h : x ≤ y) : clip x ≤ clip y :=
  min_le_min_left _ (max_le_max le_rfl h)

theorem clip_short {x y : R} (h : x ≤ y) : clip y - clip x ≤ y-x := by
  unfold clip
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx, min_eq_right zero_le_one]
    have hm := min_le_right (1:R) (max 0 y)
    have ha : max 0 y ≤ y-x := max_le (by linarith) (by linarith)
    linarith
  · rw [max_eq_right hx, max_eq_right (hx.trans h)]
    rcases le_total x 1 with hh|hh
    · rw [min_eq_right hh]
      linarith [min_le_right (1:R) y]
    · rw [min_eq_left hh, min_eq_left (hh.trans h)]
      linarith

theorem spread_bounds {a η w : R} (ha : 0 ≤ a) (he : 0 ≤ η) (hw : 0 ≤ w) :
    0 ≤ spread a η w ∧ spread a η w ≤ 1 := by
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem spread_mono {a η w v : R} (ha : 0 ≤ a) (h : w ≤ v) :
    spread a η w ≤ spread a η v :=
  min_le_min_left _ (add_le_add_left (mul_le_mul_of_nonneg_left h ha) _)

theorem report_envelope {a η l r x u y : R} (ha : 0 ≤ a)
    (hx : l ≤ x ∧ x ≤ r) (hy : legal η u y) :
    clip (a*l+y-η) ≤ physical a x u ∧ physical a x u ≤ clip (a*r+y+η) ∧
    clip (a*r+y+η) - clip (a*l+y-η) ≤ spread a η (r-l) := by
  obtain ⟨_,_,e⟩ := hy
  rw [abs_le] at e
  have lo := mul_le_mul_of_nonneg_left hx.1 ha
  have hi := mul_le_mul_of_nonneg_left hx.2 ha
  refine ⟨clip_mono (by linarith), clip_mono (by linarith), le_min ?_ ?_⟩
  · linarith [(clip_bounds (a*l+y-η)).1,(clip_bounds (a*r+y+η)).2]
  · linarith [clip_short (show a*l+y-η ≤ a*r+y+η by linarith)]

-- One report can realize both endpoint limits even if the original
-- support is disconnected and neither endpoint is attained.
theorem shift_witness {S : Set R} {l r a η s L : R}
    (hs : Hull S l r) (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ η)
    (hL : L = spread a η (r-l)) (h0 : 0 ≤ s) (h1 : s ≤ 1-L) :
    ∃ y : R, ∀ b c : R,
      (∀ x ∈ S, ∀ u, legal η u y → b ≤ physical a x u ∧ physical a x u ≤ c) →
      b ≤ s ∧ s+L ≤ c := by
  have lr := hs.ordered
  have rl : a*(r-l) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr lr) ha').trans
      (by linarith [hs.nonneg, hs.bounded])
  have low : a*(r-l) ≤ L := by
    rw [hL]
    exact le_min rl (by linarith)
  have high : L ≤ a*(r-l)+2*η := by rw [hL]; exact min_le_right _ _
  have aln := mul_nonneg ha hs.nonneg
  have arn := mul_nonneg ha (hs.nonneg.trans lr)
  have ar1 := (mul_le_of_le_one_left (hs.nonneg.trans lr) ha').trans hs.bounded
  have al1 := (mul_le_mul_of_nonneg_left lr ha).trans ar1
  let ul := s-a*l
  let ur := s+L-a*r
  let y := (ul+ur)/2
  have hl : legal η ul y := by
    unfold legal y ul ur
    rw [abs_le]
    have hL0 := mul_nonneg ha (sub_nonneg.mpr lr)
    refine ⟨by linarith, by linarith, by constructor <;> linarith⟩
  have hr : legal η ur y := by
    unfold legal y ul ur
    rw [abs_le]
    have hL0 := mul_nonneg ha (sub_nonneg.mpr lr)
    refine ⟨by linarith, by linarith, by constructor <;> linarith⟩
  refine ⟨y, ?_⟩
  intro b c hbc
  constructor
  · by_contra! h
    obtain ⟨x,hx,hlt⟩ := hs.approachL (b-s) (by linarith)
    have hax := mul_le_of_le_one_left (sub_nonneg.mpr (hs.contains x hx).1) ha'
    have hi := (hbc x hx ul hl).1
    have hh : max 0 (a*x+ul) < b := by
      unfold ul
      exact max_lt (by linarith) (by linarith)
    exact (not_lt_of_ge hi) ((min_le_right _ _).trans_lt hh)
  · by_contra! h
    obtain ⟨x,hx,hgt⟩ := hs.approachR (s+L-c) (by linarith)
    have hax := mul_le_of_le_one_left (sub_nonneg.mpr (hs.contains x hx).2) ha'
    have hi := (hbc x hx ur hr).2
    have hh : c < a*x+ur := by unfold ur; linarith
    exact (not_lt_of_ge hi) (lt_min (by linarith) (hh.trans_le (le_max_right _ _)))

def covers (F : Finset I) (b c : I → R) (L : R) : Prop :=
  ∀ s : R, 0 ≤ s → s ≤ 1-L → ∃ i ∈ F, b i ≤ s ∧ s+L ≤ c i

theorem causal_cover {S : Set R} {l r a η : R}
    (hs : Hull S l r) (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ η)
    (F : Finset I) (b c : I → R) (update : R → I)
    (hw : ∀ y, update y ∈ F)
    (hr : ∀ x ∈ S, ∀ u y, legal η u y →
      b (update y) ≤ physical a x u ∧ physical a x u ≤ c (update y)) :
    covers F b c (spread a η (r-l)) := by
  intro s h0 h1
  obtain ⟨y,hy⟩ := shift_witness hs ha ha' he rfl h0 h1
  exact ⟨update y, hw y, hy _ _ (fun x hx u h => hr x hx u y h)⟩

-- Length lower bound without any measure or measurability hypotheses.
theorem segment_sum (F : Finset I) (b c : I → R) (a z : R) (haz : a ≤ z)
    (hc : ∀ s, a ≤ s → s ≤ z → ∃ i ∈ F, b i ≤ s ∧ s ≤ c i) :
    z-a ≤ ∑ i ∈ F, max (c i-b i) 0 := by
  classical
  induction F using Finset.strongInductionOn generalizing a
  · rename_i F ih
    obtain ⟨i,hi,hb,hc'⟩ := hc a le_rfl haz
    let total := ∑ j ∈ F.erase i, max (c j-b j) 0
    have nt : 0 ≤ total := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    have rem : z-c i ≤ total := by
      by_contra! lt
      let u := (c i+z-total)/2
      have cu : c i < u := by unfold u; linarith
      have uz : u ≤ z := by unfold u; linarith
      have hrec : z-u ≤ total := by
        apply ih (F.erase i) (Finset.erase_ssubset hi) u uz
        intro x hx hz
        obtain ⟨j,hj,hbj,hcj⟩ := hc x (hc'.trans (cu.le.trans hx)) hz
        have ne : j ≠ i := by intro hji; subst j; linarith
        exact ⟨j, Finset.mem_erase.mpr ⟨ne,hj⟩, hbj,hcj⟩
      unfold u at hrec
      linarith
    rw [← Finset.sum_erase_add F (fun j => max (c j-b j) 0) hi]
    change z-a ≤ total + max (c i-b i) 0
    linarith [le_max_left (c i-b i) 0]

theorem placement_sum {F : Finset I} {b c : I → R} {L : R}
    (hL : L ≤ 1) (hc : covers F b c L) :
    1-L ≤ ∑ i ∈ F, max (c i-L-b i) 0 := by
  have hh := segment_sum F b (fun i => c i-L) 0 (1-L) (by linarith) (by
    intro s h0 h1
    obtain ⟨i,hi,hb,hz⟩ := hc s h0 h1
    exact ⟨i,hi,hb,by linarith⟩)
  simpa using hh

theorem fanout_bound {F : Finset I} {b c : I → R} {L E : R}
    (hL : L ≤ 1) (hc : covers F b c L) (hw : ∀ i ∈ F, c i-b i ≤ E) :
    next L F.card ≤ E := by
  obtain ⟨i,hi,hb,hz⟩ := hc 0 le_rfl (by linarith)
  have el : L ≤ E := by linarith [hw i hi]
  have hp : 0 < (F.card:R) := by exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩)
  have hs := placement_sum hL hc
  have hle : (∑ i ∈ F, max (c i-L-b i) 0) ≤ ∑ _ ∈ F, (E-L) :=
    Finset.sum_le_sum (fun j hj => max_le (by linarith [hw j hj]) (by linarith))
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  unfold next
  have hh : (1-L)/(F.card:R) ≤ E-L := by rw [div_le_iff₀ hp]; linarith
  linarith

theorem causal_lower {S : Set R} {l r a η E : R}
    (hs : Hull S l r) (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ η)
    (F : Finset I) (b c : I → R) (update : R → I)
    (hw : ∀ y, update y ∈ F)
    (hr : ∀ x ∈ S, ∀ u y, legal η u y →
      b (update y) ≤ physical a x u ∧ physical a x u ≤ c (update y))
    (he' : ∀ i ∈ F, c i-b i ≤ E) :
    next (spread a η (r-l)) F.card ≤ E :=
  fanout_bound (min_le_left _ _) (causal_cover hs ha ha' he F b c update hw hr) he'

theorem bins {M : ℕ} {d s : R} (hm : 0 < M)
    (hs : 0 ≤ s) (he : s ≤ M*d) :
    ∃ i : ℕ, i < M ∧ (i:R)*d ≤ s ∧ s ≤ i*d+d := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at he
    by_cases h : (M:R)*d ≤ s
    · exact ⟨M,by omega,h,he⟩
    · have hh : 0 < M := by
        by_contra! hz
        have : M = 0 := by omega
        simp [this,hs] at h
      obtain ⟨i,hi,hl,hu⟩ := ih hh (by linarith)
      exact ⟨i,by omega,hl,hu⟩

def left (L : R) (M i : ℕ) := (i:R)*((1-L)/(M:R))

theorem choose_cell {M : ℕ} {L l r : R} (hm : 0 < M) (hL : L ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hw : r-l ≤ L) :
    ∃ i : ℕ, i < M ∧ left L M i ≤ l ∧ r ≤ left L M i + next L M := by
  let d := (1-L)/(M:R)
  have hp : (0:R) < M := by exact_mod_cast hm
  have he : (M:R)*d = 1-L := by unfold d; field_simp
  let s := min l (1-L)
  have hn : 0 ≤ s := le_min hl (by linarith)
  have hh : s ≤ (M:R)*d := by rw [he]; exact min_le_right _ _
  have ha : r-L ≤ s := le_min (by linarith) (by linarith)
  obtain ⟨i,hi,hb,hc⟩ := bins hm hn hh
  refine ⟨i,hi,hb.trans (min_le_left _ _),?_⟩
  change r ≤ (i:R)*d+(L+d)
  linarith

-- The index is chosen from the old interval and the report, not from x or u.
theorem causal_upper {a η l r W : R} {M : ℕ}
    (ha : 0 ≤ a) (he : 0 ≤ η) (h : l ≤ r) (hw : r-l ≤ W)
    (hm : 0 < M) (y : R) :
    let L := spread a η W
    ∃ i : ℕ, i < M ∧ ∀ x u, l ≤ x → x ≤ r → legal η u y →
      left L M i ≤ physical a x u ∧ physical a x u ≤ left L M i + next L M := by
  have hle : clip (a*r+y+η) - clip (a*l+y-η) ≤ spread a η W := by
    apply le_trans _ (spread_mono ha hw)
    apply le_min
    · linarith [(clip_bounds (a*l+y-η)).1,(clip_bounds (a*r+y+η)).2]
    · have hmul := mul_le_mul_of_nonneg_left h ha
      linarith [clip_short (show a*l+y-η ≤ a*r+y+η by linarith)]
  obtain ⟨i,hi,hb,hc⟩ := choose_cell hm (min_le_left _ _)
    (clip_bounds (a*l+y-η)).1 (clip_bounds (a*r+y+η)).2 hle
  refine ⟨i,hi,?_⟩
  intro x u hx hx' hy
  obtain ⟨hl,hr,_⟩ := report_envelope ha ⟨hx,hx'⟩ hy
  exact ⟨hb.trans hl,hr.trans hc⟩

theorem next_mono {s t : R} {M : ℕ} (hm : 0 < M) (h : s ≤ t) :
    next s M ≤ next t M := by
  have hp : (0:R) < M := by exact_mod_cast hm
  have h1 : (1:R) ≤ M := by exact_mod_cast hm
  have hh := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)
  apply le_of_mul_le_mul_left _ hp
  unfold next
  field_simp
  linarith

theorem midpoint_error {l r x : R} (h : l ≤ x ∧ x ≤ r) :
    |x-(l+r)/2| ≤ (r-l)/2 := by
  rw [abs_le]
  constructor <;> linarith

theorem forced_width {s t b e : R} (hs : |s-b| ≤ e) (ht : |t-b| ≤ e) :
    t-s ≤ 2*e := by
  rw [abs_le] at hs ht
  linarith

def widths (a η : ℕ → R) (M : ℕ → ℕ) : ℕ → R
  | 0 => 1/(M 0:R)
  | t+1 => next (spread (a t) (η t) (widths a η M t)) (M (t+1))

theorem trajectory_lower
    (a η W : ℕ → R) (M : ℕ → ℕ)
    (ha : ∀ t, 0 ≤ a t) (hm : ∀ t, 0 < M t)
    (init : 1/(M 0:R) ≤ W 0)
    (hl : ∀ t, next (spread (a t) (η t) (W t)) (M (t+1)) ≤ W (t+1))
    (t : ℕ) : widths a η M t ≤ W t := by
  induction t with
  | zero => exact init
  | succ t ih =>
    rw [widths]
    exact (next_mono (hm _) (spread_mono (ha t) ih)).trans (hl t)

-- Saturation-free invariant test and noncontracting accumulation identity.
theorem stationary_test {a η E : R} {M : ℕ}
    (hm : 0 < M) (he : a*E+2*η ≤ 1) :
    next (spread a η E) M ≤ E ↔
      1-E ≤ ((M:R)-1)*(E*(1-a)-2*η) := by
  have hp : (0:R) < M := by exact_mod_cast hm
  unfold next spread
  rw [min_eq_right he, ← le_sub_iff_add_le']
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem integrator (M t : ℕ) (hm : 0 < M) :
    widths (fun _ => (1:R)) (fun _ => 0) (fun _ => M) t =
    1-(1-1/(M:R))^(t+1) := by
  have hp : (0:R) < M := by exact_mod_cast hm
  have h1 : (1:R) ≤ M := by exact_mod_cast hm
  have hpos : 0 ≤ 1-1/(M:R) := by
    rw [sub_nonneg,div_le_iff₀ hp]
    linarith
  induction t with
  | zero => simp [widths]
  | succ t ih =>
    rw [widths, ih]
    simp only [spread, mul_zero, add_zero, one_mul, next]
    rw [min_eq_right (by linarith [pow_nonneg hpos (t+1)] :
      1-(1-1/(M:R))^(t+1) ≤ 1), pow_succ _ (t+1)]
    ring

-- The same interval coverage forces *every* child width near saturation.
theorem every_child {F : Finset I} {b c : I → R} {L E : R}
    (hL : L ≤ 1) (hel : L ≤ E) (hc : covers F b c L)
    (hw : ∀ i ∈ F, c i-b i ≤ E)
    (ht : (F.card:R)*(E-L)-(1-L) < E-L) (i : I) (hi : i ∈ F) :
    E-(c i-b i) ≤ (F.card:R)*(E-L)-(1-L) := by
  classical
  have hs := placement_sum hL hc
  rw [← Finset.sum_erase_add F (fun j => max (c j-L-b j) 0) hi] at hs
  have hle : (∑ j ∈ F.erase i, max (c j-L-b j) 0) ≤ ∑ _ ∈ F.erase i, (E-L) := by
    apply Finset.sum_le_sum
    intro j hj
    exact max_le (by linarith [hw j (Finset.mem_erase.mp hj).2]) (by linarith)
  have hk : 1 ≤ F.card := Finset.card_pos.mpr ⟨i,hi⟩
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
    Nat.cast_sub hk, Nat.cast_one] at hle
  rcases le_total 0 (c i-L-b i) with h|h
  · rw [max_eq_left h] at hs
    linarith
  · rw [max_eq_right h] at hs
    linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pressure_slack (D E a η v : R) :
    D*(E-(a*v+2*η))-(1-(a*v+2*η)) =
      D*(E-(a*E+2*η))-(1-(a*E+2*η)) + (D-1)*a*(E-v) := by ring

theorem distinct_colors {s t b c L E : R} (hs : b ≤ s) (ht : t+L ≤ c)
    (sep : E-L < t-s) (hw : c-b ≤ E) : False := by linarith

-- Exact arithmetic for the two-coordinate six-label example.
theorem six_bound :
    (5:ℚ) < (177/79)^2 ∧ (177/79:ℚ)^2 < 6 ∧
    (1 - 19/20*(790/839:ℚ)) / ((790/839:ℚ)*(1 - 19/20)) = 177/79 ∧
    next ((19/20:ℚ)*(780/839)) 2 = 790/839 ∧
    next ((19/20:ℚ)*(790/839)) 3 = 780/839 := by
  norm_num [next]

-- In a two-bit, one-flip register a parent bans just its antipode.
-- P below is the set of banned words, not the set of parents itself.
theorem endpoint_classes [DecidableEq I] (P L : Finset I)
    (hp : P.Nonempty) (hs : ∀ p ∈ P, ∃ i ∈ L, i ≠ p) :
    2 ≤ L.card + (L \ P).card := by
  by_cases hl : 2 ≤ L.card
  · omega
  obtain ⟨p, hp'⟩ := hp
  obtain ⟨i, hi, _⟩ := hs p hp'
  have hh : 0 < L.card := Finset.card_pos.mpr ⟨i,hi⟩
  have h1 : L.card = 1 := by omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
  have dis : Disjoint L P := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,hne⟩ := hs x hx'
    rw [hj,Finset.mem_singleton] at hx hy
    exact hne (hy.trans hx.symm)
  rw [Finset.sdiff_eq_self_of_disjoint dis]
  omega

theorem two_bit_growth [DecidableEq I] [Fintype I] (hc : Fintype.card I = 4)
    (P L H : Finset I) (hp : P.Nonempty) (hd : Disjoint L H)
    (hl : ∀ p ∈ P, ∃ i ∈ L, i ≠ p)
    (hh : ∀ p ∈ P, ∃ i ∈ H, i ≠ p) :
    P.card ≤ (L ∪ H).card := by
  have a := endpoint_classes P L hp hl
  have b := endpoint_classes P H hp hh
  have d : Disjoint (L \ P) (H \ P) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd
  have hle : (L ∪ H) \ P ⊆ Finset.univ \ P :=
    fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  have g := Finset.card_le_card hle
  rw [Finset.union_sdiff_distrib,Finset.card_union_of_disjoint d] at g
  have z := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
  rw [Finset.card_univ,hc] at z
  rw [Finset.card_union_of_disjoint hd]
  omega

theorem two_bit_stable [DecidableEq I] [Fintype I] (hc : Fintype.card I = 4)
    (P L H C : Finset I) (hp : P.Nonempty) (hd : Disjoint L H)
    (hl : ∀ p ∈ P, ∃ i ∈ L, i ≠ p)
    (hh : ∀ p ∈ P, ∃ i ∈ H, i ≠ p)
    (hs : L ∪ H ⊆ C) (eq : C.card = P.card) :
    L ∪ H = C :=
  Finset.eq_of_subset_of_card_le hs (eq.le.trans (two_bit_growth hc P L H hp hd hl hh))

theorem endpoint_lower {F : Finset I} {b c : I → R} {L E : R}
    (hl : L ≤ 1) (hs : covers F b c L) (hw : ∀ i ∈ F, c i-b i ≤ E)
    (he : ∀ i ∈ F, b i = 0 ∨ c i = 1) : next L 2 ≤ E := by
  obtain ⟨i,hi,hb,hc⟩ := hs ((1-L)/2) (by linarith) (by linarith)
  have h := hw i hi
  unfold next
  rw [Nat.cast_ofNat]
  rcases he i hi with h|h <;> linarith

-- One addressable physical bit per nonzero column of an exponent-two group.
theorem syndrome_step {G : Type*} [DecidableEq G] [AddCommGroup G]
    (htwo : ∀ x : G, x+x=0) (S : Finset G) (hs : 0 ∉ S) (goal : G) :
    ∃ T : Finset G, 0 ∉ T ∧ (∑ x ∈ T, x) = goal ∧
      (T = S ∨ (∃ x ≠ (0:G), T = insert x S) ∨ ∃ x ≠ (0:G), T = S.erase x) := by
  let d := goal - ∑ x ∈ S, x
  have hd : d + (∑ x ∈ S, x) = goal := sub_add_cancel _ _
  by_cases h0 : d = 0
  · rw [h0,zero_add] at hd
    exact ⟨S, hs, hd, Or.inl rfl⟩
  by_cases h : d ∈ S
  · have hsum := Finset.sum_erase_add S (fun x => x) h
    have he : (∑ x ∈ S.erase d, x) = goal := by
      rw [← hd, ← hsum, add_comm d, add_assoc, htwo, add_zero]
    exact ⟨S.erase d, fun hn => hs (Finset.mem_erase.mp hn).2, he,
      Or.inr (Or.inr ⟨d,h0,rfl⟩)⟩
  · have hsum : (∑ x ∈ insert d S, x) = goal := by rw [Finset.sum_insert h]; exact hd
    exact ⟨insert d S, fun hn => (Finset.mem_insert.mp hn).elim
      (fun hh => h0 hh.symm) hs, hsum, Or.inr (Or.inl ⟨d,h0,rfl⟩)⟩

-- A common marker coloring, not a different color table at each parent.
theorem coloring_from_markers {K : Type*} [Nonempty K]
    (F : I → Finset I) (b c : I → R) (mark : K → R) (E l : R)
    (width : ∀ i, c i-b i ≤ E)
    (separate : ∀ j k, j ≠ k → E-l < mark j-mark k ∨ E-l < mark k-mark j)
    (hit : ∀ i k, ∃ t ∈ F i, b t ≤ mark k ∧ mark k+l ≤ c t) :
    ∃ color : I → K, ∀ i k, ∃ t ∈ F i, color t = k := by
  classical
  let fits (t : I) (k : K) := b t ≤ mark k ∧ mark k+l ≤ c t
  let color (t : I) := if h : ∃ k, fits t k then Classical.choose h else Classical.arbitrary K
  refine ⟨color,?_⟩
  intro i k
  obtain ⟨t,ht,hb,hc⟩ := hit i k
  refine ⟨t,ht,?_⟩
  have h : ∃ k, fits t k := ⟨k,hb,hc⟩
  have hs : fits t (color t) := by
    unfold color
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  by_contra hne
  rcases separate _ _ hne with a|a
  · exact distinct_colors hb hs.2 a (width t)
  · exact distinct_colors hs.1 hc a (width t)

-- Two-coordinate specialization of the resource-drift argument.
theorem joint_drift {x y p q g h u v k : R} (hg : 0 < g) (hh : 0 < h)
    (hp : p ≤ u) (hq : q ≤ v)
    (hx : x-p ≤ g) (hy : y-q ≤ h)
    (hk : 0 < k) (hc : k^2 ≤ (u-p)/g * ((v-q)/h)) :
    2*(k-1) ≤ (u-x)/g + (v-y)/h := by
  have a : 0 ≤ (u-p)/g := div_nonneg (by linarith) hg.le
  have b : 0 ≤ (v-q)/h := div_nonneg (by linarith) hh.le
  have d : 2*k ≤ (u-p)/g + (v-q)/h := by
    by_contra! lt
    have hsq := mul_pos (sub_pos.mpr lt) (show 0 < 2*k+((u-p)/g+(v-q)/h) by linarith)
    nlinarith [sq_nonneg ((u-p)/g-(v-q)/h)]
  have h1 : (x-p)/g ≤ 1 := by rw [div_le_iff₀ hg]; linarith
  have h2 : (y-q)/h ≤ 1 := by rw [div_le_iff₀ hh]; linarith
  rw [sub_div] at h1 h2
  rw [sub_div, sub_div] at d ⊢
  linarith

/-- Exact one-step lifting criterion for an arbitrary family of old fibers.
There is ONE common output table. The update is a function only of the old
label and the available report, and must work for every hidden realization. -/
theorem exact_family {J : Type*} (S : J → Set R) (l r : J → R) {W a η ε : R} {M : ℕ}
    (hs : ∀ j, Hull (S j) (l j) (r j)) (hb : ∀ j, r j-l j ≤ W)
    (ht : ∃ j, r j-l j = W) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 ≤ η) (hm : 0 < M) :
    (∃ (output : Fin M → R) (update : J → R → Fin M),
      ∀ j, ∀ x ∈ S j, ∀ u y, legal η u y →
        |physical a x u - output (update j y)| ≤ ε) ↔
      next (spread a η W) M ≤ 2*ε := by
  constructor
  · rintro ⟨out,up,ok⟩
    obtain ⟨j,hj⟩ := ht
    have lo := causal_lower (hs j) ha ha' he Finset.univ
      (fun i => out i-ε) (fun i => out i+ε) (up j)
      (fun _ => Finset.mem_univ _) (E := 2*ε)
      (by
        intro x hx u y h
        have good := abs_le.mp (ok j x hx u y h)
        constructor <;> linarith)
      (by intro i hi; linarith)
    rwa [hj,Finset.card_univ,Fintype.card_fin] at lo
  · intro hwidth
    let L := spread a η W
    have good (j : J) (y : R) := causal_upper ha he (hs j).ordered (hb j) hm y
    let up (j : J) (y : R) : Fin M :=
      ⟨Classical.choose (good j y),(Classical.choose_spec (good j y)).1⟩
    refine ⟨fun i => (left L M i.val+(left L M i.val+next L M))/2, up, ?_⟩
    intro j x hx u y hy
    obtain ⟨l0,h0⟩ := (hs j).contains x hx
    have h := (Classical.choose_spec (good j y)).2 x u l0 h0 hy
    apply (midpoint_error h).trans
    linarith

theorem one_step_growth {a η E v B : R} {M : ℕ}
    (hm : 0 < M) (he : a*v+2*η ≤ 1)
    (lower : next (spread a η v) M ≤ B) :
    ((M:R) - ((M:R)-1)*a)*(E-v) ≤
    (M:R)*(B-v) + ((M:R)*(E-(a*E+2*η))-(1-(a*E+2*η))) := by
  have h0 : (0:R) < M := by exact_mod_cast hm
  unfold next spread at lower
  rw [min_eq_right he, ← le_sub_iff_add_le', div_le_iff₀ h0] at lower
  linarith

#print axioms clip_bounds
#print axioms clip_mono
#print axioms clip_short
#print axioms spread_bounds
#print axioms spread_mono
#print axioms report_envelope
#print axioms shift_witness
#print axioms causal_cover
#print axioms segment_sum
#print axioms placement_sum
#print axioms fanout_bound
#print axioms causal_lower
#print axioms bins
#print axioms choose_cell
#print axioms causal_upper
#print axioms next_mono
#print axioms midpoint_error
#print axioms forced_width
#print axioms trajectory_lower
#print axioms stationary_test
#print axioms integrator
#print axioms every_child
#print axioms pressure_slack
#print axioms distinct_colors
#print axioms six_bound
#print axioms endpoint_classes
#print axioms two_bit_growth
#print axioms two_bit_stable
#print axioms endpoint_lower
#print axioms syndrome_step
#print axioms coloring_from_markers
#print axioms joint_drift
#print axioms exact_family
#print axioms one_step_growth

end Innovation
