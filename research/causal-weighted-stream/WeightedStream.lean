import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/- Weighted streaming under arbitrary deterministic real-state partitions.
No measurability of the encoders, or of selected predecessor fibers, is used. -/

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace WeightedStream

def ramp (h a c : ℝ) : ℝ → ℝ :=
  (Ioc (c - h/a) c).indicator (fun x => h + (x-c)*a)

theorem ramp_nonneg {h a c x : ℝ} (ha : 0 < a) : 0 ≤ ramp h a c x := by
  unfold ramp
  by_cases h₀ : x ∈ Ioc (c-h/a) c
  · rw [indicator_of_mem h₀]
    have f : c-x < h/a := by linarith [h₀.1]
    linarith [(lt_div_iff₀ ha).mp f]
  · rw [indicator_of_notMem h₀]

theorem ramp_lower {h a c x : ℝ} (ha : 0 < a) (hxc : x ≤ c) :
    h + (x-c)*a ≤ ramp h a c x := by
  unfold ramp
  by_cases h₀ : x ∈ Ioc (c-h/a) c
  · rw [indicator_of_mem h₀]
  · rw [indicator_of_notMem h₀]
    have hb : h/a ≤ c-x := by
      by_contra! h
      exact h₀ ⟨by linarith, hxc⟩
    linarith [(div_le_iff₀ ha).mp hb]

theorem ramp_integrable (h a c : ℝ) : Integrable (ramp h a c) := by
  have hc : Continuous (fun x : ℝ => h + (x - c)*a) :=
    continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  exact (integrable_indicator_iff measurableSet_Ioc).mpr hc.integrableOn_Ioc

theorem ramp_integral {h a : ℝ} (hh : 0 ≤ h) (ha : 0 < a) (c : ℝ) :
    (∫ s, ramp h a c s) = h^2/(2*a) := by
  have hab : c - h/a ≤ c := sub_le_self _ (div_nonneg hh ha.le)
  unfold ramp
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
  have hi : Continuous (fun x : ℝ => (x-c)*a) :=
    (continuous_id.sub continuous_const).mul continuous_const
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const]
  simp only [smul_eq_mul, integral_id]
  field_simp
  ring

abbrev unit : Set ℝ := Ioc 0 1

theorem ramp_unit {h a : ℝ} (hh : 0 ≤ h) (ha : 0 < a) (c : ℝ) :
    (∫ s in unit, ramp h a c s) ≤ h^2/(2*a) := by
  rw [← ramp_integral hh ha c]
  exact setIntegral_le_integral (ramp_integrable _ _ _) (Filter.Eventually.of_forall fun _ => ramp_nonneg ha)

theorem unit_const (z : ℝ) : (∫ _ in unit, z) = z := by
  simp [unit, Real.volume_real_Ioc]

def harm (p A : ℝ) (m : ℕ) : ℝ := p*A / (A + m*p)

theorem harm_bound {p A : ℝ} (hp : 0 < p) (hA : 0 < A) (m : ℕ) :
    min p (A / (m+1 : ℝ)) / 2 ≤ harm p A m := by
  let X := min p (A / (m+1 : ℝ))
  have hx : X ≤ p := min_le_left _ _
  have hxx : X * ((m:ℝ)+1) ≤ A := (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp (min_le_right _ _)
  have hn : 0 ≤ X := by unfold X; positivity
  have hm : X * (m:ℝ) ≤ A := by linarith
  unfold harm
  apply (le_div_iff₀ (by positivity : 0 < A + (m:ℝ)*p)).mpr
  change X / 2 * _ ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hx hA.le, mul_le_mul_of_nonneg_right hm hp.le]

def gain {m : ℕ} (p A : ℝ) (c : Fin m → ℝ) (s : ℝ) : ℝ :=
  let h := harm p A m
  h - ramp h p 1 s - ∑ i, ramp h A (c i) s

theorem gain_integrable {m : ℕ} (p A : ℝ) (c : Fin m → ℝ) :
    IntegrableOn (gain p A c) unit := by
  have hk : IntegrableOn (fun _ : ℝ => harm p A m) unit :=
    continuous_const.integrableOn_Ioc
  exact (hk.sub (ramp_integrable _ _ _).integrableOn).sub
    (integrable_finsetSum Finset.univ (fun _ _ => (ramp_integrable _ _ _).integrableOn))

theorem gain_integral {m : ℕ} {p A : ℝ} (hp : 0 < p) (hA : 0 < A) (c : Fin m → ℝ) :
    harm p A m / 2 ≤ ∫ s in unit, gain p A c s := by
  let h := harm p A m
  have hh : 0 ≤ h := by unfold h harm; positivity
  have hk : IntegrableOn (fun _ : ℝ => h) unit := continuous_const.integrableOn_Ioc
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)), IntegrableOn (ramp h A (c i)) unit :=
    fun i _ => (ramp_integrable _ _ _).integrableOn
  have hu : IntegrableOn (ramp h p 1) unit := (ramp_integrable _ _ _).integrableOn
  change h / 2 ≤ ∫ s in unit, (h - ramp h p 1 s - ∑ i, ramp h A (c i) s)
  have hs : IntegrableOn (fun s => h - ramp h p 1 s) unit := hk.sub hu
  rw [integral_sub hs (integrable_finsetSum Finset.univ hi), integral_sub hk hu,
      unit_const, integral_finsetSum Finset.univ hi]
  have hsum : (∑ i : Fin m, ∫ s in unit, ramp h A (c i) s) ≤ (m:ℝ) * (h^2/(2*A)) := by
    calc
      _ ≤ ∑ _ : Fin m, h^2/(2*A) := Finset.sum_le_sum (fun i _ => ramp_unit hh hA (c i))
      _ = _ := by simp
  have halg : h - h^2/(2*p) - (m:ℝ)*(h^2/(2*A)) = h/2 := by
    unfold h harm
    have hd : 0 < A + (m:ℝ)*p := by positivity
    field_simp
    ring
  linarith [ramp_unit hh hp 1]

theorem gain_limits {m : ℕ} {p A s : ℝ} (hp : 0 < p) (hA : 0 < A) (c : Fin m → ℝ)
    (hs : s ≤ 1) : gain p A c s ≤ (1 - s)*p ∧
      ∀ i, s ≤ c i → gain p A c s ≤ (c i - s)*A := by
  let h := harm p A m
  let q := fun i => ramp h A (c i) s
  have hq : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ q i := fun i _ => ramp_nonneg hA
  change h - ramp h p 1 s - ∑ i, q i ≤ _ ∧ ∀ i, _ → h - ramp h p 1 s - ∑ i, q i ≤ _
  constructor
  · linarith [ramp_lower (h := h) hp hs, Finset.sum_nonneg hq]
  · intro i hi
    have hqi : h + (s-c i)*A ≤ q i := ramp_lower hA hi
    have hri : 0 ≤ ramp h p 1 s := ramp_nonneg hp
    linarith [Finset.single_le_sum hq (Finset.mem_univ i)]

abbrev Intervals := Set (ℝ × ℝ)

def move (X Y : Intervals) (p : ℝ) : Prop :=
  ∀ v ∈ X, ∀ z ∈ Icc 0 p, ∃ u ∈ Y, u.1 ≤ v.1 + z ∧ v.2 + z ≤ u.2

def menu {m : ℕ} (Y : Intervals) (A : ℝ) (c : Fin m → ℝ) : Prop :=
  ∀ u ∈ Y, u.1 = 0 ∨ ∃ i, u.1 = c i * A

theorem transfer {m : ℕ} {p B s d g : ℝ} {X Y : Intervals}
    {c : Fin m → ℝ} (hp : 0 < p) (hA : 0 < B+p) (hc : menu Y (B+p) c)
    (ht : move X Y p) (hs : s ∈ unit) (hd : 0 < d)
    (old : ∃ v ∈ X, v.1 ≤ s*B ∧ s*B+g ≤ v.2) :
    ∃ u ∈ Y, u.1 ≤ s*(B+p) ∧ s*(B+p)+(g + gain p (B+p) c s - d) ≤ u.2 := by
  obtain ⟨v,hv,hvl,hvr⟩ := old
  obtain ⟨hbudget, hlim⟩ := gain_limits hp hA c hs.2
  let a := gain p (B+p) c s
  let b := max 0 (a-d)
  have hb : 0 ≤ b := le_max_left _ _
  have hcost : b ≤ (1-s)*p := max_le (mul_nonneg (sub_nonneg.mpr hs.2) hp.le) (by unfold a; linarith)
  have hsp : 0 ≤ s*p := mul_nonneg hs.1.le hp.le
  obtain ⟨u, hu, hvl', hvr'⟩ := ht v hv (s*p+b) ⟨by linarith, by linarith⟩
  refine ⟨u, hu, ?_, ?_⟩
  · by_contra! hbad
    have hgt : 0 < b := by linarith
    rcases hc u hu with hz | ⟨i, he⟩
    · linarith [mul_nonneg hs.1.le hA.le]
    have hsc : s ≤ c i := le_of_mul_le_mul_right (by linarith : s*(B+p) ≤ c i*(B+p)) hA
    have hb' : b = a-d := max_eq_right (by by_contra! h; have h0 : b = 0 := max_eq_left h.le; linarith)
    have hai : a ≤ (c i - s)*(B+p) := hlim i hsc
    linarith
  · have hba : a - d ≤ b := le_max_right _ _
    change s*(B+p)+(g+a-d) ≤ _
    linarith

inductive Trace : ℝ → ℝ → ℝ → Intervals → Prop
  | base : Trace 0 0 0 {(0,0)}
  | zero {B H F : ℝ} {X Y : Intervals} :
      Trace B H F X → move X Y 0 → Trace B H F Y
  | step {B H F p : ℝ} {X Y : Intervals} {m : ℕ} {c : Fin m → ℝ} :
      Trace B H F X → 0 ≤ B → 0 < p → move X Y p → menu Y (B+p) c →
      Trace (B+p) (H + harm p (B+p) m) (F + min p ((B+p)/(m+1:ℝ))) Y

theorem certificate {A H F : ℝ} {X : Intervals} (path : Trace A H F X) :
    F/2 ≤ H ∧ ∀ d : ℝ, 0 < d → ∃ g : ℝ → ℝ, IntegrableOn g unit ∧
      H/2-d ≤ (∫ s in unit, g s) ∧
      ∀ s ∈ unit, ∃ v ∈ X, v.1 ≤ s*A ∧ s*A+g s ≤ v.2 := by
  induction path with
  | base =>
    refine ⟨by norm_num, fun d hd => ⟨fun _ => 0, continuous_const.integrableOn_Ioc, ?_, ?_⟩⟩
    · rw [unit_const]; linarith
    · intro s _
      exact ⟨(0,0), mem_singleton _, by simp⟩
  | @zero B H F X Y _ ht ih =>
    refine ⟨ih.1, ?_⟩
    intro d hd
    obtain ⟨g, hg, hu, hv⟩ := ih.2 d hd
    refine ⟨g, hg, hu, fun s hs => ?_⟩
    obtain ⟨v,hv',hl,hr⟩ := hv s hs
    obtain ⟨u,hu',hl',hr'⟩ := ht v hv' 0 ⟨le_rfl, le_rfl⟩
    exact ⟨u,hu',by linarith, by linarith⟩
  | @step B H F p X Y m c _ hB hp ht hc ih =>
    have hA : 0 < B+p := by linarith
    refine ⟨by linarith [harm_bound hp hA m, ih.1], ?_⟩
    intro d hd
    have hd' : 0 < d/2 := by linarith
    obtain ⟨g, hg, hu, hv⟩ := ih.2 (d/2) hd'
    have hk : IntegrableOn (fun _ : ℝ => d/2) unit := continuous_const.integrableOn_Ioc
    have hz := gain_integrable p (B+p) c
    have hsum : IntegrableOn (fun s => g s + gain p (B+p) c s) unit := hg.add hz
    refine ⟨fun s => g s + gain p (B+p) c s - d/2, hsum.sub hk, ?_, ?_⟩
    · rw [integral_sub hsum hk, integral_add hg hz, unit_const]
      linarith [gain_integral hp hA c]
    · intro s hs
      exact transfer hp hA hc ht hs hd' (hv s hs)

theorem lower {A H F E : ℝ} {X : Intervals} (path : Trace A H F X)
    (hend : ∀ v ∈ X, v.2 - v.1 ≤ 2*E) : F/8 ≤ H/4 ∧ H/4 ≤ E := by
  obtain ⟨hF, c⟩ := certificate path
  refine ⟨by linarith, ?_⟩
  by_contra! he
  let d := H/4-E
  obtain ⟨g, hg, hu, hv⟩ := c d (by unfold d; linarith)
  have hk : IntegrableOn (fun _ : ℝ => 2*E) unit := continuous_const.integrableOn_Ioc
  have hb : (∫ s in unit, g s) ≤ ∫ _ in unit, 2*E := by
    apply setIntegral_mono_on hg hk measurableSet_Ioc
    intro s hs
    obtain ⟨v,hv',hl,hr⟩ := hv s hs
    linarith [hend v hv']
  rw [unit_const] at hb
  unfold d at hu
  linarith

def hulls {I : Type} (S : I → Set ℝ) : Intervals :=
  {v | ∃ i, (S i).Nonempty ∧ v = (sInf (S i), sSup (S i))}

theorem move_actual {I J : Type} {S : I → Set ℝ} {T : J → Set ℝ}
    {p : ℝ} (d : I → ℝ → J)
    (bd : ∀ j, BddBelow (T j) ∧ BddAbove (T j))
    (hd : ∀ i, ∀ x ∈ S i, ∀ z ∈ Icc 0 p, x+z ∈ T (d i z)) :
    move (hulls S) (hulls T) p := by
  rintro v ⟨i,hn,rfl⟩ z hz
  let j := d i z
  obtain ⟨x,hx⟩ := hn
  refine ⟨(sInf (T j), sSup (T j)), ⟨j, ⟨x+z,hd i x hx z hz⟩, rfl⟩, ?_, ?_⟩
  · have hb : sInf (T j)-z ≤ sInf (S i) := by
      apply le_csInf ⟨x,hx⟩
      intro y hy
      exact sub_le_iff_le_add.mpr (csInf_le (bd j).1 (hd i y hy z hz))
    exact sub_le_iff_le_add.mp hb
  · have hb : sSup (S i) ≤ sSup (T j)-z := by
      apply csSup_le ⟨x,hx⟩
      intro y hy
      exact le_sub_iff_add_le.mpr (le_csSup (bd j).2 (hd i y hy z hz))
    exact le_sub_iff_add_le.mp hb

theorem menu_actual {m : ℕ} {T : Fin (m+1) → Set ℝ} {A : ℝ}
    (ha : 0 < A) (hz : sInf (T 0) = 0) :
    menu (hulls T) A (fun i : Fin m => sInf (T i.succ)/A) := by
  rintro v ⟨i,_,rfl⟩
  cases i using Fin.cases with
  | zero => exact Or.inl hz
  | succ i => exact Or.inr ⟨i, (div_mul_cancel₀ _ ha.ne').symm⟩

theorem terminal_actual {I : Type} {S : I → Set ℝ} {E : ℝ} (o : I → ℝ)
    (ho : ∀ i, ∀ x ∈ S i, |x-o i| ≤ E) :
    ∀ v ∈ hulls S, v.2 - v.1 ≤ 2*E := by
  rintro v ⟨i,hn,rfl⟩
  have hl : o i-E ≤ sInf (S i) := by
    apply le_csInf hn
    intro x hx
    linarith [(abs_le.mp (ho i x hx)).1]
  have hr : sSup (S i) ≤ o i+E := by
    apply csSup_le hn
    intro x hx
    linarith [(abs_le.mp (ho i x hx)).2]
  change sSup (S i) - sInf (S i) ≤ _
  linarith

theorem block_shift {X Y Z : Intervals} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hxy : move X Y p) (hyz : move Y Z q) : move X Z (p+q) := by
  intro v hv z hz
  let a := min z p
  obtain ⟨u, hu, hul, hur⟩ := hxy v hv a ⟨le_min hz.1 hp, min_le_right _ _⟩
  have hab : z-a ≤ q := by
    unfold a
    rcases le_total z p with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hz.2]
  obtain ⟨w, hw, hwl, hwr⟩ := hyz u hu (z-a) ⟨sub_nonneg.mpr (min_le_left _ _), hab⟩
  exact ⟨w,hw, by linarith, by linarith⟩

def two (w B p : ℝ) := min (w+p) ((B+p+w)/2)

theorem two_lower {l r B p D : ℝ} (hl : 0 ≤ l) (hr : r ≤ B) (hp : 0 ≤ p)
    (ht : ∀ z ∈ Icc 0 p, r+z ≤ D ∨ B+p-D ≤ l+z) :
    two (r-l) B p ≤ D := by
  by_cases hp₀ : p = 0
  · rcases ht 0 ⟨le_rfl, hp⟩ with h|h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  by_contra! h
  have h' : D < (r-l)+p ∧ D < (B+p+(r-l))/2 := lt_min_iff.mp h
  have hlr : max 0 (D-r) < min p (B+p-D-l) := by
    exact max_lt (lt_min (lt_of_le_of_ne hp (Ne.symm hp₀)) (by linarith))
      (lt_min (by linarith) (by linarith))
  obtain ⟨z,hz,hz'⟩ := exists_between hlr
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz
  obtain ⟨hz₃,hz₄⟩ := lt_min_iff.mp hz'
  rcases ht z ⟨hz₁.le,hz₃.le⟩ with he|he <;> linarith

theorem two_upper {l r B p w : ℝ} (hold : (0 ≤ l ∧ r ≤ w) ∨ (B-w ≤ l ∧ r ≤ B))
    (hw : r-l ≤ w) (z : ℝ) (hz : z ∈ Icc 0 p) :
    r+z ≤ two w B p ∨ B+p-two w B p ≤ l+z := by
  unfold two
  rcases le_total (w+p) ((B+p+w)/2) with h|h
  · rw [min_eq_left h]
    rcases hold with h'|h'
    · exact Or.inl (by linarith [hz.2])
    · exact Or.inr (by linarith [hz.1])
  · rw [min_eq_right h]
    by_cases h₀ : r+z ≤ (B+p+w)/2
    · exact Or.inl h₀
    · exact Or.inr (by linarith)

theorem two_mono {u v : ℝ} (huv : u ≤ v) (B p : ℝ) : two u B p ≤ two v B p :=
  min_le_min (by linarith) (by linarith)

theorem two_example : two (two 0 0 1) 1 1 / 2 = 5/8 ∧
    two (two 0 0 1) 1 (1/2) / 2 = 1/2 ∧ two (two 0 0 (1/2)) (1/2) 1 /2 = 7/16 := by
  norm_num [two, min_def]


def midpoint (m : ℕ) (A : ℝ) (i : Fin (m+1)) := ((i.val : ℝ) + 1/2) * (A / ((m:ℝ)+1))

theorem grid_point {y A : ℝ} (hy : y ∈ Icc 0 A) (m : ℕ) :
    ∃ i : Fin (m+1), |y - midpoint m A i| ≤ (A / ((m:ℝ)+1))/2 := by
  have ha : 0 ≤ A := hy.1.trans hy.2
  let b := A/((m:ℝ)+1)
  have hb : 0 ≤ b := by unfold b; positivity
  have he : ((m:ℝ)+1)*b = A := mul_div_cancel₀ _ (by positivity)
  rcases lt_or_eq_of_le hy.2 with h|h
  · have hb' : 0 < b := by
      unfold b
      exact div_pos (by linarith [hy.1]) (by positivity)
    have hq : y/b < ((m+1 : ℕ):ℝ) := (div_lt_iff₀ hb').mpr (by push_cast; linarith)
    let n := ⌊y / b⌋₊
    have hq₀ : 0 ≤ y/b := div_nonneg hy.1 hb
    have hn : n < m+1 := (Nat.floor_lt hq₀).mpr hq
    have hlo : (n:ℝ)*b ≤ y := (le_div_iff₀ hb').mp (Nat.floor_le hq₀)
    have hhi : y < ((n:ℝ)+1)*b := (div_lt_iff₀ hb').mp (Nat.lt_floor_add_one _)
    refine ⟨⟨n,hn⟩, ?_⟩
    change |y - ((n:ℝ)+1/2)*b| ≤ b/2
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨Fin.last m, ?_⟩
    change |y - ((m:ℝ)+1/2)*b| ≤ b/2
    rw [abs_le]
    constructor <;> linarith

theorem mid_range {A : ℝ} (ha : 0 ≤ A) (m : ℕ) (i : Fin (m+1)) :
    midpoint m A i ∈ Icc 0 A := by
  have hi : (i.val:ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  unfold midpoint
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
  nlinarith

theorem upper_step {x y z p B E : ℝ} (m : ℕ)
    (hy : y ∈ Icc 0 B) (hz : z ∈ Icc 0 p) (h : |x-y| ≤ E) :
    (p ≤ (B+p)/((m:ℝ)+1) → |x+z-(y+p/2)| ≤ E + min p ((B+p)/((m:ℝ)+1))/2) ∧
    ((B+p)/((m:ℝ)+1) ≤ p →
      ∃ i : Fin (m+1), |y+z-midpoint m (B+p) i| ≤ ((B+p)/((m:ℝ)+1))/2 ∧
        |x+z-midpoint m (B+p) i| ≤ E + min p ((B+p)/((m:ℝ)+1))/2) := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  constructor
  · intro hp
    rw [min_eq_left hp, abs_le]
    constructor <;> linarith [hz.1,hz.2]
  · intro hp
    obtain ⟨i,hi⟩ := grid_point (y := y+z) (A := B+p) ⟨add_nonneg hy.1 hz.1,add_le_add hy.2 hz.2⟩ m
    refine ⟨i,hi,?_⟩
    rw [min_eq_right hp, abs_le]
    obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
    constructor <;> linarith

theorem order_small {p A S r : ℝ} (hp : 0 ≤ p) (hr : 1 ≤ r) (hA : S ≤ r*A) :
    min p (S/r^2) ≤ r * min p (A/r^2) := by
  rcases le_total p (A/r^2) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by nlinarith)
  · rw [min_eq_right h]
    apply (min_le_right _ _).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hA (sq_nonneg _)

theorem component_cost {r l B A k : ℝ} (hk : 0 < k) (hb : B ≤ A)
    (hlb : l ≤ B) (hw : A/k ≤ r-l) :
    (B/k + (r-B))/2 ≤ r-l := by
  linarith [div_le_div_of_nonneg_right hb hk.le]

theorem net_transfer {x y z E ρ : ℝ} (h : |x-y| ≤ ρ) (he : |y-z| ≤ E) :
    |x-z| ≤ E+ρ := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp he).1,(abs_le.mp he).2]


theorem grid_two_lower {l r B p D : ℕ} (hl : l ≤ r) (hr : r ≤ B)
    (ht : ∀ z ≤ p, r+z ≤ D ∨ B+p ≤ l+z+D) :
    min (r-l+p) ((B+p+(r-l))/2) ≤ D := by
  have h0 := ht 0 (Nat.zero_le _)
  by_cases h : D+1-r ≤ p
  · have h1 := ht (D+1-r) h
    omega
  · omega

theorem grid_two_upper {l r B p w z : ℕ}
    (hold : r ≤ w ∨ (B ≤ l+w ∧ r ≤ B)) (hw : r ≤ l+w) (hz : z ≤ p) :
    r+z ≤ min (w+p) ((B+p+w)/2) ∨ B+p ≤ l+z+min (w+p) ((B+p+w)/2) := by
  omega


#print axioms ramp_nonneg
#print axioms ramp_lower
#print axioms ramp_integrable
#print axioms ramp_integral
#print axioms ramp_unit
#print axioms unit_const
#print axioms harm_bound
#print axioms gain_integrable
#print axioms gain_integral
#print axioms gain_limits
#print axioms transfer
#print axioms certificate
#print axioms lower
#print axioms move_actual
#print axioms menu_actual
#print axioms terminal_actual
#print axioms block_shift
#print axioms two_lower
#print axioms two_upper
#print axioms two_mono
#print axioms two_example
#print axioms grid_point
#print axioms mid_range
#print axioms upper_step
#print axioms order_small
#print axioms component_cost
#print axioms net_transfer
#print axioms grid_two_lower
#print axioms grid_two_upper

end WeightedStream
