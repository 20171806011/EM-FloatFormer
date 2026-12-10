import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

namespace Wiring

/-- Probe index depends on past (binary) replies, not on hidden true coefficients. -/
def run {I : Type*} (ask : List Bool → I) (truth : I → Bool) (flip : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 =>
    let previous := run ask truth flip n
    let b := truth (ask previous)
    previous ++ [if n = flip then !b else b]

theorem run_len {I : Type*} (ask : List Bool → I) (truth : I → Bool) (flip n : ℕ) :
    (run ask truth flip n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, ih]

theorem run_take {I : Type*} (ask : List Bool → I) (truth : I → Bool)
    (flip m n : ℕ) (h : m ≤ n) :
    (run ask truth flip n).take m = run ask truth flip m := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero h, run]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with hp | hp
    · subst m
      simp [run_len]
    · have hm : m ≤ n := by omega
      rw [run, List.take_append_of_le_length (l₁ := run ask truth flip n) (by simpa only [run_len] using hm)]
      exact ih hm

theorem run_before_flip {I : Type*} (ask : List Bool → I) (truth : I → Bool)
    (f g n : ℕ) (hf : n ≤ f) (hg : n ≤ g) : run ask truth f n = run ask truth g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih (by omega) (by omega)
    rw [run, run, hn]
    simp [show n ≠ f by omega, show n ≠ g by omega]

theorem first_flip_diff {I : Type*} (ask : List Bool → I) (truth : I → Bool)
    (f g d : ℕ) (hfg : f < g) (hf : f < d) : run ask truth f d ≠ run ask truth g d := by
  intro hall
  have hp := congrArg (List.take (f+1)) hall
  rw [run_take _ _ _ _ _ (by omega), run_take _ _ _ _ _ (by omega)] at hp
  have h := run_before_flip ask truth f g f (by omega) (by omega)
  rw [run, run, h] at hp
  have hfne : f ≠ g := by omega
  simp [hfne] at hp

def replies {I : Type*} (ask : List Bool → I) (truth : I → Bool)
    (d : ℕ) (f : Fin (d+1)) : Fin d → Bool :=
  fun j => (run ask truth f.val d).get ⟨j.val, by simpa only [run_len] using j.isLt⟩

theorem replies_eq_trace {I : Type*} {d : ℕ} (ask : List Bool → I) (t u : I → Bool)
    (f g : Fin (d+1))
    (h : replies ask t d f = replies ask u d g) :
    run ask t f.val d = run ask u g.val d := by
  apply List.ext_get
  · simp [run_len]
  · intro i hi hj
    exact congrFun h ⟨i, by simpa only [run_len] using hi⟩

theorem same_world_inj {I : Type*} (ask : List Bool → I) (truth : I → Bool) (d : ℕ) :
    Function.Injective (replies ask truth d) := by
  intro f g h
  apply Fin.ext
  by_contra! hne
  have ht := replies_eq_trace ask truth truth f g h
  obtain hlt | hgt := lt_or_gt_of_ne hne
  · exact first_flip_diff ask truth f.val g.val d hlt (by omega) ht
  · exact first_flip_diff ask truth g.val f.val d hgt (by omega) ht.symm

/-- 'Fresh' explicitly requires no repeat on the actual complete reply trace. -/
def fresh {I : Type*} (ask : List Bool → I) (whole : List Bool) (d : ℕ) :=
  Function.Injective (fun j : Fin d => ask (whole.take j.val))

def fixedFault {I : Type*} [DecidableEq I] (truth : I → Bool) (bad : I) : I → Bool :=
  fun i => if i = bad then !truth i else truth i

/-- For a trace that does not repeat any wiring, a requested flip can be
implemented by ONE durable sign inversion fixed at that wiring. -/
theorem stable_wire_realizes {I : Type*} [DecidableEq I] (ask : List Bool → I)
    (truth : I → Bool) (d f : ℕ) (hf : f < d)
    (hh : fresh ask (run ask truth f d) d) :
    run ask truth f d = run ask (fixedFault truth (ask (run ask truth f f))) d d := by
  let bad := ask (run ask truth f f)
  have hs : ∀ n < d, ask (run ask truth f n) = bad ↔ n = f := by
    intro n hn
    constructor
    · intro he
      have h₁ := run_take ask truth f n d (by omega)
      have h₂ := run_take ask truth f f d (by omega)
      have h' : ask ((run ask truth f d).take (⟨n, hn⟩ : Fin d).val) =
        ask ((run ask truth f d).take (⟨f, hf⟩ : Fin d).val) := by
        simpa [h₁,h₂,bad] using he
      exact congrArg Fin.val (hh h')
    · intro he
      subst n
      rfl
  have h : ∀ n ≤ d, run ask truth f n = run ask (fixedFault truth bad) d n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hx := ih (by omega)
      rw [run, run, ← hx]
      simp [fixedFault, (hs n (by omega)), show n ≠ d by omega]
  exact h d (Nat.le_refl d)

theorem last_index_is_clean {I : Type*} (ask : List Bool → I) (truth : I → Bool) (d : ℕ) :
    run ask truth d d = run ask truth (d+1) d :=
  run_before_flip ask truth d (d+1) d (by omega) (by omega)

/-- Four distinct true worlds cannot each own five different binary reply
vectors of length four; likewise eight cannot each own six of length five.
More generally, if every flipped trace is decodable, the indicated count
is mandatory. Feasibility of fixed-wiring flips is stable_wire_realizes. -/
theorem binary_sphere {I W : Type*} [Fintype W] (ask : List Bool → I)
    (truth : W → I → Bool) (d : ℕ) (decode : (Fin d → Bool) → W)
    (ok : ∀ w f, decode (replies ask (truth w) d f) = w) :
    Fintype.card W * (d+1) ≤ 2^d := by
  have inject : Function.Injective
      (fun p : W × Fin (d+1) => replies ask (truth p.1) d p.2) := by
    rintro ⟨a,f⟩ ⟨b,g⟩ h
    have hw : a = b := (ok a f).symm.trans ((congrArg decode h).trans (ok b g))
    subst b
    exact Prod.ext rfl (same_world_inj ask (truth a) d h)
  simpa using Fintype.card_le_of_injective _ inject

theorem trace_eq_replies {I : Type*} {d : ℕ} (ask : List Bool → I) (t u : I → Bool)
    (f g : Fin (d+1))
    (h : run ask t f.val d = run ask u g.val d) :
    replies ask t d f = replies ask u d g := by
  funext j
  unfold replies
  have sameAt : ∀ (a b : List Bool), a = b →
      ∀ i (ha : i < a.length) (hb : i < b.length), a[i] = b[i] := by
    intro a b eq i ha hb
    subst b
    rfl
  exact sameAt _ _ h _ _ _

/-- Direct specialization of the sphere bound to persistent (not transient)
bad wires, with clean reports always having the special index d. -/
theorem persistent_binary_sphere {I W : Type*} [DecidableEq I] [Fintype W]
    (ask : List Bool → I) (truth : W → I → Bool) (d : ℕ)
    (decode : (Fin d → Bool) → W)
    (hfresh : ∀ w f, f < d → fresh ask (run ask (truth w) f d) d)
    (honest : ∀ w, decode (replies ask (truth w) d (Fin.last d)) = w)
    (fault : ∀ w bad, decode (replies ask (fixedFault (truth w) bad) d (Fin.last d)) = w) :
    Fintype.card W * (d+1) ≤ 2^d := by
  apply binary_sphere ask truth d decode
  intro w f
  by_cases hf : f.val < d
  · let bad := ask (run ask (truth w) f.val f.val)
    have he := stable_wire_realizes ask (truth w) d f.val hf (hfresh w f.val hf)
    have hv : replies ask (truth w) d f =
        replies ask (fixedFault (truth w) bad) d (Fin.last d) :=
      trace_eq_replies ask _ _ _ _ he
    rw [hv]
    exact fault w bad
  · have h : f = Fin.last d := Fin.ext (by simpa using (show f.val = d by omega))
    rw [h]
    exact honest w

theorem trusted_four_impossible {I : Type*} (ask : List Bool → I)
    (truth : Fin 4 → I → Bool) (decode : (Fin 4 → Bool) → Fin 4) :
    ¬ ∀ w f, decode (replies ask (truth w) 4 f) = w := by
  intro ok
  have h := binary_sphere ask truth 4 decode ok
  simp at h

theorem untrusted_five_impossible {I : Type*} (ask : List Bool → I)
    (truth : Fin 8 → I → Bool) (decode : (Fin 5 → Bool) → Fin 8) :
    ¬ ∀ w f, decode (replies ask (truth w) 5 f) = w := by
  intro ok
  have h := binary_sphere ask truth 5 decode ok
  simp at h

def compatible {I G : Type*} (clean reported : I → G) : Prop :=
  ∃ bad : I, ∀ i, i ≠ bad → clean i = reported i

theorem good_union {I G : Type*} {clean₁ clean₂ report : I → G} {b₁ b₂ : I}
    (h₁ : ∀ i, i ≠ b₁ → clean₁ i = report i) (h₂ : ∀ i, i ≠ b₂ → clean₂ i = report i) :
    ∀ i, i ≠ b₁ → i ≠ b₂ → clean₁ i = clean₂ i := fun i g₁ g₂ =>
  (h₁ i g₁).trans (h₂ i g₂).symm

/-- Normalize using the independently certified true system product.
Two derived coordinates correspond to two genuinely different wirings. -/
def trustedCode {G : Type*} [CommGroup G] (p : G × G) : Fin 5 → G :=
  ![p.1,p.1,p.2,p.2,p.1*p.2]

theorem axes_fit {G : Type*} [CommGroup G] {p q : G × G}
    (h : p.1 = q.1) (j : p.2 = q.2) : p = q :=
  Prod.ext h j

theorem axis₁_mix_fit {G : Type*} [CommGroup G] {p q : G × G}
    (h : p.1 = q.1) (j : p.1*p.2 = q.1*q.2) : p = q := by
  apply Prod.ext h
  exact mul_left_cancel (by simpa only [h] using j)

theorem axis₂_mix_fit {G : Type*} [CommGroup G] {p q : G × G}
    (h : p.2 = q.2) (j : p.1*p.2 = q.1*q.2) : p = q := by
  apply Prod.ext _ h
  exact mul_right_cancel (by simpa only [h] using j)

set_option maxHeartbeats 800000 in
theorem trusted_five_suffice {G : Type*} [CommGroup G]
    {p q : G × G} {y : Fin 5 → G}
    (hp : compatible (trustedCode p) y) (hq : compatible (trustedCode q) y) : p = q := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  have h := good_union hi hj
  fin_cases i <;> fin_cases j <;> first
    | exact axes_fit (h 0 (by decide) (by decide)) (h 2 (by decide) (by decide))
    | exact axes_fit (h 0 (by decide) (by decide)) (h 3 (by decide) (by decide))
    | exact axes_fit (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide))
    | exact axes_fit (h 1 (by decide) (by decide)) (h 3 (by decide) (by decide))
    | exact axis₁_mix_fit (h 0 (by decide) (by decide)) (h 4 (by decide) (by decide))
    | exact axis₂_mix_fit (h 2 (by decide) (by decide)) (h 4 (by decide) (by decide))

def fullCode {G : Type*} [CommGroup G] (p : G × G × G) : Fin 6 → G :=
  ![p.1,p.2.1,p.2.2,p.1*p.2.1,p.2.1*p.2.2,p.1*p.2.1*p.2.2]

theorem cancel_pair {G : Type*} [CommGroup G] {a b c d : G} (h : a*b = c*d)
    (k : b = d) : a = c := by
  exact mul_right_cancel (by simpa only [k] using h)

theorem cancel_pair_left {G : Type*} [CommGroup G] {a b c d : G} (h : a*b = c*d)
    (k : a = c) : b = d := by
  exact mul_left_cancel (by simpa only [k] using h)

set_option maxHeartbeats 1200000 in
theorem all_six_suffice {G : Type*} [CommGroup G]
    {p q : G × G × G} {y : Fin 6 → G}
    (hp : compatible (fullCode p) y) (hq : compatible (fullCode q) y) : p = q := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  have h := good_union hi hj
  apply Prod.ext
  · fin_cases i <;> fin_cases j <;> first
      | exact h 0 (by decide) (by decide)
      | exact cancel_pair (h 3 (by decide) (by decide)) (h 1 (by decide) (by decide))
      | exact cancel_pair (by simpa [fullCode, mul_assoc] using h 5 (by decide) (by decide))
          (h 4 (by decide) (by decide))
  · apply Prod.ext
    · fin_cases i <;> fin_cases j <;> first
        | exact h 1 (by decide) (by decide)
        | exact cancel_pair_left (h 3 (by decide) (by decide)) (h 0 (by decide) (by decide))
        | exact cancel_pair (h 4 (by decide) (by decide)) (h 2 (by decide) (by decide))
    · fin_cases i <;> fin_cases j <;> first
        | exact h 2 (by decide) (by decide)
        | exact cancel_pair_left (h 4 (by decide) (by decide)) (h 1 (by decide) (by decide))
        | exact cancel_pair_left (h 5 (by decide) (by decide)) (h 3 (by decide) (by decide))

/-- In log ratios, a shared error on P and P*RX makes these two distinct
states produce the exact same reports, with one allowed group per world. -/
theorem grouped_alias {R : Type*} [AddCommGroup R] (d : R) :
    let p := (d, -d, 0)
    let q : R × R × R := (0,0,0)
    let reports : Fin 5 → R := ![d,0,0,0,0]
    let observe (a : R × R × R) : Fin 5 → R :=
      ![a.1,a.2.1,a.2.2,a.1+a.2.1,a.2.1+a.2.2]
    reports = (fun i => observe p i + (![0,d,0,0,d] : Fin 5 → R) i) ∧
    reports = fun i => observe q i + (![d,0,0,0,0] : Fin 5 → R) i := by
  refine ⟨?_,?_⟩ <;> funext i <;> fin_cases i <;> simp

/-- With the exact certified total, a consistent three-direct-wire prefix
can stop even though one wiring may in principle have been faulty. -/
theorem closed_prefix_identifies {G : Type*} [CommGroup G] (truth proposal : G × G × G)
    (hs : truth.1*truth.2.1*truth.2.2 = proposal.1*proposal.2.1*proposal.2.2)
    (h : compatible (![truth.1,truth.2.1,truth.2.2] : Fin 3 → G)
      ![proposal.1,proposal.2.1,proposal.2.2]) : truth = proposal := by
  obtain ⟨f,h⟩ := h
  fin_cases f
  · have h₁ : truth.2.1 = proposal.2.1 := h 1 (by decide)
    have h₂ : truth.2.2 = proposal.2.2 := h 2 (by decide)
    have h₀ := cancel_pair (by simpa only [mul_assoc] using hs) (congrArg₂ (· * ·) h₁ h₂)
    exact Prod.ext h₀ (Prod.ext h₁ h₂)
  · have h₀ : truth.1 = proposal.1 := h 0 (by decide)
    have h₂ : truth.2.2 = proposal.2.2 := h 2 (by decide)
    have h₁ := cancel_pair_left (cancel_pair hs h₂) h₀
    exact Prod.ext h₀ (Prod.ext h₁ h₂)
  · have h₀ : truth.1 = proposal.1 := h 0 (by decide)
    have h₁ : truth.2.1 = proposal.2.1 := h 1 (by decide)
    have h₂ := cancel_pair_left hs (congrArg₂ (· * ·) h₀ h₁)
    exact Prod.ext h₀ (Prod.ext h₁ h₂)

def med (a b c : ℝ) := max (min a b) (min (max a b) c)

theorem median_two (a b c lo hi : ℝ)
    (ab : (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ b ∧ b ≤ hi) ∨
          (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ c ∧ c ≤ hi) ∨
          (lo ≤ b ∧ b ≤ hi) ∧ (lo ≤ c ∧ c ≤ hi)) :
    lo ≤ med a b c ∧ med a b c ≤ hi := by
  unfold med
  rcases ab with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
  · exact ⟨le_max_of_le_left (le_min ha.1 hb.1),
      max_le ((min_le_left _ _).trans ha.2)
        ((min_le_left _ _).trans (max_le ha.2 hb.2))⟩
  · exact ⟨le_max_of_le_right (le_min (le_max_of_le_left ha.1) hc.1),
      max_le ((min_le_left _ _).trans ha.2) ((min_le_right _ _).trans hc.2)⟩
  · exact ⟨le_max_of_le_right (le_min (le_max_of_le_right hb.1) hc.1),
      max_le ((min_le_right _ _).trans hb.2) ((min_le_right _ _).trans hc.2)⟩

def group (i : Fin 5) : Fin 4 := ![0,1,2,3,1] i

def logs (p : ℝ × ℝ × ℝ) : Fin 5 → ℝ :=
  ![p.1,p.2.1,p.2.2,p.1+p.2.1,p.2.1+p.2.2]

def groupedFits (p : ℝ × ℝ × ℝ) (y : Fin 5 → ℝ) (η : ℝ) : Prop :=
  ∃ culprit : Fin 4, ∀ i, group i ≠ culprit → |y i - logs p i| ≤ η

theorem rx_grouped_upper (p : ℝ × ℝ × ℝ) (y : Fin 5 → ℝ) (η : ℝ)
    (hn : 0 ≤ η) (ht : p.1+p.2.1+p.2.2 = 0) (hf : groupedFits p y η) :
    |med (y 2) (-y 3) (y 4-y 1) - p.2.2| ≤ 2*η := by
  obtain ⟨culprit,h⟩ := hf
  have fa (ha : group 2 ≠ culprit) : p.2.2 - 2*η ≤ y 2 ∧ y 2 ≤ p.2.2 + 2*η := by
    have v := abs_le.mp (h 2 ha)
    change -η ≤ y 2 - p.2.2 ∧ y 2 - p.2.2 ≤ η at v
    constructor <;> linarith [v.1,v.2]
  have fb (hb : group 3 ≠ culprit) : p.2.2 - 2*η ≤ -y 3 ∧ -y 3 ≤ p.2.2 + 2*η := by
    have v := abs_le.mp (h 3 hb)
    change -η ≤ y 3 - (p.1+p.2.1) ∧ y 3 - (p.1+p.2.1) ≤ η at v
    constructor <;> linarith [v.1,v.2]
  have fc (h₁ : group 1 ≠ culprit) (h₄ : group 4 ≠ culprit) :
      p.2.2 - 2*η ≤ y 4 - y 1 ∧ y 4 - y 1 ≤ p.2.2 + 2*η := by
    have v := abs_le.mp (h 1 h₁)
    have w := abs_le.mp (h 4 h₄)
    change -η ≤ y 1 - p.2.1 ∧ y 1 - p.2.1 ≤ η at v
    change -η ≤ y 4 - (p.2.1+p.2.2) ∧ y 4 - (p.2.1+p.2.2) ≤ η at w
    constructor <;> linarith [v.1,v.2,w.1,w.2]
  have m := median_two (y 2) (-y 3) (y 4-y 1) (p.2.2-2*η) (p.2.2+2*η) (by
    fin_cases culprit <;> first
      | exact Or.inl ⟨fa (by decide),fb (by decide)⟩
      | exact Or.inr (Or.inl ⟨fa (by decide),fc (by decide) (by decide)⟩)
      | exact Or.inr (Or.inr ⟨fb (by decide),fc (by decide) (by decide)⟩))
  exact abs_le.mpr (by constructor <;> linarith [m.1,m.2])

def commonNoisy (η : ℝ) : Fin 5 → ℝ := ![0,0,2*η,2*η,0]

theorem rx_common_report (η : ℝ) (hn : 0 ≤ η) :
    groupedFits (η,η,-2*η) (commonNoisy η) η ∧
    groupedFits (-η,-η,2*η) (commonNoisy η) η := by
  constructor
  · refine ⟨2,?_⟩
    intro i hi
    fin_cases i <;> (first
      | exact False.elim (hi rfl)
      | apply abs_le.mpr; constructor <;> dsimp [commonNoisy, logs] <;> linarith)
  · refine ⟨3,?_⟩
    intro i hi
    fin_cases i <;> (first
      | exact False.elim (hi rfl)
      | apply abs_le.mpr; constructor <;> dsimp [commonNoisy, logs] <;> linarith)

theorem rx_lower_radius (η estimate : ℝ) :
    2*η ≤ |estimate-(-2*η)| ∨ 2*η ≤ |estimate-2*η| := by
  by_contra! h
  have a := abs_lt.mp h.1
  have b := abs_lt.mp h.2
  linarith [a.2,b.1]

#print axioms run_len
#print axioms run_take
#print axioms run_before_flip
#print axioms first_flip_diff
#print axioms replies_eq_trace
#print axioms same_world_inj
#print axioms stable_wire_realizes
#print axioms last_index_is_clean
#print axioms binary_sphere
#print axioms trace_eq_replies
#print axioms persistent_binary_sphere
#print axioms trusted_four_impossible
#print axioms untrusted_five_impossible
#print axioms good_union
#print axioms axes_fit
#print axioms axis₁_mix_fit
#print axioms axis₂_mix_fit
#print axioms trusted_five_suffice
#print axioms cancel_pair
#print axioms cancel_pair_left
#print axioms all_six_suffice
#print axioms grouped_alias
#print axioms closed_prefix_identifies
#print axioms median_two
#print axioms rx_grouped_upper
#print axioms rx_common_report
#print axioms rx_lower_radius

end Wiring
