import Templates
import Frontier

/-!
Exact finite support geometry for the actual noisy probes. Here a positive
or negative dial may evolve arbitrarily often, with no marker law. Histories
see a finite alphabet Option I; none now denotes just a distinguished symbol.
At every stop one and the same intermediate actuator table acts on K names.
-/
noncomputable section
namespace Twin
variable {I J M K L : Type}

structure Signal (I J : Type) where
  P : Pull (Option I) J
  up : J
  dn : J
  opp : ∀ w, P.score dn w = - P.score up w
  box : ∀ w j, P.score j w ≤ 1

def ceiling (e : ℝ) (b c : Bool) : ℝ :=
  if b && c then 1 else if b || c then 256/3 * e else 128/3 * e

theorem window {e d : ℝ} (he : 0 ≤ e) (hd : mild d) (b c : Bool) :
    3/256 * (fee d b + fee d c) ≤ e ↔
      d ≤ ceiling e b c ∧ -d ≤ ceiling e (!b) (!c) := by
  cases b <;> cases c <;> rcases le_total d 0 with h|h
  all_goals
    first
    | have hx := neg_nonneg.mpr h
      simp [fee,ceiling,h,hx]
    | have hx := neg_nonpos.mpr h
      simp [fee,ceiling,h,hx]
  all_goals
    constructor
    · intro h₀
      constructor <;> linarith only [hd.1,hd.2,he,h,h₀]
    · rintro ⟨ha,hb⟩
      linarith only [hd.1,hd.2,he,h,ha,hb]

/-- The dependent subtype only admits menus routing the first receipt
    correctly. All its elements share one fixed actuator on K labels. -/
abbrev Menu (act : K → Cmd) := {r : Bool → K // ∀ z, (act (r z)).1 = z}

def style (act : K → Cmd) (r : Menu act) (z : Bool) : Bool := (act (r.val z)).2

namespace Signal
variable (S : Signal I J)

def fits (M K L : Type) (e : ℝ) := ∃ C : Machine I M K L,
  ∀ w, passes (S.P.score S.up w) (C.row w) e

theorem range (w : Hist I) : mild (S.P.score S.up w) := by
  have h := S.box w S.dn
  rw [S.opp] at h
  exact ⟨by linarith only [h], S.box w S.up⟩

def caps (act : K → Cmd) (e : ℝ) (r : Menu act) (j : J) : ℝ := by
  classical
  let b := style act r false
  let c := style act r true
  exact min (if j = S.up then ceiling e b c else 1)
    (if j = S.dn then ceiling e (!b) (!c) else 1)

theorem safe {act : K → Cmd} {e : ℝ} (he : 0 ≤ e) (w : Hist I) (r : Menu act) (R : Row)
    (hc : correct R) (same : ∀ z, (R.cmd z).2 = style act r z) :
    passes (S.P.score S.up w) R e ↔ ∀ j, S.P.score j w ≤ S.caps act e r j := by
  obtain ⟨hu,hv⟩ := exact_formula hc (S.P.score S.up w)
  rw [same,same] at hv
  constructor
  · intro h
    have h₀ := h true
    rw [hv] at h₀
    obtain ⟨ha,hb⟩ := (window he (S.range w) _ _).mp h₀
    intro j
    apply le_min
    · split
      · subst j
        exact ha
      exact S.box w j
    split
    · subst j
      rw [S.opp]
      exact hb
    exact S.box w j
  intro h q
  cases q
  · exact hu.trans_le he
  rw [hv,window he (S.range w)]
  have h₁ := (le_min_iff.mp (h S.up)).1
  have h₂ := (le_min_iff.mp (h S.dn)).2
  rw [S.opp] at h₂
  simpa using And.intro h₁ h₂

theorem decompose {e : ℝ} (he : 0 ≤ e) (ht : e < 1/16) (C : Machine I M K L)
    (h : ∀ w, passes (S.P.score S.up w) (C.row w) e) :
    ∃ T : Online (Option I) M (Menu C.act), S.P.works T (S.caps C.act e) := by
  classical
  have hr (w : Hist I) := normalized (S.range w) ht (h w)
  let menu (m : M) : Menu C.act :=
    if hh : ∀ z, (C.act (C.send m z)).1 = z then ⟨C.send m,hh⟩
    else ⟨C.send C.init,(hr []).1⟩
  let T : Online (Option I) M (Menu C.act) := ⟨C.init,C.step,menu⟩
  have hv (w : Hist I) : T.run w = C.run w := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [Online.run,ih]; rfl
  refine ⟨T,fun w => ?_⟩
  rw [hv]
  apply (S.safe he w (menu (C.run w)) _ (hr w) ?_).mp (h w)
  intro z
  have hmode : ∀ z, (C.act (C.send (C.run w) z)).1 = z := (hr w).1
  have heq : menu (C.run w) = ⟨C.send (C.run w), hmode⟩ := by
    unfold menu
    rw [dite_eq_left hmode]
  rw [heq]
  rfl

theorem compile {e : ℝ} (he : 0 ≤ e) (act : K → Cmd)
    (i : Pair ↪ L) (T : Online (Option I) M (Menu act))
    (h : S.P.works T (S.caps act e)) : S.fits M K L e := by
  let C : Machine I M K L := {
    init := T.init
    step := T.next
    send := fun m z => (T.out m).val z
    act := act
    save := fun k y => i ((act k).1,y)
    read := fun l q => bit q (Function.invFun i l).1 (Function.invFun i l).2 }
  have hv (w : Hist I) : C.run w = T.run w := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [Machine.run,ih]; rfl
  refine ⟨C,fun w => ?_⟩
  have ht := (T.out (T.run w)).property
  have hc : correct (C.row w) := by
    constructor
    · simpa only [Machine.row,hv] using ht
    intro z y q
    unfold Machine.row
    rw [hv]
    simp only [C,Function.leftInverse_invFun i.injective _,ht]
  exact (S.safe he w (T.out (T.run w)) _ hc
    (by intro z; unfold Machine.row; rw [hv]; rfl)).mpr (h w)

/-- Exact reduction: finite candidate support coordinates, one common
    action library and four late-answer names. No history truncation. -/
theorem geometry [Fintype I] [Fintype J] [Fintype M] [Fintype K] [Fintype L]
    {e : ℝ} (he : 0 ≤ e) (ht : e < 1/16) :
    S.fits M K L e ↔
    4 ≤ Fintype.card L ∧ ∃ act : K → Cmd, S.P.certificate (S.caps act e) M := by
  constructor
  · rintro ⟨C,h⟩
    have slots := machine_slots (normalized (S.range []) ht (h []))
    exact ⟨slots.2.2,C.act,(S.P.finite_support _).mp (S.decompose he ht C h)⟩
  rintro ⟨hL,act,h⟩
  obtain ⟨T,hT⟩ := (S.P.finite_support _).mpr h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Pair ≤ Fintype.card L by simpa [Pair])
  exact S.compile he act i T hT

end Signal
end Twin

