import SeamFactor
import SeamBarrier

open Finset
open scoped Classical
noncomputable section
namespace Seam

abbrev Site := Option (Bool × Fin 3)
abbrev Four := Bool × Bool

def forkMass : Site → ℝ
  | none => 1/6
  | some (_,j) => if j = 0 then 1/4 else 1/12

def forkCost : Site → Bool → ℕ
  | none, _ => 0
  | some (a,j), b => if a = b then j.val+1 else 0

theorem three_terms (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [sum_fin_eq_sum_range]
  simp [sum_range_succ]

theorem fork_live (r : Site) : 0 < forkMass r := by
  rcases r with _|⟨a,j⟩
  · norm_num [forkMass]
  simp only [forkMass]
  split <;> norm_num

def forkPlant : Kernel Unit (Unit × Site) Bool where
  p _ z := forkMass z.2
  nn _ z := (fork_live z.2).le
  norm _ := by norm_num [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    forkMass,three_terms]
  ok _ := True
  loss _ := 0
  peak _ z := forkCost z.2
  empty _ z _ e := False.elim ((fork_live z.2).ne' e)

def post (a : Bool) (j : Fin 3) : Site := some (a,j)
def marker (u : Four) := post u.1 (if u.2 then 2 else 0)

theorem fork_high (a : Bool) (s : Site) {k : ℕ} (pos : 0 < k)
    (h : k ≤ forkCost s a) : ∃ j, s = post a j ∧ k ≤ j.val+1 := by
  rcases s with _|⟨b,j⟩
  · simp only [forkCost] at h
    omega
  simp only [forkCost] at h
  split at h
  · subst b
    exact ⟨j,rfl,h⟩
  omega

theorem fork_top (a : Bool) (s : Site) (h : 3 ≤ forkCost s a) : s = post a 2 := by
  obtain ⟨j,rfl,g⟩ := fork_high a s (by decide) h
  have eq : j = 2 := by omega
  rw [eq]

theorem marker_pos (u : Four) : 1 ≤ forkCost (marker u) u.1 := by
  rcases u with ⟨a,b⟩
  cases b <;> simp [marker,post,forkCost]

theorem marker_distinct (x y : Four)
    (a : ∀ d, forkCost (marker x) d ≤ forkCost (marker y) d)
    (b : ∀ d, forkCost (marker y) d ≤ forkCost (marker x) d) : x = y := by
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  have h := le_antisymm (a i) (b i)
  by_cases eq : j = i
  · subst j
    cases u <;> cases v <;> simp [marker,post,forkCost] at *
  · have p := marker_pos (i,u)
    rw [h] at p
    simp [marker,post,forkCost,eq] at p

variable {F : Channel Site Four} {G : Channel Four Site}

theorem fork_mono (h : LedgerSafe forkPlant F G)
    {r s : Site} {m : Four} (hr : 0 < F.p r m) (hs : 0 < G.p m s) :
    ∀ d, forkCost r d ≤ forkCost s d :=
  (h m s hs r hr () () (fork_live r)).2

def Held (F : Channel Site Four) (G : Channel Four Site) (u : Four) (m : Four) :=
  0 < F.p (marker u) m ∧ 0 < G.p m (marker u)

theorem high_held (h : LedgerSafe forkPlant F G) (a : Bool) :
    ∃ m, Held F G (a,true) m := by
  obtain ⟨m,hm⟩ := channel_some F (post a 2)
  obtain ⟨s,hs⟩ := channel_some G m
  have le := fork_mono h hm hs a
  have eq := fork_top a s (by simpa [post,forkCost] using le)
  rw [eq] at hs
  exact ⟨m,hm,hs⟩

theorem low_held {e : ℝ} (h : LedgerSafe forkPlant F G)
    (hv : ∀ i, variation (redraw forkPlant F G i) (forkPlant.p i) ≤ e)
    (small : e < 1/4) (a : Bool) : ∃ m, Held F G (a,false) m := by
  by_contra out
  have hm := (margin_decoder forkPlant (fun _ => trivial) F G e).mpr ⟨h,hv⟩
  have jump : ∀ s, 0 < (rowOnly Unit Bool (mix F G)).p ((),post a 0) s →
      2 ≤ forkPlant.peak () s a := by
    rintro ⟨⟨⟩,s⟩ pos
    have u := ((row_pos _ _ _).mp pos).2
    obtain ⟨m,hr,hs⟩ := (mix_pos F G _ _).mp u
    have le := fork_mono h hr hs a
    obtain ⟨j,rfl,lb⟩ := fork_high a s (k := 1) (by decide) (by
      simpa [post,forkCost] using le)
    have ne : j ≠ 0 := by
      intro z
      subst j
      exact out ⟨m,hr,hs⟩
    change 2 ≤ forkCost (post a j) a
    simp [post,forkCost]
    omega
  have g := bill_barrier hm (fun _ => rfl) () trivial ((),post a 0) a 2
    (by simp [forkPlant,post,forkCost]) jump
  exact not_le.mpr small (by simpa [forkPlant,post,forkMass] using g)

/-- Below excess 1/4, both ends of each arm must keep a label.
These four labels exhaust the available alphabet. -/
theorem all_held {e : ℝ} (h : LedgerSafe forkPlant F G)
    (hv : ∀ i, variation (redraw forkPlant F G i) (forkPlant.p i) ≤ e)
    (small : e < 1/4) (m : Four) : ∃ u, Held F G u m := by
  have keep (u : Four) : ∃ v, Held F G u v := by
    rcases u with ⟨a,b⟩
    cases b
    · exact low_held h hv small a
    exact high_held h a
  choose f hf using keep
  have inj : Function.Injective f := by
    intro x y eq
    have hy := hf y
    rw [← eq] at hy
    exact marker_distinct _ _ (fork_mono h (hf x).1 hy.2) (fork_mono h hy.1 (hf x).2)
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj m
  exact ⟨u,hu ▸ hf u⟩

def onMask (B : Site → Prop) (r : Site) : ℝ := if B r then 1 else 0

def forkEvent (B : Site → Prop) := ∑ r, forkMass r * onMask B r

theorem forced_set {e : ℝ} (hv : ∀ i, variation (redraw forkPlant F G i)
    (forkPlant.p i) ≤ e) (S U : Site → Prop)
    (jump : ∀ r m s, 0 < F.p r m → 0 < G.p m s → S r → U s) :
    forkEvent S - forkEvent U ≤ e := by
  have le := hv ()
  rw [direct_variation] at le
  have ev := (test_le_variation _ _ (onMask U) (fun _ => by
    unfold onMask
    split <;> norm_num)).trans le
  apply le_trans _ ev
  apply sub_le_sub_right
  change forkEvent S ≤ ∑ s, nextMass forkMass (mix F G) s * onMask U s
  simp only [forkEvent,nextMass,sum_mul]
  rw [sum_comm (f := fun s r => forkMass r * (mix F G).p r s * onMask U s)]
  refine sum_le_sum fun r _ => ?_
  calc
    _ = ∑ s, forkMass r * (mix F G).p r s * onMask S r := by
      rw [← sum_mul,← mul_sum,Channel.rows,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      rcases ((mix F G).nn r s).eq_or_lt with z|pos
      · simp [← z]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (fork_live r).le pos.le)
      obtain ⟨m,hr,hs⟩ := (mix_pos F G r s).mp pos
      unfold onMask
      by_cases mem : S r
      · rw [ite_eq_left mem,ite_eq_left (jump _ _ _ hr hs mem)]
      rw [ite_eq_right mem]
      split <;> norm_num

theorem fork_random_lower {e : ℝ} (h : LedgerSafe forkPlant F G)
    (hv : ∀ i, variation (redraw forkPlant F G i) (forkPlant.p i) ≤ e) :
    1/6 ≤ e := by
  by_cases large : 1/4 ≤ e
  · linarith
  have le := forced_set hv (fun _ => True) (fun s => s ≠ none) (by
    intro r m s _ hs _ eq
    subst s
    obtain ⟨u,hu⟩ := all_held h hv (lt_of_not_ge large) m
    have g := (marker_pos u).trans (fork_mono h hu.1 hs u.1)
    exact Nat.not_succ_le_zero _ g)
  norm_num [forkEvent,onMask,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,
    forkMass,three_terms] at le
  exact le

def lightSide (a : Bool) (r : Site) :=
  r = none ∨ 1 ≤ forkCost r a ∨ 2 ≤ forkCost r (!a)

def raisedSide (a : Bool) (s : Site) :=
  1 ≤ forkCost s a ∨ 3 ≤ forkCost s (!a)

theorem side_gap (a : Bool) : forkEvent (lightSide a) - forkEvent (raisedSide a) = 1/4 := by
  cases a <;> norm_num [forkEvent,onMask,lightSide,raisedSide,Fintype.sum_option,
    Fintype.sum_prod_type,Fintype.sum_bool,forkMass,forkCost,three_terms]

theorem marker_high (v : Four) (a : Bool) (h : 2 ≤ forkCost (marker v) a) :
    3 ≤ forkCost (marker v) a := by
  rcases v with ⟨b,u⟩
  cases u <;> by_cases q : b = a <;> simp [marker,post,forkCost,q] at *

theorem fork_deterministic_lower {e : ℝ} (f : Site → Four)
    (h : LedgerSafe forkPlant (deterministic f) G)
    (hv : ∀ i, variation (redraw forkPlant (deterministic f) G i) (forkPlant.p i) ≤ e) :
    1/4 ≤ e := by
  by_contra! small
  obtain ⟨u,hu⟩ := all_held h hv small (f none)
  apply not_le.mpr small
  rw [← side_gap u.1]
  apply forced_set hv
  intro r m s hr hs mem
  rcases mem with rfl|left|right
  · have eq := (deterministic_pos _ _ _).mp hr
    subst m
    exact Or.inl ((marker_pos u).trans (fork_mono h hu.1 hs u.1))
  · exact Or.inl (left.trans (fork_mono h hr hs u.1))
  · obtain ⟨v,lh⟩ := all_held h hv small m
    have hit := marker_high v (!u.1) (right.trans (fork_mono h hr lh.2 (!u.1)))
    exact Or.inr (hit.trans (fork_mono h lh.1 hs (!u.1)))

end Seam

#print axioms Seam.three_terms
#print axioms Seam.fork_live
#print axioms Seam.fork_high
#print axioms Seam.fork_top
#print axioms Seam.marker_pos
#print axioms Seam.marker_distinct
#print axioms Seam.fork_mono
#print axioms Seam.high_held
#print axioms Seam.low_held
#print axioms Seam.all_held
#print axioms Seam.forced_set
#print axioms Seam.fork_random_lower
#print axioms Seam.side_gap
#print axioms Seam.marker_high
#print axioms Seam.fork_deterministic_lower
