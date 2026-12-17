import Adaptive
import Refinement
import Fiber

/-! Adaptive minimax width after observing an arbitrary ordered design.
The initial log is part of the interaction, so the continuation may depend on
every old reading. The separate energy decision below uses seven grid tones. -/
namespace M9.MultiGap

open Adaptive

/-- Coverage by the old endpoints and an unordered list of extra visits. -/
def CoverWith (gs ps : List Nat) (r : Nat) : Prop :=
  ∀ x ≤ gs.sum, ∃ p ∈ Grid.marks gs ++ ps, Grid.ticks x p ≤ r

private theorem partition_size (g : Nat) (ps : List Nat) :
    (ps.filter (· < g)).length + (ps.filter (g ≤ ·)).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p < g
    · simp [h, Nat.not_le.mpr h, ih, Nat.succ_add]
    · simp [h, Nat.le_of_not_gt h]
      omega

/-- Split unordered visits at the end of each old gap. Visits across a
boundary cannot improve on the boundary probe. Repetitions still cost slots. -/
theorem visits_lower (gs ps : List Nat) (r : Nat) (hc : CoverWith gs ps r) :
    Grid.minimumNew gs r ≤ ps.length := by
  induction gs generalizing ps with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    let left := ps.filter (· < g)
    let right := (ps.filter (g ≤ ·)).map (· - g)
    have hleft : g ≤ (left.length + 1) * (2*r+1) := by
      apply capacity_from_visits
      intro x hx
      obtain ⟨p, hp, hd⟩ := hc x (by simp; omega)
      rcases List.mem_append.mp hp with hp | hp
      · simp only [Grid.marks, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨q, _, rfl⟩
        · exact ⟨0, by simp, hd⟩
        · exact ⟨g, by simp, by unfold Grid.ticks at *; omega⟩
      · by_cases h : p < g
        · exact ⟨p, by simp [left, hp, h], hd⟩
        · exact ⟨g, by simp, by unfold Grid.ticks at *; omega⟩
    have hright : CoverWith gs right r := by
      intro x hx
      obtain ⟨p, hp, hd⟩ := hc (g+x) (by simp; omega)
      have hz : 0 ∈ Grid.marks gs ++ right := List.mem_append_left _ (Grid.zero_mem_marks gs)
      rcases List.mem_append.mp hp with hp | hp
      · simp only [Grid.marks, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · exact ⟨0, hz, by unfold Grid.ticks at *; omega⟩
        · exact ⟨q, List.mem_append_left _ hq, by unfold Grid.ticks at *; omega⟩
      · by_cases h : g ≤ p
        · exact ⟨p-g, List.mem_append_right _ (List.mem_map_of_mem
              (by simp [hp, h] : p ∈ ps.filter (g ≤ ·))), by unfold Grid.ticks at *; omega⟩
        · exact ⟨0, hz, by unfold Grid.ticks at *; omega⟩
    have h₁ := (Grid.single_cost_iff g left.length r).mpr hleft
    have h₂ := ih right hright
    have hlen : left.length + right.length = ps.length := by
      simpa [left, right] using partition_size g ps
    change (g-1)/(2*r+1) + Grid.minimumNew gs r ≤ ps.length
    omega

/-- Construct exactly the optimal number of slots by refining each gap. -/
theorem visits_attained (gs : List Nat) (r : Nat) :
    ∃ ps, ps.length = Grid.minimumNew gs r ∧ CoverWith gs ps r := by
  induction gs with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro x hx
    exact ⟨0, by simp [Grid.marks], by simp at hx; simp [hx, Grid.ticks]⟩
  | cons g gs ih =>
    let j := (g-1)/(2*r+1)
    have hg := (Grid.single_cost_iff g j r).mp (Nat.le_refl _)
    obtain ⟨part, hl, hs, hb⟩ := Grid.split_capacity (j+1) g (2*r+1) hg
    cases part with
    | nil => simp at hl
    | cons a rest =>
      obtain ⟨inside, hi, hm⟩ := interior_marks a rest
      obtain ⟨right, hr, hcover⟩ := ih
      let ps := inside ++ right.map (g + ·)
      refine ⟨ps, ?_, ?_⟩
      · simp only [ps, List.length_append, hi, List.length_map, hr, Grid.minimumNew]
        simp only [List.length_cons] at hl
        omega
      · intro x hx
        by_cases h : x ≤ g
        · obtain ⟨p, hp, hn⟩ := (Grid.covers_iff_gaps _ r).mpr hb x (hs ▸ h)
          rw [hm, hs] at hp
          refine ⟨p, ?_, by rcases hn with ⟨_, _⟩; unfold Grid.ticks; omega⟩
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | hp | rfl
          · exact List.mem_append_left _ (Grid.zero_mem_marks _)
          · exact List.mem_append_right _ (List.mem_append_left _ hp)
          · exact List.mem_append_left _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨0, Grid.zero_mem_marks gs, by simp⟩))
        · obtain ⟨q, hq, hd⟩ := hcover (x-g) (by simp at hx; omega)
          refine ⟨g+q, ?_, by unfold Grid.ticks at *; omega⟩
          rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))
          · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hq))

/-- Perform every initial visit before consulting the adaptive continuation. -/
def premeasure {X : Type} {k : Nat} :
    (xs : List X) → (List Nat → Policy X k) → Policy X (k + xs.length)
  | [], tail => tail []
  | x :: xs, tail => .ask x (fun y => premeasure xs (fun ys => tail (y :: ys)))

theorem premeasure_path {X : Type} {k : Nat} (xs : List X)
    (tail : List Nat → Policy X k) (a : Nat → X → Nat) :
    ∃ ys, (run a (premeasure xs tail)).map Prod.fst =
      xs ++ (run a (tail ys)).map Prod.fst := by
  induction xs generalizing tail with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    let y := a (k + xs.length) x
    obtain ⟨ys, h⟩ := ih (fun zs => tail (y :: zs))
    exact ⟨y :: ys, congrArg (x :: ·) h⟩

def clip (H p : Nat) : Site H := ⟨min p H, by omega⟩
def oldSlots (gs : List Nat) := (Grid.marks gs).map (clip gs.sum)

theorem multi_gap_adaptive_width_iff (gs : List Nat) (k e W : Nat) :
    (∃ tail : List Nat → Policy (Site gs.sum) k,
      Width (premeasure (oldSlots gs) tail) e W) ↔
    2*e ≤ W ∧ Grid.minimumNew gs (W-2*e) ≤ k := by
  constructor
  · rintro ⟨tail, hw⟩
    let P := premeasure (oldSlots gs) tail
    let a := fun (_ : Nat) (_ : Site gs.sum) => e
    let slots := (run a P).map Prod.fst
    obtain ⟨ys, hpath⟩ := premeasure_path (oldSlots gs) tail a
    let extra := (run a (tail ys)).map Prod.fst
    have heq : slots = oldSlots gs ++ extra := hpath
    have hn : slots ≠ [] := by
      have hm := List.mem_append_left extra
        (List.mem_map_of_mem (f := clip gs.sum) (Grid.zero_mem_marks gs))
      rw [heq]
      exact List.ne_nil_of_mem hm
    let D := along slots hn
    have hrad : 2*e + radius D ≤ W := adaptive_radius_le P hn hw
    have hcov := (Grid.radius_le_iff_witness D (W-2*e)).mp (by omega)
    have hc : CoverWith gs (extra.map Fin.val) (W-2*e) := by
      intro x hx
      obtain ⟨i, hi⟩ := hcov ⟨x, by omega⟩
      have hm : slots.get i ∈ oldSlots gs ++ extra := by
        rw [← heq]
        exact slots.get_mem i
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hp, hv⟩ := List.mem_map.mp hm
        have hv' := congrArg Fin.val hv
        change min p gs.sum = _ at hv'
        rw [Nat.min_eq_left (Grid.mark_bound _ hp)] at hv'
        exact ⟨p, List.mem_append_left _ hp, hv' ▸ hi⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hm), hi⟩
    have hb := visits_lower _ _ _ hc
    have hl := run_length_le (tail ys) a
    simp only [extra, List.length_map] at hb
    exact ⟨by omega, by omega⟩
  · rintro ⟨he, hcost⟩
    let r := W-2*e
    obtain ⟨ps, hl, hc⟩ := visits_attained gs r
    let extra := ps.map (clip gs.sum)
    let tail := fun _ : List Nat => scheduled k extra
    refine ⟨tail, ?_⟩
    have heq : W = 2*e+r := by dsimp [r]; omega
    rw [heq]
    apply width_of_path_cover
    intro a x
    obtain ⟨ys, hpath⟩ := premeasure_path (oldSlots gs) tail a
    rw [hpath, show tail ys = scheduled k extra from rfl, scheduled_visits k extra
      (by simpa [extra, hl] using hcost)]
    obtain ⟨p, hp, hd⟩ := hc x.val (Nat.le_of_lt_succ x.isLt)
    refine ⟨clip gs.sum p, ?_, ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (List.mem_map_of_mem hp)
      · exact List.mem_append_right _ (List.mem_map_of_mem hp)
    · change Grid.ticks x.val (min p gs.sum) ≤ r
      have hx := x.isLt
      unfold Grid.ticks at *
      omega

#print axioms visits_lower
#print axioms visits_attained
#print axioms premeasure_path
#print axioms multi_gap_adaptive_width_iff
end M9.MultiGap

namespace M9.EnergyPolicy

abbrev Tone := Fin 7
abbrev Profile := Tone → Nat

def Legal (f : Profile) := ∀ x z, f x ≤ f z + Grid.ticks x.val z.val
def Q (f : Profile) := f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 +
  f 4 ^ 2 + f 5 ^ 2 + f 6 ^ 2

theorem grid_energy (f : Profile) : Q f = squaredBudget [0,1,2,3,4,5,6] f := by
  simp [Q, squaredBudget, Nat.pow_two, Nat.add_assoc]

/-- The flag selects which *old log* was observed. -/
def Old (b : Bool) (f : Profile) :=
  f 0 = (if b then 1 else 3) ∧ f 2 = (if b then 1 else 3) ∧
  f 4 = (if b then 3 else 1) ∧ f 6 = (if b then 3 else 1)

def hot (b : Bool) : Tone := if b then 5 else 1
def cold (b : Bool) : Tone := if b then 1 else 5
def profile (b : Bool) (h c : Nat) (x : Tone) :=
  if x = hot b then h else if x = cold b then c else if x = 3 then 2
  else if (if b then 4 ≤ x.val else x.val ≤ 2) then 3 else 1

theorem model_legal : ∀ b (i j : Fin 3),
    Legal (profile b (2+i.val) j.val) ∧ Old b (profile b (2+i.val) j.val) := by
  unfold Legal Old
  decide

private theorem tone_cases : ∀ x : Tone, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨
    x = 4 ∨ x = 5 ∨ x = 6 := by decide

/-- Both fibers are full Cartesian products of the high and low intervals.
The 1-Lipschitz constraints force the shared midpoint 3 to have value 2. -/
theorem old_fiber_exact (f : Profile) (b : Bool) (hl : Legal f) (ho : Old b f) :
    ∃ i j : Fin 3, f = profile b (2+i.val) j.val := by
  have h12 := hl 1 2
  have h21 := hl 2 1
  have h23 := hl 2 3
  have h32 := hl 3 2
  have h34 := hl 3 4
  have h43 := hl 4 3
  have h45 := hl 4 5
  have h54 := hl 5 4
  change f 1 ≤ f 2 + 1 at h12
  change f 2 ≤ f 1 + 1 at h21
  change f 2 ≤ f 3 + 1 at h23
  change f 3 ≤ f 2 + 1 at h32
  change f 3 ≤ f 4 + 1 at h34
  change f 4 ≤ f 3 + 1 at h43
  change f 4 ≤ f 5 + 1 at h45
  change f 5 ≤ f 4 + 1 at h54
  rcases ho with ⟨h0, h2, h4, h6⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 h2 h4 h6
  · have h3 : f 3 = 2 := by omega
    have h1 : 2 + (f 1 - 2) = f 1 := by omega
    refine ⟨⟨f 1 - 2, by omega⟩, ⟨f 5, by omega⟩, ?_⟩
    funext x
    rcases tone_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [profile, h0, h1, h2, h3, h4, h6]
  · have h3 : f 3 = 2 := by omega
    have h5 : 2 + (f 5 - 2) = f 5 := by omega
    refine ⟨⟨f 5 - 2, by omega⟩, ⟨f 1, by omega⟩, ?_⟩
    funext x
    rcases tone_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [profile, h0, h2, h3, h4, h5, h6]

theorem branch_energy : ∀ b (i j : Fin 3),
    Q (profile b (2+i.val) j.val) = 24 + (2+i.val)^2 + j.val^2 := by decide

theorem branch_gate {f : Profile} {b : Bool} (hl : Legal f) (ho : Old b f) :
    Q f < 40 ↔ f (hot b) < 4 := by
  obtain ⟨i, j, rfl⟩ := old_fiber_exact f b hl ho
  exact (show ∀ b (i j : Fin 3), Q (profile b (2+i.val) j.val) < 40 ↔
    profile b (2+i.val) j.val (hot b) < 4 by decide) b i j

def next (f : Profile) : Tone := if f 0 = 3 then 1 else 5
def SameOld (f g : Profile) :=
  f 0 = g 0 ∧ f 2 = g 2 ∧ f 4 = g 4 ∧ f 6 = g 6
def Certifies (f : Profile) (s : Tone) :=
  ∀ g, Legal g → SameOld f g → f s = g s → Q g < 40

/-- Competing worlds range over *all* legal profiles with the same readings,
including unsafe worlds outside the target safe family. -/
theorem adaptive_certifies {f : Profile} {b : Bool} (hl : Legal f) (ho : Old b f)
    (hs : Q f < 40) : Certifies f (next f) := by
  intro g hg hsmo hread
  obtain ⟨a, c, d, z⟩ := hsmo
  have hgo : Old b g := by
    unfold Old at *
    rwa [← a, ← c, ← d, ← z]
  have hn : next f = hot b := by
    have hf := ho.1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf <;> simp [hot, next, hf]
  apply (branch_gate hg hgo).mpr
  rw [hn] at hread
  rw [← hread]
  exact (branch_gate hl ho).mp hs

theorem no_fixed_certifier (s : Tone) :
    ∃ f b, Legal f ∧ Old b f ∧ Q f < 40 ∧ ¬ Certifies f s := by
  have witness : ∀ s : Tone, ∃ b : Bool, profile b 3 0 s = profile b 4 0 s := by decide
  obtain ⟨b, hs⟩ := witness s
  have hlow := model_legal b 1 0
  have hhigh := model_legal b 2 0
  have hq := (show ∀ b, Q (profile b 3 0) = 33 ∧ Q (profile b 4 0) = 40 by decide) b
  have same := (show ∀ b, SameOld (profile b 3 0) (profile b 4 0) by
    unfold SameOld; decide) b
  refine ⟨profile b 3 0, b, hlow.1, hlow.2, by omega, ?_⟩
  intro cert
  have bad := cert _ hhigh.1 same hs
  change Q (profile b 4 0) < 40 at bad
  omega

def SafeFamily (f : Profile) := Legal f ∧ (∃ b, Old b f) ∧ Q f < 40

/-- The adaptive action depends only on the old log. Its certificates are
valid against all legal worlds, and every fixed action misses a safe world. -/
theorem one_probe_separation :
    (∀ f g, SameOld f g → next f = next g) ∧
    (∀ f, SafeFamily f → Certifies f (next f)) ∧
    ∀ s, ∃ f, SafeFamily f ∧ ¬ Certifies f s := by
  refine ⟨fun f g h => by simp only [next, h.1], ?_, ?_⟩
  · rintro f ⟨hf, ⟨b, hb⟩, hs⟩
    exact adaptive_certifies hf hb hs
  · intro s
    obtain ⟨f, b, hl, ho, hq, hmiss⟩ := no_fixed_certifier s
    exact ⟨f, ⟨hl, ⟨b, ho⟩, hq⟩, hmiss⟩

/-- Exact energy diameter after each single probe. A fixed reading at the hot
tone leaves four units of energy width; at the cold tone it leaves twelve.
Repeating a determined site leaves sixteen. Each bound is attained. -/
def postWidth (b : Bool) (s : Tone) :=
  if s = hot b then 4 else if s = cold b then 12 else 16

theorem post_width_exact (b : Bool) (s : Tone) :
    (∀ f g, Legal f → Legal g → Old b f → Old b g → f s = g s →
      Q f ≤ Q g + postWidth b s) ∧
    ∃ f g, Legal f ∧ Legal g ∧ Old b f ∧ Old b g ∧
      f s = g s ∧ Q f = Q g + postWidth b s := by
  let p := fun (i j : Fin 3) => profile b (2+i.val) j.val
  constructor
  · intro f g hf hg hfo hgo hsame
    obtain ⟨i, j, rfl⟩ := old_fiber_exact f b hf hfo
    obtain ⟨k, l, rfl⟩ := old_fiber_exact g b hg hgo
    have finite : ∀ b s (i j k l : Fin 3),
        profile b (2+i.val) j.val s = profile b (2+k.val) l.val s →
        Q (profile b (2+i.val) j.val) ≤ Q (profile b (2+k.val) l.val) + postWidth b s := by
      set_option maxRecDepth 10000 in decide
    exact finite b s i j k l hsame
  · have attained : ∀ b s, ∃ i j k l : Fin 3,
        profile b (2+i.val) j.val s = profile b (2+k.val) l.val s ∧
        Q (profile b (2+i.val) j.val) = Q (profile b (2+k.val) l.val) + postWidth b s := by
      set_option maxRecDepth 10000 in decide
    obtain ⟨i, j, k, l, hs, hq⟩ := attained b s
    exact ⟨p i j, p k l, (model_legal ..).1, (model_legal ..).1,
      (model_legal ..).2, (model_legal ..).2, hs, hq⟩

theorem greedy_unique : ∀ b s, postWidth b (hot b) ≤ postWidth b s ∧
    (postWidth b s = postWidth b (hot b) ↔ s = hot b) := by decide

#print axioms grid_energy
#print axioms model_legal
#print axioms old_fiber_exact
#print axioms branch_energy
#print axioms branch_gate
#print axioms adaptive_certifies
#print axioms no_fixed_certifier
#print axioms one_probe_separation
#print axioms post_width_exact
#print axioms greedy_unique
end M9.EnergyPolicy

namespace M9.ModularEnergy

/-- One independent nonnegative uncertainty interval with attainable endpoints. -/
structure Band where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi

def gain (b : Band) := b.hi^2 - b.lo^2
def gains (bs : List Band) := bs.map gain

theorem endpoint_energy_gap (bs : List Band) :
    (bs.map (fun b => b.hi^2)).sum =
      (bs.map (fun b => b.lo^2)).sum + (gains bs).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h : b.lo^2 ≤ b.hi^2 := by
      simpa only [Nat.pow_two] using Nat.mul_le_mul b.ordered b.ordered
    simp only [gains, List.map_cons, List.sum_cons] at *
    change b.hi^2 + _ = b.lo^2 + _ + (b.hi^2 - b.lo^2 + (bs.map gain).sum)
    omega

/-- Select any distinct coordinates of a product, observing their exact
values. A selected interval collapses to a singleton; the others retain
their original endpoints. This records one realized path, also for a policy
which selected the coordinates sequentially from the observations. -/
inductive Probe : List Band → List Nat → List Band → Prop
  | nil : Probe [] [] []
  | skip {bs picked after} (b : Band) (p : Probe bs picked after) :
      Probe (b :: bs) picked (b :: after)
  | observe {bs picked after} (b : Band) (x : Nat) (hx : b.lo ≤ x ∧ x ≤ b.hi)
      (p : Probe bs picked after) :
      Probe (b :: bs) (gain b :: picked) (⟨x, x, Nat.le_refl x⟩ :: after)

theorem Probe.accounting {bs picked after} (p : Probe bs picked after) :
    picked.Sublist (gains bs) ∧ (gains bs).sum = picked.sum + (gains after).sum := by
  induction p with
  | nil => exact ⟨List.Sublist.slnil, rfl⟩
  | skip b p ih =>
    obtain ⟨hsub, hs⟩ := ih
    exact ⟨hsub.cons _, by simp [gains, hs, Nat.add_left_comm] at *⟩
  | observe b x hx p ih =>
    obtain ⟨hsub, hs⟩ := ih
    refine ⟨hsub.cons_cons _, ?_⟩
    simp only [gains, List.map_cons, List.sum_cons] at *
    simp [gain, hs, Nat.add_assoc]

private theorem marginal_le (xs : List Nat) (a k : Nat) (h : ∀ x ∈ xs, x ≤ a) :
    (xs.take (k+1)).sum ≤ a + (xs.take k).sum := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simpa using h x List.mem_cons_self
    | succ k =>
      have ht := ih k (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.take_succ_cons, List.sum_cons]
      omega

private theorem top_sum {ys xs : List Nat} (hsub : ys.Sublist xs)
    (hdesc : xs.Pairwise (· ≥ ·)) (k : Nat) (hlen : ys.length ≤ k) :
    ys.sum ≤ (xs.take k).sum := by
  induction hsub generalizing k with
  | slnil => simp
  | @cons ys xs a _ ih =>
    obtain ⟨hb, ht⟩ := List.pairwise_cons.mp hdesc
    cases k with
    | zero => simpa using ih ht 0 hlen
    | succ k =>
      have h₁ := ih ht (k+1) hlen
      have h₂ := marginal_le xs a k hb
      simpa only [List.take_succ_cons, List.sum_cons] using Nat.le_trans h₁ h₂
  | @cons_cons ys xs a _ ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      have ht := ih (List.pairwise_cons.mp hdesc).2 k (by simpa using hlen)
      simpa only [List.take_succ_cons, List.sum_cons] using Nat.add_le_add_left ht a

theorem greedy_attains (bs : List Band) (k : Nat) :
    ∃ after, Probe bs ((gains bs).take k) after := by
  induction bs generalizing k with
  | nil => exact ⟨[], by simpa [gains] using Probe.nil⟩
  | cons b bs ih =>
    cases k with
    | zero =>
      obtain ⟨after, hp⟩ := ih 0
      exact ⟨b :: after, Probe.skip b hp⟩
    | succ k =>
      obtain ⟨after, hp⟩ := ih k
      exact ⟨_, Probe.observe b b.lo ⟨Nat.le_refl _, b.ordered⟩ hp⟩

/-- For independent noiseless coordinate probes, first ordering by descending
energy widths and querying the first k maximizes energy-width reduction
against every realized choice of at most k distinct coordinates. -/
theorem greedy_top_k {bs picked after} (p : Probe bs picked after)
    (desc : (gains bs).Pairwise (· ≥ ·)) (k : Nat) (budget : picked.length ≤ k) :
    picked.sum ≤ ((gains bs).take k).sum ∧
      (gains bs).sum - ((gains bs).take k).sum ≤ (gains after).sum := by
  obtain ⟨hsub, heq⟩ := p.accounting
  have h := top_sum hsub desc k budget
  exact ⟨h, by omega⟩

#print axioms endpoint_energy_gap
#print axioms Probe.accounting
#print axioms greedy_attains
#print axioms greedy_top_k
end M9.ModularEnergy
