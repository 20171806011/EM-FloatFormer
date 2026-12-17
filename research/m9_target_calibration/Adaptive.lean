import Bridge

/-! A deterministic policy may stop early, repeat tones, and choose a new
tone as a function of all preceding replies. Noise may vary at every visit. -/
namespace M9.Adaptive

variable {X : Type}

/-- The index bounds the number of remaining visits. The branching function
uses the reading from the visit at the root. -/
inductive Policy (X : Type) : Nat → Type
  | stop : Policy X k
  | ask (x : X) (next : Nat → Policy X k) : Policy X (k+1)

/-- Round-indexed oracles allow different replies on repeated visits. -/
def run (reply : Nat → X → Nat) : {k : Nat} → Policy X k → List (X × Nat)
  | _, .stop => []
  | n+1, .ask x next => (x, reply n x) :: run reply (next (reply n x))

theorem run_length_le {k : Nat} (P : Policy X k) (a : Nat → X → Nat) :
    (run a P).length ≤ k := by
  induction P with
  | stop => simp [run]
  | ask x next ih => simpa [run] using Nat.succ_le_succ (ih _)

/-- Changing the observation law away from the first realized path cannot
alter that path. Every branch taken is recomputed from the current reply. -/
theorem replay {k : Nat} (P : Policy X k) (a b : X → Nat)
    (agree : ∀ v ∈ run (fun _ => a) P, b v.1 = a v.1) :
    run (fun _ => b) P = run (fun _ => a) P := by
  induction P with
  | stop => rfl
  | ask x next ih =>
    have hx := agree (x, a x) (by simp [run])
    change b x = a x at hx
    simp only [run, hx, List.cons.injEq, true_and]
    exact ih _ (fun v hv => agree v (List.mem_cons_of_mem _ hv))

/-- Both endpoint readings are available before new probes. -/
def endpoints (u v : X) {k : Nat} (tail : Nat → Nat → Policy X k) : Policy X (k+2) :=
  .ask u (fun a => .ask v (fun b => tail a b))

abbrev Site (H : Nat) := Fin (H+1)

def along {H : Nat} (slots : List (Site H)) (hslots : slots ≠ []) :
    Design (Site H) (Fin slots.length) where
  sites := Grid.finPoints _ (by omega)
  probes := Grid.finPoints _ (List.length_pos_iff.mpr hslots)
  loc := slots.get
  dist := fun a b => Grid.ticks a.val b.val
  self := by intro a; simp [Grid.ticks]
  symm := by intro a b; simp only [Grid.ticks]; omega
  triangle := by intro a b c; simp only [Grid.ticks]; omega

def legal {H : Nat} (e : Nat) (f : Site H → Nat) (a : Nat → Site H → Nat) : Prop :=
  (∀ x z, f x ≤ f z + Grid.ticks x.val z.val) ∧
  ∀ j x, f x ≤ a j x + e ∧ a j x ≤ f x + e

def peak {H : Nat} (f : Site H → Nat) := (Grid.finPoints (H+1) (by omega)).maximum f

/-- Every pair of legal devices and round-indexed observations that produce the
same actual interaction must have budgets no more than W apart in either order. -/
def Width {H k : Nat} (P : Policy (Site H) k) (e W : Nat) : Prop :=
  ∀ f g a b, legal e f a → legal e g b → run a P = run b P →
    peak f ≤ peak g + W

/-- The actual all-e path of any nonempty interaction must attain the same
necessary covering radius as a fixed design. -/
theorem adaptive_radius_le {H k e W : Nat} (P : Policy (Site H) k)
    (hn : ((run (fun _ _ => e) P).map Prod.fst) ≠ [])
    (hw : Width P e W) :
    2*e + radius (along _ hn) ≤ W := by
  let slots := (run (fun _ _ => e) P).map Prod.fst
  let D := along slots hn
  obtain ⟨_, hhigh, h0, h1⟩ := extremal_pair D e
  let hi := fun x => 2*e + near D x
  let a := fun x => e + near D x
  have hhi : legal e hi (fun _ => a) := by
    refine ⟨hhigh.1, ?_⟩
    intro _ x
    dsimp [hi, a]
    omega
  have hlo : legal (H := H) e (fun _ => 0) (fun _ _ => e) :=
    ⟨fun _ _ => Nat.zero_le _, fun _ _ => by simp⟩
  have same : run (fun _ => a) P = run (fun _ _ => e) P := by
    apply replay
    intro v hv
    have hm : v.1 ∈ slots := List.mem_map_of_mem hv
    obtain ⟨i, hiLoc⟩ := List.get_of_mem hm
    have hnear := near_probe D i
    change near D (slots.get i) = 0 at hnear
    rw [hiLoc] at hnear
    simp [a, hnear]
  have result := hw _ _ _ _ hhi hlo same
  change peak (fun _ : Site H => 0) = 0 at h0
  change peak hi = 2*e + radius D at h1
  rw [h0, h1] at result
  simpa using result

/-- Padded enumeration of an integer ball. Near a boundary it may contain
duplicates or points outside the grid; the cardinality bound remains valid. -/
def ball (p r : Nat) : List Nat :=
  (List.range (2*r+1)).map (fun j => p+j-r)

theorem mem_ball {x p r : Nat} (h : Grid.ticks x p ≤ r) : x ∈ ball p r := by
  simp only [Grid.ticks] at h
  exact List.mem_map.mpr ⟨x+r-p, List.mem_range.mpr (by omega), by omega⟩

def balls (r : Nat) : List Nat → List Nat
  | [] => []
  | p :: ps => ball p r ++ balls r ps

theorem mem_balls {r x p : Nat} {ps : List Nat} (hp : p ∈ ps)
    (h : Grid.ticks x p ≤ r) : x ∈ balls r ps := by
  induction ps with
  | nil => cases hp
  | cons a as ih =>
    rcases List.mem_cons.mp hp with he | hm
    · subst a
      exact List.mem_append_left _ (mem_ball h)
    · exact List.mem_append_right _ (ih hm)

theorem balls_length (ps : List Nat) (r : Nat) :
    (balls r ps).length = ps.length * (2*r+1) := by
  induction ps with
  | nil => simp [balls]
  | cons a as ih => simp [balls, ball, ih, Nat.succ_mul, Nat.add_comm]

/-- Endpoint balls cover at most r+1 grid points each, and every other probe
covers at most 2r+1. This count needs no ordering or uniqueness of the probes. -/
theorem capacity_from_visits {H r : Nat} (ps : List Nat)
    (cover : ∀ x ≤ H, ∃ p ∈ 0 :: H :: ps, Grid.ticks x p ≤ r) :
    H ≤ (ps.length+1)*(2*r+1) := by
  let left := List.range (r+1)
  let right := (List.range (r+1)).map (fun j => H-j)
  have hsub : List.range (H+1) ⊆ left ++ right ++ balls r ps := by
    intro x hx
    have hxH : x ≤ H := Nat.le_of_lt_succ (List.mem_range.mp hx)
    obtain ⟨p, hp, hd⟩ := cover x hxH
    simp only [List.mem_cons] at hp
    rcases hp with hp | hp | hp
    · subst p
      simp only [Grid.ticks] at hd
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.mpr (by omega)))
    · subst p
      simp only [Grid.ticks] at hd
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨H-x, List.mem_range.mpr (by omega), by omega⟩))
    · exact List.mem_append_right _ (mem_balls hp hd)
  have hlen := List.nodup_range.length_le_of_subset hsub
  simp only [left, right, List.length_append, List.length_map, List.length_range, balls_length] at hlen
  rw [Nat.succ_mul]
  omega

theorem adaptive_capacity {H k e r : Nat} (tail : Nat → Nat → Policy (Site H) k)
    (hw : Width (endpoints 0 (Fin.last H) tail) e (2*e+r)) :
    H ≤ (k+1)*(2*r+1) := by
  let P := endpoints 0 (Fin.last H) tail
  let extras := run (fun _ _ => e) (tail e e)
  let slots : List (Site H) := 0 :: Fin.last H :: extras.map Prod.fst
  have hn : slots ≠ [] := by simp [slots]
  have hr := adaptive_radius_le (e := e) P (show slots ≠ [] from hn) hw
  let D := along slots hn
  have hr' : radius D ≤ r := by
    change 2*e + radius D ≤ 2*e + r at hr
    omega
  let ps := (extras.map Prod.fst).map Fin.val
  have hc := capacity_from_visits (H := H) (r := r) ps (by
    intro x hx
    obtain ⟨i, hi⟩ := (Grid.radius_le_iff_witness D r).mp hr' ⟨x, by omega⟩
    have hslot := slots.get_mem i
    refine ⟨(slots.get i).val, ?_, hi⟩
    exact List.mem_map_of_mem (f := Fin.val) hslot)
  have hl : ps.length ≤ k := by simpa [ps, extras] using run_length_le (tail e e) (fun _ _ => e)
  exact Nat.le_trans hc (Nat.mul_le_mul_right _ (by omega))

/-- Follow a fixed list, ignoring every observed reading, up to the depth bound. -/
def scheduled : (k : Nat) → List X → Policy X k
  | 0, _ => .stop
  | _+1, [] => .stop
  | k+1, p :: ps => .ask p (fun _ => scheduled k ps)

theorem scheduled_visits (k : Nat) (ps : List X) (hlen : ps.length ≤ k)
    (a : Nat → X → Nat) : (run a (scheduled k ps)).map Prod.fst = ps := by
  induction k generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons x xs => simp at hlen
  | succ k ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [scheduled, run, List.map_cons, List.cons.injEq, true_and]
      exact ih ps (Nat.le_of_succ_le_succ hlen)

theorem reading_on_path {H k e : Nat} {f : Site H → Nat} {a : Nat → Site H → Nat}
    (h : legal e f a) (P : Policy (Site H) k) :
    ∀ v ∈ run a P, f v.1 ≤ v.2 + e ∧ v.2 ≤ f v.1 + e := by
  induction P with
  | stop => simp [run]
  | ask x next ih =>
    intro v hv
    rcases List.mem_cons.mp hv with hh | hm
    · subst v
      exact h.2 _ _
    · exact ih _ _ hm

theorem width_of_path_cover {H k e r : Nat} (P : Policy (Site H) k)
    (cover : ∀ a (x : Site H), ∃ p ∈ (run a P).map Prod.fst, Grid.ticks x.val p.val ≤ r) :
    Width P e (2*e+r) := by
  intro f g a b hf hg same
  obtain ⟨x, he⟩ := (Grid.finPoints (H+1) (by omega)).maximum_attained f
  change f x = peak f at he
  obtain ⟨p, hp, hd⟩ := cover a x
  obtain ⟨v, hv, heq⟩ := List.mem_map.mp hp
  subst p
  have ha := (reading_on_path hf P v hv).1
  have hb := (reading_on_path hg P v (same ▸ hv)).2
  have hfg := hf.1 x v.1
  have hmax := (Grid.finPoints (H+1) (by omega)).le_maximum g v.1
  change g v.1 ≤ peak g at hmax
  omega

/-- Remove exactly the already measured endpoints from an ordered construction.
Coincident marks remain valid individual slots. -/
theorem interior_marks (g : Nat) (gs : List Nat) :
    ∃ ps, ps.length = gs.length ∧
      Grid.marks (g :: gs) = 0 :: (ps ++ [(g :: gs).sum]) := by
  induction gs generalizing g with
  | nil => exact ⟨[], by simp [Grid.marks]⟩
  | cons a gs ih =>
    obtain ⟨ps, hl, hm⟩ := ih a
    refine ⟨g :: ps.map (fun x => g+x), by simp [hl], ?_⟩
    rw [Grid.marks, hm]
    simp [List.map_append]

/-- Complete minimax equivalence for adaptive policies, including the noise
floor; the witness for sufficiency is an actual policy ignoring the readings. -/
theorem adaptive_width_iff (H k e W : Nat) :
    (∃ tail : Nat → Nat → Policy (Site H) k,
      Width (endpoints 0 (Fin.last H) tail) e W) ↔
    2*e ≤ W ∧ H ≤ (k+1)*(2*(W-2*e)+1) := by
  constructor
  · rintro ⟨tail, hw⟩
    let P := endpoints 0 (Fin.last H) tail
    have hn : ((run (fun _ _ => e) P).map Prod.fst) ≠ [] := by simp [P, endpoints, run]
    have hrad := adaptive_radius_le (e := e) P hn hw
    have he : 2*e ≤ W := by omega
    have eqW : W = 2*e + (W-2*e) := by omega
    exact ⟨he, adaptive_capacity tail (eqW ▸ hw)⟩
  · rintro ⟨he, hcap⟩
    let r := W-2*e
    obtain ⟨gs, hlen, hsum, hgap⟩ := Grid.split_capacity (k+1) H (2*r+1) hcap
    cases gs with
    | nil => simp at hlen
    | cons g gs =>
      obtain ⟨ps, hps, hm⟩ := interior_marks g gs
      let clip := fun p : Nat => (⟨min p H, by omega⟩ : Site H)
      let tail : Nat → Nat → Policy (Site H) k := fun _ _ => scheduled k (ps.map clip)
      refine ⟨tail, ?_⟩
      have eqW : 2*e+r = W := by dsimp [r]; omega
      rw [← eqW]
      apply width_of_path_cover
      intro a x
      have hl : (ps.map clip).length ≤ k := by simp only [List.length_map, hps]; simp at hlen; omega
      have htrace : (run a (endpoints 0 (Fin.last H) tail)).map Prod.fst =
          0 :: Fin.last H :: ps.map clip := by
        simp only [endpoints, run, List.map_cons, tail, scheduled_visits k _ hl]
      obtain ⟨p, hp, hn⟩ := (Grid.covers_iff_gaps (g::gs) r).mpr hgap x.val
        (by rw [hsum]; exact Nat.le_of_lt_succ x.isLt)
      have hbound := Grid.mark_bound _ hp
      rw [hsum] at hbound
      have hclip : (clip p).val = p := Nat.min_eq_left hbound
      refine ⟨clip p, ?_, ?_⟩
      · rw [htrace]
        rw [hm, hsum] at hp
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
        rcases hp with hp | hp | hp
        · subst p
          exact List.mem_cons.mpr (Or.inl (Fin.ext (by simp [clip])))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
        · subst p
          exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (Fin.ext (by simp [clip]))))
      · rw [hclip]
        rcases hn with ⟨h₁, h₂⟩
        unfold Grid.ticks
        omega

#print axioms run_length_le
#print axioms replay
#print axioms adaptive_radius_le
#print axioms mem_ball
#print axioms mem_balls
#print axioms balls_length
#print axioms capacity_from_visits
#print axioms adaptive_capacity
#print axioms scheduled_visits
#print axioms reading_on_path
#print axioms width_of_path_cover
#print axioms interior_marks
#print axioms adaptive_width_iff
end M9.Adaptive
