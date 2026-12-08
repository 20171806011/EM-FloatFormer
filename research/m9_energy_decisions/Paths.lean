import Decision

/-! Exhaust the full nonnegative integer 1-Lipschitz path fiber with two given
endpoints. The list of worlds stores only its n internal amplitudes. -/
namespace Dec08.Paths
open Decision

def near (a b : Nat) : Prop := a ≤ b+1 ∧ b ≤ a+1

def chain (a b : Nat) : List Nat → Prop
  | [] => near a b
  | x :: xs => near a x ∧ chain x b xs

/-- Distinct possible heights for the next vertex, including at the floor zero. -/
def neighbors (a : Nat) : List Nat :=
  if a = 0 then [0, 1] else [a-1, a, a+1]

theorem mem_neighbors (x a : Nat) : x ∈ neighbors a ↔ near a x := by
  unfold neighbors near
  split <;> simp_all <;> omega

def paths : Nat → Nat → Nat → List (List Nat)
  | 0, a, b => if a ≤ b+1 ∧ b ≤ a+1 then [[]] else []
  | n+1, a, b => (neighbors a).flatMap (fun x => (paths n x b).map (x :: ·))

theorem mem_paths (n a b : Nat) (xs : List Nat) :
    xs ∈ paths n a b ↔ xs.length = n ∧ chain a b xs := by
  induction n generalizing a xs with
  | zero =>
    cases xs with
    | nil => simp [paths, chain, near]
    | cons x xs => simp [paths]
  | succ n ih =>
    cases xs with
    | nil => simp [paths, List.mem_flatMap]
    | cons x xs =>
      simp [paths, List.mem_flatMap, List.mem_map, ih, mem_neighbors, chain,
        and_assoc, and_comm]

theorem height_bound {a b x : Nat} {xs : List Nat} (h : chain a b xs) (hx : x ∈ xs) :
    x ≤ a + xs.length := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨hstep, htail⟩ := h
    obtain ⟨_, hz⟩ := hstep
    rcases List.mem_cons.mp hx with rfl | hm
    · simp; omega
    · have := ih htail hm
      simp; omega

def energy (a b : Nat) (xs : List Nat) : Nat :=
  a^2 + (xs.map (·^2)).sum + b^2

def model (n a b T : Nat) : Model (List Nat) Nat Nat where
  queries := List.range n
  answers := List.range (a+n+1)
  allowed := fun w i y => decide (w[i]? = some y)
  label := fun w => decide (energy a b w < T)

theorem read_total {n a b T i : Nat} {w : List Nat}
    (hw : w ∈ paths n a b) (hi : i ∈ (model n a b T).queries) :
    ∃ y ∈ (model n a b T).answers, (model n a b T).allowed w i y = true := by
  obtain ⟨hlen, hc⟩ := (mem_paths _ _ _ _).mp hw
  have hi' : i < w.length := hlen ▸ List.mem_range.mp hi
  refine ⟨w[i], ?_, ?_⟩
  · apply List.mem_range.mpr
    have := height_bound hc (List.getElem_mem (l:=w) (n:=i) hi')
    omega
  · simp [model, List.getElem?_eq_getElem hi']

/-- The path readout of a feasible fixed plan is determined by its queried slots. -/
theorem fixed_read {n a b T : Nat} {w qs ys : List Nat}
    (hf : Feasible (model n a b T) w qs ys) :
    ys.map some = qs.map (fun i => w[i]?) := by
  induction qs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => contradiction
  | cons i qs ih => cases ys with
    | nil => contradiction
    | cons y ys =>
      rcases hf with ⟨_, hr, ht⟩
      have h : w[i]? = some y := of_decide_eq_true hr
      simp [h, ih ht]

theorem census (n a b T k : Nat) (hk : n ≤ k) :
    fixed (model n a b T) k (paths n a b) = true := by
  apply (fixed_iff_plan _ _ _).mpr
  refine ⟨List.range n, by simpa, fun _ h => h, ?_⟩
  refine ⟨fun ys => decide (energy a b ys < T), ?_⟩
  intro w hw ys hf
  obtain ⟨hlen, _⟩ := (mem_paths _ _ _ _).mp hw
  have hread := fixed_read hf
  have hl := congrArg List.length hread
  simp at hl
  have eq : ys = w := by
    apply List.ext_getElem (by omega)
    intro i hi hj
    have h := congrArg (fun zs : List (Option Nat) => zs[i]?) hread
    simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show i < (List.range n).length by simp; omega)] using h
  subst ys
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem both_zero_advantage :
    adapt (model 4 0 0 7) 2 (paths 4 0 0) = false ∧
    adapt (model 4 0 0 7) 3 (paths 4 0 0) = true ∧
    fixed (model 4 0 0 7) 3 (paths 4 0 0) = false ∧
    fixed (model 4 0 0 7) 4 (paths 4 0 0) = true := by decide

/-- With at most two internal slots, no choice of endpoints or threshold can
separate the two costs. Endpoints are prior constants and have no query cost. -/
theorem short_paths_no_gap (n a b T k : Nat) (small : n ≤ 2) :
    adapt (model n a b T) k (paths n a b) = true ↔
    fixed (model n a b T) k (paths n a b) = true := by
  apply two_probes_no_gap
  simpa [model] using small

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Both arms share the same endpoint record at the December 3 numerical cutoff. -/
theorem threshold_forty_same_endpoints :
    adapt (model 4 2 4 40) 1 (paths 4 2 4) = false ∧
    adapt (model 4 2 4 40) 2 (paths 4 2 4) = true ∧
    fixed (model 4 2 4 40) 2 (paths 4 2 4) = false ∧
    fixed (model 4 2 4 40) 3 (paths 4 2 4) = true := by decide

#print axioms mem_neighbors
#print axioms mem_paths
#print axioms height_bound
#print axioms read_total
#print axioms fixed_read
#print axioms census
#print axioms both_zero_advantage
#print axioms short_paths_no_gap
#print axioms threshold_forty_same_endpoints
end Dec08.Paths
