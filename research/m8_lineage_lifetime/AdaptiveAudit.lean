import TruthDesign

/-! Whole-row decision trees, their finite minimax recursion, and lower bounds
from the transcript actually seen. The depth index is an upper bound, so a leaf
can return a label early, including on an infeasible reply. -/
namespace M8Adaptive

open M8Lifetime M8Design

inductive AdaptivePolicy (S T : Nat) : Nat → Type where
  | stop {d} (label : Nat) : AdaptivePolicy S T d
  | ask {d} (row : Fin S) (next : (Fin T → Bool) → AdaptivePolicy S T d) :
      AdaptivePolicy S T (d + 1)

def run {S T d} (p : AdaptivePolicy S T d) (x : Trace S T) : Nat :=
  match p with
  | .stop h => h
  | .ask i next => run (next (x i)) x

def visited {S T d} (p : AdaptivePolicy S T d) (x : Trace S T) : List (Fin S) :=
  match p with
  | .stop _ => []
  | .ask i next => i :: visited (next (x i)) x

theorem visits_le_depth {S T d} (p : AdaptivePolicy S T d) (x : Trace S T) :
    (visited p x).length ≤ d := by
  induction p with
  | stop => simp [visited]
  | ask i next ih => simpa [visited] using Nat.succ_le_succ (ih (x i))

theorem same_transcript {S T d} (p : AdaptivePolicy S T d) (x z : Trace S T)
    (ag : ∀ i ∈ visited p x, z i = x i) : run p z = run p x := by
  induction p with
  | stop => rfl
  | ask i next ih =>
    have hi := ag i (List.mem_cons_self ..)
    simp only [run, hi]
    exact ih (x i) (fun j hj => ag j (List.mem_cons_of_mem _ hj))

def Correct {S T d} (p : AdaptivePolicy S T d) (V : Trace S T → Prop) (q : Nat) :=
  ∀ x, V x → run p x = lifetime x q

def Certificate {S T} (V : Trace S T → Prop) (q : Nat) (x : Trace S T)
    (rows : List (Fin S)) : Prop :=
  ∀ z, V z → (∀ i ∈ rows, z i = x i) → lifetime z q = lifetime x q

theorem path_certificate {S T d} {p : AdaptivePolicy S T d} {V : Trace S T → Prop}
    {q x} (hp : Correct p V q) (hx : V x) : Certificate V q x (visited p x) := by
  intro z hz ag
  exact (hp z hz).symm.trans ((same_transcript p x z ag).trans (hp x hx))

/-- Bellman recursion on the remaining inspections. A leaf is allowed on an
empty version space. The next row must work for every reply to that row. -/
def Bellman {S T} (q : Nat) (V : Trace S T → Prop) : Nat → Prop
  | 0 => ∃ h, ∀ x, V x → h = lifetime x q
  | d+1 => (∃ h, ∀ x, V x → h = lifetime x q) ∨
      ∃ i, ∀ answer, Bellman q (fun x => V x ∧ x i = answer) d

theorem minimax_iff {S T} (q : Nat) (V : Trace S T → Prop) (d : Nat) :
    (∃ p : AdaptivePolicy S T d, Correct p V q) ↔ Bellman q V d := by
  classical
  induction d generalizing V with
  | zero =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with | stop h => exact ⟨h, hp⟩
    · rintro ⟨h, hh⟩
      exact ⟨.stop h, hh⟩
  | succ d ih =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | stop h => exact Or.inl ⟨h, hp⟩
      | ask i next =>
        refine Or.inr ⟨i, fun a => (ih _).mp ⟨next a, ?_⟩⟩
        rintro x ⟨hx, rfl⟩
        exact hp x hx
    · rintro (⟨h, hh⟩ | ⟨i, branches⟩)
      · exact ⟨.stop h, hh⟩
      · have existsBranch := fun a => (ih _).mpr (branches a)
        exact ⟨.ask i (fun a => (existsBranch a).choose),
          fun x hx => (existsBranch (x i)).choose_spec x ⟨hx, rfl⟩⟩

def readRows {S T} (rows : List (Fin S)) (read : Trace S T → Nat) :
    AdaptivePolicy S T rows.length :=
  match rows with
  | [] => .stop (read fun _ _ => false)
  | i :: rest => .ask i fun ans =>
      readRows rest (fun g => read (fun r => if r = i then ans else g r))

theorem run_readRows {S T} (rows : List (Fin S)) (read : Trace S T → Nat) (x : Trace S T) :
    run (readRows rows read) x = read (fun r => if r ∈ rows then x r else fun _ => false) := by
  induction rows generalizing read with
  | nil => simp [readRows, run]
  | cons i tail ih =>
    simp only [readRows, run, ih]
    apply congrArg read
    funext r
    by_cases h : r = i
    · simp [h]
    · simp [h]

theorem static_policy {S T} (V : Trace S T → Prop) (q : Nat) (rows : List (Fin S))
    (h : HasDecoder V q (fun i => decide (i ∈ rows))) :
    ∃ p : AdaptivePolicy S T rows.length, Correct p V q := by
  obtain ⟨read, hr⟩ := h
  refine ⟨readRows rows read, fun x hx => ?_⟩
  rw [run_readRows]
  apply hr x _ hx
  intro i hi j
  simp_all

def pivotRows {S T} (y : Trace S T) (q : Nat) : List (Fin S) :=
  (List.finRange S).filter (fun i => decide
    ((∃ j : Fin T, j.val < lifetime y q ∧ total y j = q ∧ y i j = true) ∨
     (∃ j : Fin T, j.val = lifetime y q ∧ total y j + 1 = q ∧ y i j = false)))

theorem mem_pivotRows {S T} (y : Trace S T) (q : Nat) (i : Fin S) :
    i ∈ pivotRows y q ↔ PivotAt y q i := by
  simp [pivotRows, PivotAt, List.finRange, List.mem_ofFn]

theorem proxy_in_ball {S T} (y : Trace S T) (k : Nat) : M8Audit.rowDist y y ≤ k := by
  apply (distance_iff_mask y y k).mpr
  exact ⟨fun _ => false, by simp [Budget, countRows], fun _ _ _ => rfl⟩

theorem pivot_depth_lower {S T d} (y : Trace S T) (q : Nat)
    {p : AdaptivePolicy S T d} (hp : Correct p (fun x => M8Audit.rowDist x y ≤ 1) q) :
    (pivotRows y q).length ≤ d := by
  apply Nat.le_trans _ (visits_le_depth p y)
  have uniqueRows : (pivotRows y q).Nodup := List.Nodup.filter _ (List.nodup_finRange S)
  apply uniqueRows.length_le_of_subset
  intro i hi
  obtain ⟨x, fits, diff⟩ := (single_row_pivot_iff y i q).mpr ((mem_pivotRows y q i).mp hi)
  have valid := (distance_iff_mask x y 1).mpr ⟨onlyRow i, by simp [Budget, countRows_onlyRow], fits⟩
  apply Classical.byContradiction
  intro missing
  apply diff (path_certificate hp (proxy_in_ball y 1) x valid ?_)
  intro r hr
  have ne : r ≠ i := fun e => missing (e ▸ hr)
  exact funext (fits r (by simp [onlyRow, ne]))

theorem pivot_depth_exact {S T} (y : Trace S T) (q : Nat) :
    (∃ p : AdaptivePolicy S T (pivotRows y q).length,
      Correct p (fun x => M8Audit.rowDist x y ≤ 1) q) ∧
    ∀ d (p : AdaptivePolicy S T d), Correct p (fun x => M8Audit.rowDist x y ≤ 1) q →
      (pivotRows y q).length ≤ d := by
  refine ⟨static_policy _ q _ ((minimal_audit y q _).mpr ?_), fun _ _ h => pivot_depth_lower y q h⟩
  intro i hi
  exact decide_eq_true ((mem_pivotRows y q i).mpr hi)

/-- Two disjoint, equally sized groups. Group false initially succeeds at
column zero and group true at column one. -/
structure Twin (S k : Nat) where
  side : Fin S → Bool
  rows : Bool → List (Fin S)
  member : ∀ b i, i ∈ rows b ↔ side i = b
  distinct : ∀ b, (rows b).Nodup
  size : ∀ b, (rows b).length = k

namespace Twin

private def col (b : Bool) : Fin 2 := if b then 1 else 0

def proxy {S k} (G : Twin S k) : Trace S 2 :=
  fun i j => decide (j = col (G.side i))

def InBall {S k} (G : Twin S k) (x : Trace S 2) := M8Audit.rowDist x G.proxy ≤ k

private def lost {S k} (G : Twin S k) (x : Trace S 2) (b : Bool) : Bool :=
  (G.rows b).all fun i => !x i (col b)

private theorem lost_iff {S k} (G : Twin S k) (x : Trace S 2) (b : Bool) :
    G.lost x b = true ↔ ∀ i ∈ G.rows b, x i (col b) = false := by simp [lost]

private theorem exhausted {S k} (G : Twin S k) {x : Trace S 2} (valid : G.InBall x)
    {b} (allLost : G.lost x b = true) {i} (other : G.side i ≠ b) : x i = G.proxy i := by
  let changed := (List.finRange S).filter (mismatch x G.proxy)
  have memChanged (r : Fin S) : r ∈ changed ↔ x r ≠ G.proxy r := by
    simp only [changed, List.mem_filter, mismatch, decide_eq_true_eq]
    have present : r ∈ List.finRange S := by simp [List.finRange, List.mem_ofFn]
    simp only [present, true_and, not_congr (funext_iff)]
  have cost : changed.length ≤ k := by
    simpa only [InBall, distance_count, countRows, List.countP_eq_length_filter, changed] using valid
  apply Classical.byContradiction
  intro ne
  have distinct : (i :: G.rows b).Nodup :=
    List.nodup_cons.mpr ⟨fun hi => other ((G.member b i).mp hi), G.distinct b⟩
  have sub : i :: G.rows b ⊆ changed := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (memChanged _).mpr ne
    · apply (memChanged _).mpr
      intro eq
      have bit := (G.lost_iff x b).mp allLost r hr
      simp [eq, proxy, (G.member b r).mp hr] at bit
  have bound := distinct.length_le_of_subset sub
  simp only [List.length_cons, G.size] at bound
  omega

private theorem zero_iff_lost {S k} (G : Twin S k) {x : Trace S 2} (hx : G.InBall x)
    (b : Bool) : total x (col b) = 0 ↔ G.lost x b = true := by
  have zero : total x (col b) = 0 ↔ ∀ i, x i (col b) = false := by
    simp [total, countRows, List.countP_eq_zero, List.finRange, List.mem_ofFn]
  rw [zero]
  constructor
  · exact fun h => (G.lost_iff x b).mpr (fun i _ => h i)
  · intro h i
    by_cases e : G.side i = b
    · exact (G.lost_iff x b).mp h i ((G.member b i).mpr e)
    · rw [G.exhausted hx h e]
      cases b <;> cases hi : G.side i <;> simp_all [proxy, col]

theorem twin_label {S k} (G : Twin S k) {x : Trace S 2} (hx : G.InBall x) :
    lifetime x 1 = if G.lost x false then 0 else if G.lost x true then 1 else 2 := by
  have h0 := G.zero_iff_lost hx false
  have h1 := G.zero_iff_lost hx true
  change total x 0 = 0 ↔ _ at h0
  change total x 1 = 0 ↔ _ at h1
  have values : List.ofFn (total x) = [total x 0, total x 1] := rfl
  unfold lifetime
  rw [values]
  cases a : G.lost x false <;> cases b : G.lost x true <;>
    simp_all [List.findIdx_cons, Nat.lt_one_iff]

private theorem has_member {S k} (G : Twin S k) (hk : 0 < k) (b : Bool) :
    ∃ i, i ∈ G.rows b := by
  cases h : G.rows b with
  | nil => have size := G.size b; simp [h] at size; omega
  | cons i tail => exact ⟨i, List.mem_cons_self ..⟩

/-- Erase the designated group, optionally retaining one row of that group. -/
private def extreme {S k} (G : Twin S k) (b : Bool) (save : Option (Fin S)) : Trace S 2 :=
  fun i => if G.side i = b ∧ some i ≠ save then fun _ => false else G.proxy i

private theorem extreme_valid {S k} (G : Twin S k) (b : Bool) (save : Option (Fin S)) :
    G.InBall (G.extreme b save) := by
  apply (distance_iff_mask _ _ _).mpr
  let B : Mask S := fun i => decide (G.side i = b)
  refine ⟨B, ?_, ?_⟩
  · unfold Budget countRows
    rw [List.countP_eq_length_filter, ← G.size b]
    apply (List.Nodup.filter B (List.nodup_finRange S)).length_le_of_subset
    intro r hr
    exact (G.member _ _).mpr (of_decide_eq_true (List.mem_filter.mp hr).2)
  · intro r hr j
    have diff : G.side r ≠ b := by simpa [B] using hr
    simp [extreme, diff]

private theorem extreme_lost {S k} (G : Twin S k) (hk : 0 < k) (b c : Bool) :
    G.lost (G.extreme b none) c = decide (c = b) := by
  by_cases e : c = b
  · subst c
    simp only [decide_true]
    apply (G.lost_iff ..).mpr
    intro r hr
    simp [extreme, (G.member _ _).mp hr]
  · simp only [e, decide_false]
    cases h : G.lost (G.extreme b none) c with
    | false => rfl
    | true =>
      obtain ⟨r, hr⟩ := G.has_member hk c
      have bad := (G.lost_iff ..).mp h r hr
      simp [extreme, proxy, (G.member _ _).mp hr, e] at bad

private theorem spared_lost {S k} (G : Twin S k) (hk : 0 < k) {i : Fin S}
    (b c : Bool) (hi : G.side i = b) :
    G.lost (G.extreme b (some i)) c = false := by
  cases h : G.lost (G.extreme b (some i)) c with
  | false => rfl
  | true =>
    by_cases e : c = b
    · subst c
      have bad := (G.lost_iff ..).mp h i ((G.member _ _).mpr hi)
      simp [extreme, proxy, hi] at bad
    · obtain ⟨r, hr⟩ := G.has_member hk c
      have bad := (G.lost_iff ..).mp h r hr
      simp [extreme, proxy, (G.member _ _).mp hr, e] at bad

private theorem boundary {S k} (G : Twin S k) (hk : 0 < k) (b : Bool) {i : Fin S}
    (hi : G.side i = b) :
    lifetime (G.extreme b (some i)) 1 ≠ lifetime (G.extreme b none) 1 := by
  rw [G.twin_label (G.extreme_valid ..), G.twin_label (G.extreme_valid ..)]
  cases b <;> simp [G.extreme_lost hk, G.spared_lost hk _ _ hi]

private theorem agree_spared {S k} (G : Twin S k) (b : Bool) {i r : Fin S} (ne : r ≠ i) :
    G.extreme b (some i) r = G.extreme b none r := by simp [extreme, ne]

theorem twin_static {S k} (G : Twin S k) (hk : 0 < k) (A : Mask S) :
    HasDecoder G.InBall 1 A ↔ ∀ i, A i = true := by
  rw [decoder_iff]
  constructor
  · intro h i
    cases seen : A i with
    | true => rfl
    | false =>
      exfalso
      apply G.boundary hk (G.side i) rfl
      apply h _ _ (G.extreme_valid ..) (G.extreme_valid ..)
      intro r hr j
      exact congrFun (G.agree_spared _ (fun e => by simpa [e, seen] using hr)) j
  · intro h x z _ _ ag
    exact congrArg (fun u => lifetime u 1) (funext fun i => funext (ag i (h i)))

private theorem mandatory_path {S k d} (G : Twin S k) (hk : 0 < k) {p : AdaptivePolicy S 2 d}
    (hp : Correct p G.InBall 1) (b : Bool) :
    G.rows b ⊆ visited p (G.extreme b none) := by
  intro i hi
  apply Classical.byContradiction
  intro missing
  apply G.boundary hk b ((G.member _ _).mp hi)
  apply path_certificate hp (G.extreme_valid ..) _ (G.extreme_valid ..)
  exact fun r hr => G.agree_spared _ (fun e => missing (e ▸ hr))

theorem twin_depth_lower {S k d} (G : Twin S k) (hk : 0 < k) (p : AdaptivePolicy S 2 d)
    (hp : Correct p G.InBall 1) : k+1 ≤ d := by
  cases p with
  | stop h =>
    have bound := (G.distinct false).length_le_of_subset (G.mandatory_path hk hp false)
    simp only [G.size, visited, List.length_nil] at bound
    omega
  | ask i next =>
    let b := !G.side i
    let z := G.extreme b none
    have other : i ∉ G.rows b := by simp [G.member, b]
    have every := G.mandatory_path hk hp b
    have tail : G.rows b ⊆ visited (next (z i)) z := by
      intro r hr
      exact (List.mem_cons.mp (every hr)).resolve_left (fun eq => other (eq ▸ hr))
    have low := (G.distinct b).length_le_of_subset tail
    rw [G.size] at low
    exact Nat.succ_le_succ (low.trans (visits_le_depth _ _))

end Twin

end M8Adaptive
