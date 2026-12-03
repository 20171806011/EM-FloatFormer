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

/-- After observed discrepancies exhaust the budget, every compatible
completion equals the patch, so a policy may return its lifetime immediately.
At radius one this applies after the first discrepancy. -/
theorem spent_all_stop {S T} (A : Mask S) (g y : Trace S T) (k q : Nat)
    (used : M8Audit.spent A g y = k) :
    Correct (.stop (d := 0) (lifetime (M8Audit.patch A g y) q))
      (fun x => M8Audit.agrees A x g ∧ M8Audit.rowDist x y ≤ k) q := by
  rintro x ⟨ag, valid⟩
  have residual := ((M8Audit.audit_budget_iff A x g y k).mp ⟨ag, valid⟩).2.2
  have zero : M8Audit.rowDist x (M8Audit.patch A g y) = 0 := by omega
  rw [distance_count] at zero
  have eq : x = M8Audit.patch A g y := by
    funext i j
    have present : i ∈ List.finRange S := by simp [List.finRange, List.mem_ofFn]
    have unchanged := List.countP_eq_zero.mp zero i present
    have hs : ∀ t, x i t = M8Audit.patch A g y i t := by simpa [mismatch] using unchanged
    exact hs j
  exact congrArg (fun u => lifetime u q) eq.symm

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
  have uniqueRows : (pivotRows y q).Nodup := List.Pairwise.filter _ (List.nodup_finRange S)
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

def orPanel (a b : Bool) : Trace 2 1 := fun i _ => if i = 0 then a else b

def orPolicy : AdaptivePolicy 2 1 2 :=
  .ask 0 fun first => if first 0 then .stop 1 else
    .ask 1 fun second => if second 0 then .stop 1 else .stop 0

def orSupport : List (Bool × Bool) := [(true, false), (false, false), (false, true)]

def orCosts : List Nat :=
  orSupport.map fun w => (visited orPolicy (orPanel w.1 w.2)).length

/-- Under the uniform distribution on the three possible truths, the actual
query count has mean 5/3, strictly below the two obligatory fixed queries.
The final inequality compares the integer cross-products of the two means. -/
theorem uniform_or_queries :
    let y := orPanel false false
    Correct orPolicy (fun x => M8Audit.rowDist x y ≤ 1) 1 ∧
    (∀ x : Trace 2 1, x = orPanel (x 0 0) (x 1 0) ∧
      (M8Audit.rowDist x y ≤ 1 ↔ (x 0 0, x 1 0) ∈ orSupport)) ∧
    orSupport.Nodup ∧ orSupport.length = 3 ∧ orCosts = [1, 2, 2] ∧
    (pivotRows y 1).length = 2 ∧ orCosts.sum = 5 ∧
    orCosts.sum < orSupport.length * (pivotRows y 1).length := by
  dsimp only
  have expand (x : Trace 2 1) : x = orPanel (x 0 0) (x 1 0) := by
    funext i j
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    by_cases hi : i = 0
    · simp [orPanel, hi]
    · have v : i.val ≠ 0 := fun e => hi (Fin.ext e)
      have hi' : i = 1 := Fin.ext (by omega)
      subst i
      rfl
  have labels : ∀ a b : Bool, run orPolicy (orPanel a b) = lifetime (orPanel a b) 1 := by decide
  have support : ∀ a b : Bool, M8Audit.rowDist (orPanel a b) (orPanel false false) ≤ 1 ↔
      (a,b) ∈ orSupport := by decide
  refine ⟨?_, ?_, by decide⟩
  · intro x _
    exact (expand x) ▸ labels (x 0 0) (x 1 0)
  · intro x
    refine ⟨expand x, ?_⟩
    calc
      M8Audit.rowDist x (orPanel false false) ≤ 1 ↔
          M8Audit.rowDist (orPanel (x 0 0) (x 1 0)) (orPanel false false) ≤ 1 :=
        iff_of_eq (congrArg (fun w => M8Audit.rowDist w (orPanel false false) ≤ 1) (expand x))
      _ ↔ _ := support _ _

/-- Two disjoint, equally sized groups. Group false initially succeeds at
column zero and group true at column one. -/
structure Twin (S k : Nat) where
  side : Fin S → Bool
  rows : Bool → List (Fin S)
  member : ∀ b i, i ∈ rows b ↔ side i = b
  distinct : ∀ b, (rows b).Nodup
  size : ∀ b, (rows b).length = k

namespace Twin

def col (b : Bool) : Fin 2 := if b then 1 else 0

def proxy {S k} (G : Twin S k) : Trace S 2 :=
  fun i j => decide (j = col (G.side i))

def InBall {S k} (G : Twin S k) (x : Trace S 2) := M8Audit.rowDist x G.proxy ≤ k

def lost {S k} (G : Twin S k) (x : Trace S 2) (b : Bool) : Bool :=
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
    have uniqueRows : ((List.finRange S).filter B).Nodup :=
      List.Pairwise.filter B (List.nodup_finRange S)
    apply uniqueRows.length_le_of_subset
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
      exact congrFun (G.agree_spared _ (fun e => by simp [e, seen] at hr)) j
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
    exact Nat.succ_le_succ (Nat.le_trans low (visits_le_depth _ _))

/-- Scan a group until a successful designated bit is seen; an exhausted list
returns the group's failure column. The fuel provides the common depth index
needed by branches that may stop at different times. -/
private def scan {S} (b : Bool) : (d : Nat) → List (Fin S) → AdaptivePolicy S 2 d
  | 0, _ => .stop (col b).val
  | _+1, [] => .stop (col b).val
  | d+1, i :: rest => .ask i fun answer =>
      if answer (col b) then .stop 2 else scan b d rest

private theorem run_scan {S} (b : Bool) (d : Nat) (rows : List (Fin S))
    (x : Trace S 2) (fuel : rows.length ≤ d) :
    run (scan b d rows) x =
      if rows.all (fun i => !x i (col b)) then (col b).val else 2 := by
  induction d generalizing rows with
  | zero =>
    have e : rows = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    simp [e, scan, run]
  | succ d ih =>
    cases rows with
    | nil => simp [scan, run]
    | cons i rest =>
      have room : rest.length ≤ d := Nat.le_of_succ_le_succ fuel
      cases hi : x i (col b) <;> simp [scan, run, hi, ih rest room]

theorem twin_depth_upper {S k} (G : Twin S k) (hk : 0 < k) :
    ∃ p : AdaptivePolicy S 2 (k+1), Correct p G.InBall 1 := by
  cases rows : G.rows false with
  | nil =>
    have empty := G.size false
    simp [rows] at empty
    omega
  | cons a tail =>
    have ha := (G.member false a).mp (rows ▸ List.mem_cons_self ..)
    have room : tail.length ≤ k := by
      have sz := G.size false
      simp only [rows, List.length_cons] at sz
      omega
    refine ⟨.ask a (fun ans => if ans 0 then scan true k (G.rows true)
      else scan false k tail), ?_⟩
    intro x hx
    rw [G.twin_label hx]
    cases bit : x a 0 with
    | true =>
      have left : G.lost x false = false := by simp [lost, rows, bit, col]
      simp only [run, bit, ite_true, left, Bool.false_eq_true, ite_false]
      exact run_scan true k _ x (Nat.le_of_eq (G.size true))
    | false =>
      have right : G.lost x true = false := by
        cases h : G.lost x true with
        | false => rfl
        | true =>
          have eq := G.exhausted hx h (i := a) (by simp [ha])
          simp [eq, proxy, ha, col] at bit
      simp only [run, bit, Bool.false_eq_true, ite_false, right]
      rw [run_scan false k tail x room]
      simp [lost, rows, bit, col]

/-- Every positive k has a concrete panel with k copies of 10 and k of 01,
in that order. -/
def canonical (k : Nat) : Twin (k+k) k := by
  let allRows := List.finRange (k+k)
  let leftRows := allRows.take k
  let rightRows := allRows.drop k
  have split : leftRows ++ rightRows = allRows := List.take_append_drop k allRows
  have uniqueRows : (leftRows ++ rightRows).Nodup := split ▸ List.nodup_finRange _
  obtain ⟨nl, nr, disjoint⟩ := List.nodup_append.mp uniqueRows
  refine ⟨fun i => decide (i ∈ rightRows), fun b => if b then rightRows else leftRows,
    ?_, ?_, ?_⟩
  · intro b i
    have covers : i ∈ leftRows ∨ i ∈ rightRows := by
      apply List.mem_append.mp
      rw [split]
      simp [allRows, List.finRange, List.mem_ofFn]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
      exact ⟨fun hl hr => disjoint i hl i hr rfl, fun hr => covers.resolve_right hr⟩
    | true => simp
  · intro b
    cases b
    · exact nl
    · exact nr
  · intro b
    cases b <;> simp [leftRows, rightRows, allRows]

private theorem alive_of_member {S k} (G : Twin S k) {x : Trace S 2} {b i}
    (hi : i ∈ G.rows b) (bit : x i (col b) = true) : G.lost x b = false := by
  cases h : G.lost x b with
  | false => rfl
  | true =>
    have absent := (G.lost_iff ..).mp h i hi
    simp [bit] at absent

private theorem proxy_label {S k} (G : Twin S k) (hk : 0 < k) : lifetime G.proxy 1 = 2 := by
  have alive (b : Bool) : G.lost G.proxy b = false := by
    obtain ⟨r, hr⟩ := G.has_member hk b
    apply G.alive_of_member hr
    simp [proxy, (G.member _ _).mp hr]
  simp [G.twin_label (proxy_in_ball G.proxy k), alive]

theorem twin_proxy_certificate {S k} (G : Twin S k) (hk : 0 < k) :
    (∃ rows : List (Fin S), rows.length = 2 ∧ Certificate G.InBall 1 G.proxy rows) ∧
    (∀ rows, Certificate G.InBall 1 G.proxy rows → 2 ≤ rows.length) := by
  constructor
  · obtain ⟨a, ha⟩ := G.has_member hk false
    obtain ⟨b, hb⟩ := G.has_member hk true
    refine ⟨[a,b], rfl, ?_⟩
    intro x hx ag
    have left := G.alive_of_member (x := x) ha
      (by simp [ag a (by simp), proxy, (G.member _ _).mp ha])
    have right := G.alive_of_member (x := x) hb
      (by simp [ag b (by simp), proxy, (G.member _ _).mp hb])
    simp [G.twin_label hx, G.proxy_label hk, left, right]
  · intro rows cert
    have meets (b : Bool) : ∃ i ∈ rows, G.side i = b := by
      apply Classical.byContradiction
      intro misses
      have equal := cert _ (G.extreme_valid b none)
        (fun i hi => by simp [extreme, show G.side i ≠ b from fun e => misses ⟨i, hi, e⟩])
      rw [G.twin_label (G.extreme_valid ..), G.proxy_label hk] at equal
      cases b <;> simp [G.extreme_lost hk] at equal
    obtain ⟨a, ha, sa⟩ := meets false
    obtain ⟨b, hb, sb⟩ := meets true
    have ne : a ≠ b := by intro e; simp [e, sb] at sa
    have uniqueRows : [a,b].Nodup := by simp [ne]
    have sub : [a,b] ⊆ rows := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ha
      · exact hb
    exact uniqueRows.length_le_of_subset sub

theorem strict_separation (k : Nat) (hk : 2 ≤ k) :
    let G := canonical k
    (∃ p : AdaptivePolicy (k+k) 2 (k+1), Correct p G.InBall 1) ∧
    (∀ d (p : AdaptivePolicy (k+k) 2 d), Correct p G.InBall 1 → k+1 ≤ d) ∧
    (∀ A, HasDecoder G.InBall 1 A ↔ ∀ i, A i = true) ∧ k+1 < k+k := by
  dsimp only
  have pos : 0 < k := by omega
  exact ⟨(canonical k).twin_depth_upper pos, fun _ p => (canonical k).twin_depth_lower pos p,
    (canonical k).twin_static pos, by omega⟩

end Twin

#print axioms visits_le_depth
#print axioms same_transcript
#print axioms path_certificate
#print axioms spent_all_stop
#print axioms minimax_iff
#print axioms run_readRows
#print axioms static_policy
#print axioms mem_pivotRows
#print axioms proxy_in_ball
#print axioms pivot_depth_lower
#print axioms pivot_depth_exact
#print axioms uniform_or_queries
#print axioms Twin.twin_label
#print axioms Twin.twin_static
#print axioms Twin.twin_depth_lower
#print axioms Twin.twin_depth_upper
#print axioms Twin.twin_proxy_certificate
#print axioms Twin.strict_separation

end M8Adaptive
