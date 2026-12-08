import AdaptiveAudit

/-! A worst-case bound independent of the number of ages. Each age in the
double-support class has exactly two original successes and threshold one.
With two discrepant lineages, deleting both ends of an edge is observable
through the first failed age. Queries return complete arbitrary trajectories. -/
namespace M8GraphEnvelope

open M8Lifetime M8Design M8Adaptive

def dropRow {S T : Nat} (y : Trace S T) (i : Fin S) (alt : Fin T → Bool := fun _ => false) : Trace S T :=
  fun r => if r = i then alt else y r

/-- Follow proxy answers until a first deletion, and then follow this specific
one-deletion panel. The final query on the all-proxy path is dispensable in
the resulting static cover: no edge can first be resolved by that query. -/
def cover {S T d} (p : AdaptivePolicy S T d) (y : Trace S T)
    (alt : Fin T → Bool := fun _ => false) : List (Fin S) :=
  match p with
  | .stop _ => []
  | .ask (d := e) r next =>
    if e = 0 then [] else
      r :: (cover (next (y r)) y alt ++ visited (next alt) (dropRow y r alt))

def cap : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n+2 => cap (n+1) + (n+2)

theorem cap_formula (d : Nat) : 2 * cap (d+1) + 2 = (d+1)*(d+2) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change 2*(cap (n+1)+(n+2))+2 = (n+2)*(n+3)
    have h : (n+2)*(n+3) = (n+1)*(n+2)+2*(n+2) := by
      rw [Nat.mul_comm (n+2) (n+3)]
      change ((n+1)+2)*(n+2) = _
      rw [Nat.add_mul]
    omega

theorem cover_size {S T d} (p : AdaptivePolicy S T d) (y : Trace S T)
    (alt : Fin T → Bool := fun _ => false) :
    (cover p y alt).length ≤ cap d := by
  induction p with
  | stop => simp [cover]
  | @ask e r next ih =>
    cases e with
    | zero => simp [cover, cap]
    | succ n =>
      have hb := ih (y r)
      have hv := visits_le_depth (next alt) (dropRow y r alt)
      simp only [cover, Nat.succ_ne_zero, ite_false, List.length_cons, List.length_append, cap]
      omega

theorem visit_if_changed {S T d} (p : AdaptivePolicy S T d) (x z : Trace S T) (i : Fin S)
    (outside : ∀ r, r ≠ i → z r = x r) (diff : run p x ≠ run p z) :
    i ∈ visited p x := by
  apply Classical.byContradiction
  intro hn
  apply diff
  exact (same_transcript p x z (fun r hr => outside r (fun eq => hn (eq ▸ hr)))).symm

/-- Every edge whose double deletion has a different label from both single
deletions has both endpoints in the same list `cover p y`. -/
theorem edge_in_cover {S T d} (p : AdaptivePolicy S T d) (y : Trace S T)
    (i j : Fin S) (alt : Fin T → Bool) (hne : i ≠ j)
    (left : run p (dropRow y i alt) ≠ run p (dropRow (dropRow y i alt) j alt))
    (right : run p (dropRow y j alt) ≠ run p (dropRow (dropRow y i alt) j alt)) :
    i ∈ cover p y alt ∧ j ∈ cover p y alt := by
  let z := dropRow (dropRow y i alt) j alt
  have oi : ∀ r, r ≠ i → z r = dropRow y j alt r := by
    intro r hr
    simp [z, dropRow, hr]
  have oj : ∀ r, r ≠ j → z r = dropRow y i alt r := by
    intro r hr
    simp [z, dropRow, hr]
  induction p with
  | stop => exact False.elim (left rfl)
  | @ask e r next ih =>
    by_cases ri : r = i
    · subst r
      have same : z i = dropRow y i alt i := oj i hne
      have diff : run (next alt) (dropRow y i alt) ≠
          run (next alt) z := by
        change run (next (dropRow y i alt i)) (dropRow y i alt) ≠ run (next (z i)) z at left
        simpa [same, dropRow] using left
      have needed := visit_if_changed _ _ _ _ oj diff
      cases e with
      | zero =>
        cases p0 : next alt with
        | stop _ => simp [p0, visited] at needed
      | succ n => simp [cover, needed]
    · by_cases rj : r = j
      · subst r
        have same : z j = dropRow y j alt j := oi j (Ne.symm hne)
        have diff : run (next alt) (dropRow y j alt) ≠
            run (next alt) z := by
          change run (next (dropRow y j alt j)) (dropRow y j alt) ≠ run (next (z j)) z at right
          simpa [same, dropRow] using right
        have needed := visit_if_changed _ _ _ _ oi diff
        cases e with
        | zero =>
          cases p0 : next alt with
          | stop _ => simp [p0, visited] at needed
        | succ n => simp [cover, needed]
      · have ls : dropRow y i alt r = y r := by simp [dropRow, ri]
        have rs : dropRow y j alt r = y r := by simp [dropRow, rj]
        have bs : z r = y r := (oj r rj).trans ls
        change run (next (dropRow y i alt r)) _ ≠ run (next (z r)) _ at left
        change run (next (dropRow y j alt r)) _ ≠ run (next (z r)) _ at right
        rw [ls, bs] at left
        rw [rs, bs] at right
        have both := ih (y r) left right
        cases e with
        | zero =>
          cases p0 : next (y r) with
          | stop _ => simp [p0, cover] at both
        | succ n => simp [cover, both.1, both.2]

/-- Columns are edges; no stochastic assumption, restriction on other true
votes, or promise that a row changes in only one column is imposed. -/
structure EdgePanel (S T : Nat) where
  first : Fin T → Fin S
  second : Fin T → Fin S
  distinct : ∀ t, first t ≠ second t

def EdgePanel.proxy (g : EdgePanel S T) : Trace S T :=
  fun r t => decide (r = g.first t ∨ r = g.second t)

def EdgePanel.incident (g : EdgePanel S T) (i : Fin S) : Prop :=
  ∃ t, i = g.first t ∨ i = g.second t

theorem two_drop_valid (y : Trace S T) (i j : Fin S) (alt : Fin T → Bool := fun _ => false) :
    M8Audit.rowDist (dropRow (dropRow y i alt) j alt) y ≤ 2 := by
  let b : Mask S := fun r => decide (r = i ∨ r = j)
  refine (distance_iff_mask _ _ _).mpr ⟨b, ?_, ?_⟩
  · have h (rs : List (Fin S)) :
        rs.countP b ≤ rs.countP (onlyRow i) + rs.countP (onlyRow j) := by
      induction rs with
      | nil => simp
      | cons r tail ih =>
        simp only [List.countP_cons]
        by_cases hi : r = i <;> by_cases hj : r = j <;>
          simp [b, onlyRow, hi, hj] at * <;> omega
    have hi := countRows_onlyRow i
    have hj := countRows_onlyRow j
    unfold countRows at hi hj
    exact Nat.le_trans (h (List.finRange S)) (by omega)
  · intro r hr t
    have hn : ¬ (r = i ∨ r = j) := by simpa [b] using hr
    simp [dropRow, show r ≠ i from fun eq => hn (.inl eq),
      show r ≠ j from fun eq => hn (.inr eq)]

theorem one_drop_valid (y : Trace S T) (i : Fin S) (alt : Fin T → Bool := fun _ => false) :
    M8Audit.rowDist (dropRow y i alt) y ≤ 2 := by
  have valid := two_drop_valid y i i alt
  have eq : dropRow (dropRow y i alt) i alt = dropRow y i alt := by
    funext r t
    by_cases hi : r = i <;> simp [dropRow, hi]
  simpa [eq] using valid

theorem single_deletion_censored (g : EdgePanel S T) (i : Fin S) :
    lifetime (dropRow g.proxy i) 1 = T := by
  apply lifetime_unique (lifetime_spec _ _)
  refine ⟨by omega, ?_, fun t eq => by omega⟩
  intro t _
  change 0 < (List.finRange S).countP _
  apply List.countP_pos_iff.mpr
  by_cases hi : g.first t = i
  · have hne : g.second t ≠ i := by rw [← hi]; exact Ne.symm (g.distinct t)
    exact ⟨g.second t, List.mem_finRange _, by simp [dropRow, EdgePanel.proxy, hne]⟩
  · exact ⟨g.first t, List.mem_finRange _, by simp [dropRow, EdgePanel.proxy, hi]⟩

theorem double_deletion_fails (g : EdgePanel S T) (t : Fin T) :
    lifetime (dropRow (dropRow g.proxy (g.first t)) (g.second t)) 1 ≠ T := by
  let x := dropRow (dropRow g.proxy (g.first t)) (g.second t)
  intro eq
  have before := (lifetime_spec x 1).2.1 t (by change lifetime x 1 = T at eq; omega)
  have noVote : total x t = 0 := by
    apply List.countP_eq_zero.mpr
    intro r _
    by_cases ha : r = g.first t <;> by_cases hb : r = g.second t <;>
      simp [x, dropRow, EdgePanel.proxy, ha, hb]
  omega

/-- A useful row can be forced by a neighboring single deletion. Rows need
only be incident to one edge each, with arbitrary degrees and temporal order. -/
theorem incident_in_cover (g : EdgePanel S T) (p : AdaptivePolicy S T d)
    (hp : Correct p (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1)
    (i : Fin S) (hi : g.incident i) : i ∈ cover p g.proxy := by
  obtain ⟨t, ht⟩ := hi
  let a := g.first t
  let b := g.second t
  have one (r : Fin S) : run p (dropRow g.proxy r) = T :=
    (hp _ (one_drop_valid _ r)).trans (single_deletion_censored g r)
  have two : run p (dropRow (dropRow g.proxy a) b) ≠ T := by
    rw [hp _ (two_drop_valid _ _ _)]
    exact double_deletion_fails g t
  have edge := edge_in_cover p g.proxy a b (fun _ => false) (g.distinct t)
    (by rw [one]; exact Ne.symm two) (by rw [one]; exact Ne.symm two)
  rcases ht with h | h
  · exact h ▸ edge.1
  · exact h ▸ edge.2

/-- For graphs without isolated rows the fixed all-row cost is bounded by a
truncated triangular number for every correct adaptive whole-row policy. -/
theorem graph_depth_envelope (g : EdgePanel S T) (p : AdaptivePolicy S T d)
    (hp : Correct p (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1)
    (noIsolates : ∀ i, g.incident i) : S ≤ cap d := by
  have inc : List.finRange S ⊆ cover p g.proxy :=
    fun i _ => incident_in_cover g p hp i (noIsolates i)
  have h := (List.nodup_finRange S).length_le_of_subset inc
  simpa using Nat.le_trans h (cover_size p g.proxy)

/-- Every non-isolated row is obligatory for a uniformly correct static audit. -/
theorem graph_static_necessary (g : EdgePanel S T) (A : Mask S)
    (h : HasDecoder (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1 A)
    (i : Fin S) (hi : g.incident i) : A i = true := by
  obtain ⟨t, ht⟩ := hi
  let a := g.first t
  let b := g.second t
  let w := dropRow (dropRow g.proxy a) b
  have needed (r s : Fin S) (eq : ∀ v, v ≠ r → w v = dropRow g.proxy s (fun _ => false) v) :
      A r = true := by
    apply Classical.byContradiction
    intro hn
    have same := (decoder_iff _ _ _).mp h (dropRow g.proxy s) w
      (one_drop_valid _ _) (two_drop_valid _ _ _) (by
        intro v hv j
        have ne : v ≠ r := fun e => hn (e ▸ hv)
        exact congrFun (eq v ne).symm j)
    exact (double_deletion_fails g t) (same.symm.trans (single_deletion_censored g s))
  rcases ht with ht | ht
  · subst i
    exact needed a b (fun v hv => by simp [w, dropRow, hv])
  · subst i
    exact needed b a (fun v hv => by simp [w, dropRow, hv])

#print axioms cap_formula
#print axioms cover_size
#print axioms visit_if_changed
#print axioms edge_in_cover
#print axioms two_drop_valid
#print axioms one_drop_valid
#print axioms single_deletion_censored
#print axioms double_deletion_fails
#print axioms incident_in_cover
#print axioms graph_depth_envelope
#print axioms graph_static_necessary
end M8GraphEnvelope
