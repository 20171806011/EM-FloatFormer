import GraphEnvelope

/-! The exact clean-order search uses only the distinct remaining neighbours
of each proposed center. Ages may repeat an edge in either orientation. -/
namespace M8GraphOrder

open M8Lifetime M8Adaptive M8GraphEnvelope

def covered (g : EdgePanel S T) (seen : List (Fin S)) : Bool :=
  decide (∀ t, g.first t ∈ seen ∨ g.second t ∈ seen)

def neighbors (g : EdgePanel S T) (seen : List (Fin S)) (r : Fin S) : List (Fin S) :=
  (List.finRange S).filter fun j => decide (∃ t, g.first t ∉ seen ∧ g.second t ∉ seen ∧
    ((r = g.first t ∧ j = g.second t) ∨ (r = g.second t ∧ j = g.first t)))

theorem mem_neighbors (g : EdgePanel S T) (seen : List (Fin S)) (r j : Fin S) :
    j ∈ neighbors g seen r ↔ ∃ t, g.first t ∉ seen ∧ g.second t ∉ seen ∧
      ((r = g.first t ∧ j = g.second t) ∨ (r = g.second t ∧ j = g.first t)) := by
  simp [neighbors]

/-- At a step with positive budget, the zero reply can demand one additional
read per distinct surviving neighbor. The proxy reply follows the tail. -/
def fitsOrder (g : EdgePanel S T) (seen : List (Fin S)) : List (Fin S) → Nat → Bool
  | [], _ => covered g seen
  | _ :: _, 0 => false
  | r :: rs, d+1 => decide ((neighbors g seen r).length ≤ d) && fitsOrder g (r :: seen) rs d

/-- Executable order search. Repetitions are allowed, so search depth bounds
both time along the clean path and every first-deviation continuation. -/
def orderSearch (g : EdgePanel S T) (seen : List (Fin S)) : Nat → Bool
  | 0 => covered g seen
  | d+1 => covered g seen || (List.finRange S).any (fun r =>
      decide ((neighbors g seen r).length ≤ d) && orderSearch g (r :: seen) d)

theorem search_iff (g : EdgePanel S T) (seen : List (Fin S)) (d : Nat) :
    orderSearch g seen d = true ↔ ∃ rs, fitsOrder g seen rs d = true := by
  induction d generalizing seen with
  | zero =>
    constructor
    · exact fun h => ⟨[], h⟩
    · rintro ⟨rs, hr⟩
      cases rs with
      | nil => exact hr
      | cons => simp [fitsOrder] at hr
  | succ d ih =>
    simp only [orderSearch, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_finRange, true_and]
    constructor
    · rintro (done | ⟨r, cap, tail⟩)
      · exact ⟨[], done⟩
      · obtain ⟨rs,hs⟩ := (ih _).mp tail
        exact ⟨r::rs, by simp [fitsOrder,cap,hs]⟩
    · rintro ⟨rs,hr⟩
      cases rs with
      | nil => exact Or.inl hr
      | cons r rs =>
        obtain ⟨cap,tail⟩ := (Bool.and_eq_true_iff.mp hr)
        exact Or.inr ⟨r, of_decide_eq_true cap, (ih _).mpr ⟨rs,tail⟩⟩

private def separates (g : EdgePanel S T) (seen : List (Fin S)) (p : AdaptivePolicy S T d) :=
  ∀ t, g.first t ∉ seen → g.second t ∉ seen →
    let y := g.proxy
    let a := g.first t
    let b := g.second t
    let z := dropRow (dropRow y a) b
    run p (dropRow y a) ≠ run p z ∧ run p (dropRow y b) ≠ run p z

private theorem required_neighbor {g : EdgePanel S T} {seen : List (Fin S)} {r : Fin S}
    {next : (Fin T → Bool) → AdaptivePolicy S T d} (sep : separates g seen (.ask r next))
    (j : Fin S) (hj : j ∈ neighbors g seen r) :
    j ∈ visited (next (fun _ => false)) (dropRow g.proxy r) := by
  obtain ⟨t,ha,hb,side⟩ := (mem_neighbors ..).mp hj
  let a := g.first t
  let b := g.second t
  let y := g.proxy
  let z := dropRow (dropRow y a) b
  have sep' := sep t ha hb
  change run (.ask r next) (dropRow y a) ≠ run (.ask r next) z ∧
    run (.ask r next) (dropRow y b) ≠ run (.ask r next) z at sep'
  have ne : a ≠ b := g.distinct t
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change b ∈ visited (next (fun _ => false)) (dropRow y a)
    apply visit_if_changed _ _ z _ (by intro v hv; simp [z, dropRow, hv])
    have right : z a = (fun _ => false) := by simp [z,dropRow,ne]
    have h : run (.ask a next) (dropRow y a) ≠ run (.ask a next) z := sep'.1
    simpa [run, right, dropRow] using h
  · change a ∈ visited (next (fun _ => false)) (dropRow y b)
    apply visit_if_changed _ _ z _ (by intro v hv; simp [z, dropRow, hv])
    have right : z b = (fun _ => false) := by simp [z,dropRow]
    have h : run (.ask b next) (dropRow y b) ≠ run (.ask b next) z := sep'.2
    simpa [run, right, dropRow] using h

private theorem extract_aux (g : EdgePanel S T) (seen : List (Fin S)) (p : AdaptivePolicy S T d)
    (sep : separates g seen p) : fitsOrder g seen (visited p g.proxy) d = true := by
  induction p generalizing seen with
  | stop o =>
    change decide (∀ t, g.first t ∈ seen ∨ g.second t ∈ seen) = true
    apply decide_eq_true
    intro t
    by_cases ha : g.first t ∈ seen
    · exact Or.inl ha
    · by_cases hb : g.second t ∈ seen
      · exact Or.inr hb
      · exact ((sep t ha hb).1 rfl).elim
  | @ask d r next ih =>
    have cost : (neighbors g seen r).length ≤ d := by
      have nodup : (neighbors g seen r).Nodup := List.Pairwise.filter _ (List.nodup_finRange S)
      exact Nat.le_trans (nodup.length_le_of_subset (fun _ h => required_neighbor sep _ h)) (visits_le_depth ..)
    have child : separates g (r::seen) (next (g.proxy r)) := by
      intro t ha hb
      have h := sep t (fun hs => ha (List.mem_cons_of_mem _ hs)) (fun hs => hb (List.mem_cons_of_mem _ hs))
      have ra : r ≠ g.first t := fun eq => ha (List.mem_cons.mpr (.inl eq.symm))
      have rb : r ≠ g.second t := fun eq => hb (List.mem_cons.mpr (.inl eq.symm))
      simpa only [run, dropRow, ite_eq_right ra, ite_eq_right rb] using h
    simp [visited, fitsOrder, cost, ih (g.proxy r) _ child]

theorem clean_order_necessary (g : EdgePanel S T) (p : AdaptivePolicy S T d)
    (hp : Correct p (fun x => M8Audit.rowDist x g.proxy ≤ 2) 1) :
    fitsOrder g [] (visited p g.proxy) d = true := by
  apply extract_aux
  intro t _ _
  have one (r : Fin S) : run p (dropRow g.proxy r) = T :=
    (hp _ (one_drop_valid _ r)).trans (single_deletion_censored g r)
  have two : run p (dropRow (dropRow g.proxy (g.first t)) (g.second t)) ≠ T := by
    rw [hp _ (two_drop_valid ..)]
    exact double_deletion_fails g t
  exact ⟨by rw [one]; exact two.symm, by rw [one]; exact two.symm⟩

#print axioms mem_neighbors
#print axioms search_iff
#print axioms clean_order_necessary
#print axioms required_neighbor
#print axioms extract_aux

end M8GraphOrder
