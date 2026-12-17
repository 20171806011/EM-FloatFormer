import ParFamily

/-! An adversary lower bound for exact, deterministic, adaptive whole-row queries.
Each elimination follows one genuine row reply shared by the surviving pair(s)
of panels. The argument allows repeated queries and early stopping. -/
namespace ParFamily

private def Distinguishes (p : Policy m n d) (x y : Panel m n) : Prop :=
  run x p ≠ run y p

private theorem follow {x y : Panel m n} {r : Row m n} {next : Reply m n → Policy m n d}
    (h : Distinguishes (.ask r next) x y) {a : Reply m n}
    (hx : x r = a) (hy : y r = a) : Distinguishes (next a) x y := by
  simpa only [Distinguishes, run, hx, hy] using h

private theorem positive_of_separation {p : Policy m n d} {x y : Panel m n}
    (h : Distinguishes p x y) : 0 < d := by
  cases p with
  | stop o => exact (h rfl).elim
  | ask => omega

private abbrev W (i : Fin m) : Panel m n := scene i true none
private abbrev D (i : Fin m) (j : Fin n) : Panel m n := scene i true (some j)
private abbrev L (i : Fin m) (j : Fin n) : Panel m n := scene i false (some j)

/-- Each remaining W/D pair differs only at its own leaf. -/
private theorem leaves_required (p : Policy m n d) (i : Fin m) (js : List (Fin n))
    (hd : js.Nodup) (sep : ∀ j ∈ js, Distinguishes p (W i) (D i j)) :
    js.length ≤ d := by
  induction p generalizing js with
  | stop o =>
    cases js with
    | nil => simp
    | cons j tail => exact (sep j (by simp) rfl).elim
  | @ask d r next ih =>
    cases hr : r.2 with
    | none =>
      apply Nat.le_trans (ih (W i r) js hd ?_) (Nat.le_succ d)
      intro j hj
      apply follow (sep j hj) rfl
      apply Eq.symm
      apply scene_leaf_edge
      intro eqLeaf
      have e := congrArg Prod.snd eqLeaf
      simp [hr,leaf] at e
    | some k =>
      have smaller := ih (W i r) (js.erase k) (.erase _ hd) (by
        intro j hj
        obtain ⟨hne,hm⟩ := hd.mem_erase_iff.mp hj
        apply follow (sep j hm) rfl
        apply Eq.symm
        apply scene_leaf_edge
        intro eqLeaf
        have e := congrArg Prod.snd eqLeaf
        simp [hr,leaf] at e
        exact hne e.symm)
      have := List.le_length_erase (a := k) (l := js)
      omega

/-- Local hard subproblem after all other stars have been fixed.
If the center is queried, W still needs every surviving leaf. If a leaf is
queried, the other leaves retain their two distinctions. With one leaf left,
a first non-center query preserves D/L on the D reply. -/
private theorem one_star (p : Policy m n d) (i : Fin m) (js : List (Fin n))
    (hd : js.Nodup) (pos : 0 < js.length)
    (sep : ∀ j ∈ js, Distinguishes p (W i) (D i j) ∧ Distinguishes p (D i j) (L i j)) :
    js.length + 1 ≤ d := by
  induction p generalizing js with
  | stop o =>
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos pos
    exact ((sep j hj).1 rfl).elim
  | @ask d r next ih =>
    by_cases hc : r = center i
    · have allLeaves := leaves_required (next (W i r)) i js hd (by
        intro j hj
        apply follow (sep j hj).1 rfl
        exact (scene_leaf_edge i true j r (by rw [hc]; simp [center,leaf])).symm)
      omega
    · obtain ⟨j0,hj0⟩ := List.exists_mem_of_length_pos pos
      by_cases last : js.length = 1
      · have hdl := follow (sep j0 hj0).2 rfl (scene_center_edge i (some j0) r hc)
        have := positive_of_separation hdl
        omega
      · let k := r.2.getD j0
        have less := List.le_length_erase (a := k) (l := js)
        have sub := ih (W i r) (js.erase k) (.erase _ hd) (by omega) (by
          intro j hj
          obtain ⟨hne,hm⟩ := hd.mem_erase_iff.mp hj
          have hl : r ≠ leaf (i,j) := by
            rintro rfl
            exact hne rfl
          have ed : D i j r = W i r := (scene_leaf_edge i true j r hl).symm
          have el : L i j r = D i j r := scene_center_edge i (some j) r hc
          exact ⟨follow (sep j hm).1 rfl ed, follow (sep j hm).2 ed (el.trans ed)⟩)
        omega

private theorem distinct_finRange (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij eq
  have e := congrArg Fin.val eq
  simp at e
  omega

/-- Until a query touches a star, every hard world of that star answers as
the proxy. A query can eliminate at most one member of the untouched list. -/
private theorem forest (p : Policy m n d) (gs : List (Fin m)) (hd : gs.Nodup)
    (pos : 0 < gs.length) (hn : 0 < n)
    (sep : ∀ i ∈ gs, ∀ j : Fin n,
      Distinguishes p (W i) (D i j) ∧ Distinguishes p (D i j) (L i j)) :
    gs.length + n ≤ d := by
  induction p generalizing gs with
  | stop o =>
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos pos
    exact ((sep i hi ⟨0,hn⟩).1 rfl).elim
  | @ask d r next ih =>
    by_cases last : gs.length = 1
    · obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos pos
      have h := one_star (.ask r next) i (List.finRange n) (distinct_finRange n)
        (by simpa using hn) (fun j _ => sep i hi j)
      simp only [List.length_finRange] at h
      omega
    · let gs' := gs.erase r.1
      have less : gs.length - 1 ≤ gs'.length := List.le_length_erase
      have sub := ih (proxy r) gs' (.erase _ hd) (by omega) (by
        intro i hi j
        obtain ⟨hne,hm⟩ := hd.mem_erase_iff.mp hi
        exact ⟨follow (sep i hm j).1 (scene_off _ _ _ _ hne.symm) (scene_off _ _ _ _ hne.symm),
          follow (sep i hm j).2 (scene_off _ _ _ _ hne.symm) (scene_off _ _ _ _ hne.symm)⟩)
      omega

/-- Every uniformly correct whole-row policy on a nonempty star forest needs
budget at least the number of centers plus the number of leaves in one star. -/
theorem star_lower (p : Policy m n d) (hm : 0 < m) (hn : 0 < n) (hp : Correct p) :
    m + n ≤ d := by
  have solved (i : Fin m) (c : Bool) (l : Option (Fin n)) :=
    (scene_label i c l _).mp (hp (scene i c l) (scene_ball i c l))
  apply (show (List.finRange m).length + n ≤ d → m + n ≤ d by simp)
  apply forest p _ (distinct_finRange m) (by simpa using hm) hn
  intro i _ j
  have hw : run (W i) p = none := solved i true none
  have hd : run (D i j) p = some (i,j) := solved i true (some j)
  have hl : run (L i j) p = none := solved i false (some j)
  simp [Distinguishes, hw, hd, hl]

/-- Number of rows actually requested on this panel, including repeated reads. -/
def reads (x : Panel m n) : Policy m n d → Nat
  | .stop _ => 0
  | .ask r next => (reads x (next (x r))) + 1

theorem reads_le_budget (x : Panel m n) (p : Policy m n d) : reads x p ≤ d := by
  induction p with
  | stop o => exact Nat.zero_le _
  | ask r next ih => exact Nat.succ_le_succ (ih (x r))

/-- A policy with an explicit fuel cutoff. The fallback label is used only
when the original policy would spend another query. -/
private def truncate (fuel : Nat) (p : Policy m n d) : Policy m n fuel :=
  match p, fuel with
  | .stop o, _ => .stop o
  | .ask _ _, 0 => .stop none
  | .ask r next, f+1 => .ask r (fun a => truncate f (next a))

private theorem truncate_run (x : Panel m n) (p : Policy m n d) (fuel : Nat)
    (h : reads x p ≤ fuel) : run x (truncate fuel p) = run x p := by
  induction p generalizing fuel with
  | stop o => cases fuel <;> rfl
  | ask r next ih =>
    cases fuel with
    | zero => simp [reads] at h
    | succ f =>
      apply ih (x r) f
      exact Nat.le_of_succ_le_succ h

/-- A genuine admissible world realizes the lower bound in actual reads,
including for policies with arbitrarily deep unreachable branches. -/
theorem hard_world (p : Policy m n d) (hm : 0 < m) (hn : 0 < n) (hp : Correct p) :
    ∃ x : Panel m n, Ball x ∧ m+n ≤ reads x p := by
  apply Classical.byContradiction
  intro absent
  have short (x : Panel m n) (hx : Ball x) : reads x p ≤ m+n-1 := by
    have : ¬ m+n ≤ reads x p := fun h => absent ⟨x,hx,h⟩
    omega
  have still : Correct (truncate (m+n-1) p) := by
    intro x hx
    rw [truncate_run x p _ (short x hx)]
    exact hp x hx
  have := star_lower _ hm hn still
  omega

#print axioms star_lower
#print axioms reads_le_budget
#print axioms hard_world

#print axioms follow
#print axioms positive_of_separation
#print axioms leaves_required
#print axioms one_star
#print axioms distinct_finRange
#print axioms forest
#print axioms truncate_run

end ParFamily
