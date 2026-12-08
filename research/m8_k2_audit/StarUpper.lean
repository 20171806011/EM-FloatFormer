import ParFamily

/-! Audit one centre per star until its proxy reply disagrees. At that point
all possible failing edges belong to this star. Its leaves resolve the target. -/
namespace ParFamily

def scanLeaves (i : Fin m) (a : Reply m n) (slack : Nat) :
    (todo : List (Fin n)) → Policy m n (slack + todo.length)
  | [] => .stop none
  | j :: rest => .ask (leaf (i,j)) fun b =>
      if a (i,j) = false ∧ b (i,j) = false then .stop (some (i,j))
      else scanLeaves i a slack rest

theorem scanLeaves_correct (x : Panel m n) (hx : Ball x) (i : Fin m)
    (slack : Nat) (todo : List (Fin n))
    (remaining : ∀ e, EmptyCol x e → e.1 = i ∧ e.2 ∈ todo) :
    Lifetime x (run x (scanLeaves i (x (center i)) slack todo)) := by
  induction todo with
  | nil =>
    intro e he
    exact List.not_mem_nil (remaining e he).2
  | cons j rest ih =>
    by_cases bits : x (center i) (i,j) = false ∧ x (leaf (i,j)) (i,j) = false
    · simp only [scanLeaves, run, bits]
      have fail := (failed_iff x hx (i,j)).mpr bits
      refine ⟨fail, ?_⟩
      intro e early he
      have same := unique_failure x hx he fail
      subst e
      exact Nat.lt_irrefl _ early
    · simp only [scanLeaves, run, bits, ite_false]
      apply ih
      intro e he
      obtain ⟨group, mem⟩ := remaining e he
      refine ⟨group, ?_⟩
      rcases List.mem_cons.mp mem with hj | ht
      · have eq : e = (i,j) := Prod.ext group hj
        subst e
        exact False.elim (bits ((failed_iff x hx (i,j)).mp he))
      · exact ht

def missing (i : Fin m) (a : Reply m n) : Bool :=
  (List.finRange n).any (fun j => !(a (i,j)))

theorem missing_iff (i : Fin m) (a : Reply m n) :
    missing i a = true ↔ ∃ j : Fin n, a (i,j) = false := by
  simp [missing, List.any_eq_true, List.finRange, List.mem_ofFn]

def castDepth (e : d = f) (p : Policy m n d) : Policy m n f := e ▸ p

theorem cast_run (e : d = f) (x : Panel m n) (p : Policy m n d) :
    run x (castDepth e p) = run x p := by cases e; rfl

def scanCenters (n : Nat) : (todo : List (Fin m)) → Policy m n (n + todo.length)
  | [] => .stop none
  | i :: rest => .ask (center i) fun a =>
      if missing i a then
        castDepth (by simp [Nat.add_comm]) (scanLeaves i a rest.length (List.finRange n))
      else scanCenters n rest

theorem scanCenters_correct (x : Panel m n) (hx : Ball x) (todo : List (Fin m))
    (remaining : ∀ e, EmptyCol x e → e.1 ∈ todo) :
    Lifetime x (run x (scanCenters n todo)) := by
  induction todo with
  | nil =>
    intro e he
    exact List.not_mem_nil (remaining e he)
  | cons i rest ih =>
    by_cases bad : ∃ j : Fin n, x (center i) (i,j) = false
    · have changed : x (center i) ≠ proxy (center i) := by
        obtain ⟨j, hj⟩ := bad
        exact center_bad x (i,j) hj
      have sub := scanLeaves_correct x hx i rest.length (List.finRange n)
        (fun e he => ⟨only_star x hx i changed e he, by simp [List.finRange, List.mem_ofFn]⟩)
      simpa only [scanCenters, run, (missing_iff _ _).mpr bad, ite_true, cast_run] using sub
    · simp only [scanCenters, run, missing_iff, bad, ite_false]
      apply ih
      intro e he
      rcases List.mem_cons.mp (remaining e he) with group | mem
      · obtain ⟨g,j⟩ := e
        subst i
        exact False.elim (bad ⟨j, he (center g)⟩)
      · exact mem

theorem star_depth_upper (m n : Nat) : ∃ p : Policy m n (m+n), Correct p := by
  let p := scanCenters (m := m) n (List.finRange m)
  have e : n + (List.finRange m).length = m+n := by simp [Nat.add_comm n m]
  refine ⟨castDepth e p, fun x hx => ?_⟩
  rw [cast_run]
  exact scanCenters_correct x hx _ (fun a _ => by simp [List.finRange, List.mem_ofFn])

#print axioms scanLeaves_correct
#print axioms missing_iff
#print axioms cast_run
#print axioms scanCenters_correct
#print axioms star_depth_upper
end ParFamily
