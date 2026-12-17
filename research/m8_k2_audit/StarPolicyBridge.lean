import AdaptiveAudit
import StarBridge
import StarLower
import StarUpper

/-! Sharp adaptive depth in the original M8 whole-row audit interface. -/
namespace StarPolicyBridge

open ParFamily StarBridge

abbrev Original (m n d : Nat) := M8Adaptive.AdaptivePolicy (m*(n+1)) (m*n) d

/-- An unvalidated output beyond the last age is mapped to a censored answer.
    Correct original trees output at most m*n on admissible panels. -/
def asAge (h : Nat) : Option (Age m n) :=
  if bound : h < m*n then some (ageAt ⟨h,bound⟩) else none

theorem report_asAge (h : Nat) (hl : h ≤ m*n) : report (asAge (m:=m) (n:=n) h) = h := by
  by_cases he : h < m*n
  · simp only [asAge,dite_eq_left he,report,Option.map_some,Option.getD_some]
    exact congrArg Fin.val (id_at (m:=m) (n:=n) ⟨h,he⟩)
  · have hu : h = m*n := by omega
    simp [asAge,report,hu]

/-- Reindex every query and every whole-row answer, preserving the declared
    maximum depth and the original early leaves. -/
def toOriginal : Policy m n d → Original m n d
  | .stop o => .stop (report o)
  | .ask r next => .ask (rowId r) (fun a => toOriginal (next (fun j => a (ageId j))))

def fromOriginal : Original m n d → Policy m n d
  | .stop h => .stop (asAge h)
  | .ask r next => .ask (rowAt r) (fun a => fromOriginal (next (fun j => a (ageAt j))))

theorem to_run (p : Policy m n d) (y : M8Lifetime.Trace (m*(n+1)) (m*n)) :
    M8Adaptive.run (toOriginal p) y = report (run (decode y) p) := by
  induction p with
  | stop o => rfl
  | ask r next ih => exact ih (decode y r)

theorem from_run (p : Original m n d) (x : Panel m n) :
    run x (fromOriginal p) = asAge (M8Adaptive.run p (encode x)) := by
  induction p with
  | stop o => rfl
  | ask r next ih => exact ih (encode x r)

def Valid (m n : Nat) (y : M8Lifetime.Trace (m*(n+1)) (m*n)) : Prop :=
  M8Audit.rowDist y (encode (@proxy m n)) ≤ 2

theorem to_correct (p : Policy m n d) (hp : Correct p) :
    M8Adaptive.Correct (toOriginal p) (Valid m n) 1 := by
  intro y hy
  rw [to_run]
  have hball := (ball_encoded (decode y)).mpr (by simpa [encode_decode,Valid] using hy)
  have hl := (lifetime_encoded _ _).mp (hp _ hball)
  simpa [encode_decode] using hl.symm

theorem from_correct (p : Original m n d) (hp : M8Adaptive.Correct p (Valid m n) 1) :
    Correct (fromOriginal p) := by
  intro x hx
  rw [from_run, hp _ ((ball_encoded x).mp hx)]
  apply (lifetime_encoded _ _).mpr
  exact (report_asAge _ (M8Lifetime.lifetime_spec (encode x) 1).1).symm

/-- Increase available depth by one without issuing any additional queries. -/
def weaken : M8Adaptive.AdaptivePolicy s t d → M8Adaptive.AdaptivePolicy s t (d+1)
  | .stop h => .stop h
  | .ask r next => .ask r (fun a => weaken (next a))

theorem weaken_run (p : M8Adaptive.AdaptivePolicy s t d) (y : M8Lifetime.Trace s t) :
    M8Adaptive.run (weaken p) y = M8Adaptive.run p y := by
  induction p with
  | stop h => rfl
  | ask r next ih => exact ih (y r)

/-- For positive dimensions, an exact original-interface adaptive policy on
    the entire radius-two ball exists if and only if its depth is at least m+n. -/
theorem original_star_depth (m n d : Nat) (hm : 0 < m) (hn : 0 < n) :
    (∃ p : M8Adaptive.AdaptivePolicy (m*(n+1)) (m*n) d,
      M8Adaptive.Correct p (fun y => M8Audit.rowDist y (encode (@proxy m n)) ≤ 2) 1) ↔
      m+n ≤ d := by
  constructor
  · rintro ⟨p,hp⟩
    exact star_lower _ hm hn (from_correct p hp)
  · intro hd
    induction hd with
    | refl =>
      obtain ⟨p,hp⟩ := star_depth_upper m n
      exact ⟨toOriginal p,to_correct p hp⟩
    | step _ ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨weaken p, fun y hy => (weaken_run _ y).trans (hp y hy)⟩

theorem from_visits (p : Original m n d) (x : Panel m n) :
    reads x (fromOriginal p) = (M8Adaptive.visited p (encode x)).length := by
  induction p with
  | stop h => rfl
  | ask r next ih => exact congrArg Nat.succ (ih (encode x r))

/-- A real admissible matrix takes at least m+n original row visits. -/
theorem original_star_hard (hm : 0 < m) (hn : 0 < n) (p : Original m n d)
    (hp : M8Adaptive.Correct p (Valid m n) 1) :
    ∃ y, Valid m n y ∧ m+n ≤ (M8Adaptive.visited p y).length := by
  obtain ⟨x,hx,hcost⟩ := hard_world (fromOriginal p) hm hn (from_correct p hp)
  exact ⟨encode x,(ball_encoded _).mp hx,(from_visits p x) ▸ hcost⟩

#print axioms from_visits
#print axioms original_star_hard
#print axioms report_asAge
#print axioms to_run
#print axioms from_run
#print axioms to_correct
#print axioms from_correct
#print axioms weaken_run
#print axioms original_star_depth

end StarPolicyBridge
