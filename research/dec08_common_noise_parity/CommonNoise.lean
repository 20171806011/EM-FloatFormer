import Std

namespace CommonNoise

def bx (a b : Bool) : Bool := a != b

theorem xor_common (a b e : Bool) : bx (bx a e) (bx b e) = bx a b := by
  cases a <;> cases b <;> cases e <;> rfl

theorem force_first (a : Bool) : bx a a = false := by
  cases a <;> rfl

def observed {I : Type} (x : I → Bool) (e : Bool) (i : I) := bx (x i) e

def runTwo {I : Type} (i : I) (j : Bool → I)
    (decode : Bool → Bool → Bool) (x : I → Bool) (e : Bool) :=
  let y := observed x e i
  decode y (observed x e (j y))

theorem forced_route {I : Type} (i : I) (j : Bool → I)
    (decode : Bool → Bool → Bool) (x : I → Bool) :
    runTwo i j decode x (x i) = decode false (bx (x (j false)) (x i)) := by
  simp [runTwo, observed, force_first]

theorem zero_error_reduces_to_pair {I X : Type} (r : X → I → Bool)
    (i : I) (j : Bool → I) (dec : Bool → Bool → Bool)
    (target : X → Bool)
    (correct : ∀ x e, runTwo i j dec (r x) e = target x) :
    ∀ x, target x = dec false (bx (r x (j false)) (r x i)) := by
  intro x
  rw [← correct x (r x i), forced_route]

theorem independent_can_force {I : Type} (x : I → Bool) (i : I) (y : Bool) :
    ∃ e, observed x e i = y := by
  refine ⟨bx (x i) y, ?_⟩
  unfold observed bx
  cases x i <;> cases y <;> rfl

inductive Policy (I : Type) where
  | leaf (ans : Bool)
  | branch (i : I) (lo hi : Policy I)

def allZeroAnswer {I : Type} : Policy I → Bool
  | .leaf b => b
  | .branch _ lo _ => allZeroAnswer lo

def simulate {I : Type} (x : I → Bool) : Policy I → List Bool → Option Bool
  | .leaf b, _ => some b
  | .branch _ _ _, [] => none
  | .branch i lo hi, e :: rest =>
      if observed x e i then simulate x hi rest else simulate x lo rest

theorem independent_has_shared_answer {I : Type} (x : I → Bool) (t : Policy I) :
    ∃ noise, simulate x t noise = some (allZeroAnswer t) := by
  induction t with
  | leaf b => exact ⟨[],rfl⟩
  | branch i lo hi hlo _ =>
    rcases hlo with ⟨noise, hn⟩
    refine ⟨x i :: noise, ?_⟩
    simp [simulate, allZeroAnswer, observed, force_first, hn]

theorem two_bsc_min_sum (err ok : Nat) (h : err ≤ ok) :
    min (ok*ok) (err*err) + min (err*err) (ok*ok) + 2*(ok*err)
      = 2*err*(ok+err) := by
  have hh : err*err ≤ ok*ok := Nat.mul_le_mul h h
  rw [Nat.min_eq_right hh, Nat.min_eq_left hh, Nat.mul_add, ← Nat.two_mul (err*err)]
  ac_rfl

def labels : List Nat := [0,1,2,4,8,15]

def covered (s : Nat) : Bool :=
  s == 0 || labels.any (fun a => labels.any (fun b => a != b && ((a ^^^ b) == s)))

theorem six_columns_cover : (List.range 16).all covered = true := by decide

def syn (mask : Nat) : Nat :=
  (labels.zipIdx).foldl (fun a (s,i) => if mask.testBit i then a ^^^ s else a) 0

def correction (s : Nat) : Nat :=
  if s == 0 then 0 else (List.range 64).find? (fun q =>
    ((List.range 6).filter (fun i => q.testBit i)).length == 2 && syn q == s) |>.getD 0

theorem all_six_masks_correct :
    (List.range 64).all (fun q => syn (q ^^^ correction (syn q)) == 0) = true := by
  decide

theorem six_kernel_size :
   ((List.range 64).filter (fun q => syn q == 0)).length = 4 := by decide

#print axioms xor_common
#print axioms force_first
#print axioms forced_route
#print axioms zero_error_reduces_to_pair
#print axioms independent_can_force
#print axioms independent_has_shared_answer
#print axioms two_bsc_min_sum
#print axioms six_columns_cover
#print axioms all_six_masks_correct
#print axioms six_kernel_size

end CommonNoise
