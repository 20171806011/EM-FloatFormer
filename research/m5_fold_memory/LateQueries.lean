import Std

/-! A query arrives after the message has been written. It prescribes the
column of a sheet-offset table. All possible queries share the same encoder.
A gap of one gives disjoint half-open sheets. A gap of two leaves space
between their endpoints. -/
namespace M5.LateQueries

def Separated {H Q M : Type} (j : Q → H → Nat) (d : Nat) (m : H → M) : Prop :=
  ∀ q x y, x ≠ y → m x = m y → j q x + d ≤ j q y ∨ j q y + d ≤ j q x

/-- Orders 0,1,2,3 and 2,0,3,1; entries are positions in these orders. -/
def fourOffsets (q : Fin 2) (x : Fin 4) : Nat :=
  if q = 0 then x.val else ([1,3,0,2] : List Nat).get x

/-- Every distinct pair is adjacent in at least one of the two orders. -/
theorem four_edges :
    ∀ x y : Fin 4, x ≠ y → ∃ q : Fin 2,
      fourOffsets q x + 1 = fourOffsets q y ∨ fourOffsets q y + 1 = fourOffsets q x := by
  let pick (x y : Fin 4) : Fin 2 := if x.val+1 = y.val ∨ y.val+1 = x.val then 0 else 1
  have witness : ∀ x y : Fin 4, x ≠ y →
    fourOffsets (pick x y) x + 1 = fourOffsets (pick x y) y ∨
    fourOffsets (pick x y) y + 1 = fourOffsets (pick x y) x := by decide
  exact fun x y h => ⟨_, witness x y h⟩

/-- A common constant message suffices for both noiseless queries. -/
theorem four_exact : Separated fourOffsets 1 (fun _ => (0 : Fin 1)) := by
  unfold Separated
  decide

/-- Once q is fixed before writing, parity of its position suffices. -/
theorem four_single_two : ∀ q : Fin 2,
    Separated (fun (_ : Unit) => fourOffsets q) 2
      (fun x => (⟨fourOffsets q x % 2, by omega⟩ : Fin 2)) := by
  have h : ∀ (q : Fin 2) (x y : Fin 4), x ≠ y →
      fourOffsets q x % 2 = fourOffsets q y % 2 →
      fourOffsets q x + 2 ≤ fourOffsets q y ∨ fourOffsets q y + 2 ≤ fourOffsets q x := by decide
  exact fun q _ x y ne eq => h q x y ne (congrArg Fin.val eq)

theorem four_single_no_one (q : Fin 2) (m : Fin 4 → Fin 1) :
    ¬Separated (fun (_ : Unit) => fourOffsets q) 2 m := by
  let x (q : Fin 2) : Fin 4 := if q = 0 then 0 else 2
  let y (q : Fin 2) : Fin 4 := if q = 0 then 1 else 0
  have adj : ∀ q : Fin 2, x q ≠ y q ∧
      fourOffsets q (x q) + 1 = fourOffsets q (y q) := by decide
  obtain ⟨hxy,he⟩ := adj q
  intro h
  have same : m (x q) = m (y q) := Subsingleton.elim _ _
  have hs := h () (x q) (y q) hxy same
  dsimp at hs
  omega

private theorem fin_card_bound {a b : Nat} (f : Fin a → Fin b)
    (hi : ∀ x y, f x = f y → x = y) : a ≤ b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => exact Fin.elim0 (f 0)
    | succ b =>
      let t := (f 0).val
      have ne (i : Fin a) : (f i.succ).val ≠ t := by
        intro eq
        have same := hi i.succ 0 (Fin.ext eq)
        have := congrArg Fin.val same
        simp at this
      let g (i : Fin a) : Fin b :=
        ⟨if (f i.succ).val < t then (f i.succ).val else (f i.succ).val - 1, by
          have h₁ := (f i.succ).isLt
          have h₂ : t < b+1 := (f 0).isLt
          have h₃ := ne i
          split <;> omega⟩
      have hg : ∀ i j, g i = g j → i = j := by
        intro i j h
        have vals := congrArg Fin.val h
        change (if (f i.succ).val < t then (f i.succ).val else (f i.succ).val - 1) =
          (if (f j.succ).val < t then (f j.succ).val else (f j.succ).val - 1) at vals
        have ni := ne i
        have nj := ne j
        have same : (f i.succ).val = (f j.succ).val := by
          split at vals <;> split at vals <;> omega
        exact Fin.succ_inj.mp (hi _ _ (Fin.ext same))
      have := ih g hg
      omega

theorem four_shared_iff {N : Nat} :
    (∃ m : Fin 4 → Fin N, Separated fourOffsets 2 m) ↔ 4 ≤ N := by
  constructor
  · rintro ⟨m,h⟩
    apply fin_card_bound m
    intro x y eq
    by_cases ne : x = y
    · exact ne
    obtain ⟨q,adj⟩ := four_edges x y ne
    have := h q x y ne eq
    omega
  · intro h
    refine ⟨fun x => x.castLE h, ?_⟩
    intro q x y ne eq
    exact False.elim (ne (Fin.ext (congrArg (fun i : Fin N => i.val) eq)))

#print axioms four_edges
#print axioms four_exact
#print axioms four_single_two
#print axioms four_single_no_one
#print axioms four_shared_iff

/-- Three sheets already change the rounded bit count with two late reads:
orders [0,1,2] and [0,2,1]. Four sheets are needed to attain the full
four-to-one message ratio. -/
def threeOffsets (q : Fin 2) (x : Fin 3) : Nat :=
  if q=0 then x.val else ([0,2,1] : List Nat).get x

theorem three_exact : Separated threeOffsets 1 (fun _ => (0 : Fin 1)) := by
  unfold Separated
  decide

theorem three_shared_iff {N : Nat} :
    (∃ m : Fin 3 → Fin N, Separated threeOffsets 2 m) ↔ 3 ≤ N := by
  have obstruction : ∀ x y : Fin 3, x ≠ y →
      ¬ (∀ a, threeOffsets a x+2 ≤ threeOffsets a y ∨ threeOffsets a y+2 ≤ threeOffsets a x) := by
    decide
  constructor
  · rintro ⟨m, h⟩
    apply fin_card_bound m
    intro x y eq
    apply Classical.byContradiction
    intro ne
    exact obstruction x y ne (fun a => h a x y ne eq)
  · intro h
    refine ⟨fun x => x.castLE h, ?_⟩
    intro a x y ne eq
    exact False.elim (ne (Fin.ext (congrArg (fun i : Fin N => i.val) eq)))

#print axioms three_exact
#print axioms three_shared_iff

/-- Translate a sheet index by the query phase modulo 2q. Both arguments
are already in a single period. -/
private def rotate (q a x : Nat) : Nat :=
  if x < a then x + 2*q - a else x - a

/-- Read order 0,-1,+1,-2,+2,...,q in rotated coordinates. -/
private def zig (q v : Nat) : Nat :=
  if v < q then 2*v else 2*(2*q-v)-1

def pathOffsets {q : Nat} (a : Fin q) (x : Fin (2*q)) : Nat :=
  zig q (rotate q a.val x.val)

private theorem rotate_lt {q a x : Nat} (ha : a < q) (hx : x < 2*q) :
    rotate q a x < 2*q := by unfold rotate; split <;> omega

private theorem rotate_inj {q a x y : Nat} (ha : a < q)
    (hx : x < 2*q) (hy : y < 2*q) (he : rotate q a x = rotate q a y) : x = y := by
  unfold rotate at he; split at he <;> split at he <;> omega

/-- Each individual query assigns distinct integer starts within the
single period, so its noiseless sheets can all use one message. -/
theorem path_injective {q : Nat} (a : Fin q) (x y : Fin (2*q))
    (he : pathOffsets a x = pathOffsets a y) : x = y := by
  let v := rotate q a.val x.val
  let w := rotate q a.val y.val
  have hv : v < 2*q := rotate_lt a.isLt x.isLt
  have hw : w < 2*q := rotate_lt a.isLt y.isLt
  change zig q v = zig q w at he
  apply Fin.ext
  apply rotate_inj a.isLt x.isLt y.isLt
  change v = w
  unfold zig at he
  split at he <;> split at he <;> omega

theorem path_exact {q : Nat} : Separated (@pathOffsets q) 1 (fun _ => (0 : Fin 1)) := by
  intro a x y ne _
  have h : pathOffsets a x ≠ pathOffsets a y := fun eq => ne (path_injective a x y eq)
  omega

/-- In a single path, parity of the returned interval's start suffices. -/
theorem path_single_two {q : Nat} (a : Fin q) :
    Separated (fun (_ : Unit) => pathOffsets a) 2
      (fun x => (⟨pathOffsets a x % 2, by omega⟩ : Fin 2)) := by
  intro _ x y ne eq
  have hp := congrArg (fun i : Fin 2 => i.val) eq
  change pathOffsets a x % 2 = pathOffsets a y % 2 at hp
  have hn : pathOffsets a x ≠ pathOffsets a y := fun eq => ne (path_injective a x y eq)
  change pathOffsets a x + 2 ≤ pathOffsets a y ∨ pathOffsets a y + 2 ≤ pathOffsets a x
  omega

/-- Positions zero and one exist in every nonempty path. Thus a fixed
query needs two separated labels even if it is known at write time. -/
theorem path_single_no_one {q : Nat} (a : Fin q) (m : Fin (2*q) → Fin 1) :
    ¬Separated (fun (_ : Unit) => pathOffsets a) 2 m := by
  have ha := a.isLt
  let x : Fin (2*q) := ⟨a.val, by omega⟩
  let y : Fin (2*q) := ⟨if a.val = 0 then 2*q-1 else a.val-1, by split <;> omega⟩
  have v : rotate q a.val x.val = 0 := by simp [rotate,x]
  have w : rotate q a.val y.val = 2*q-1 := by
    change (if (if a.val = 0 then 2*q-1 else a.val-1) < a.val then
      (if a.val = 0 then 2*q-1 else a.val-1) + 2*q - a.val
      else (if a.val = 0 then 2*q-1 else a.val-1) - a.val) = 2*q-1
    by_cases ha0 : a.val = 0 <;> simp [ha0] <;> first | omega | (split <;> omega)
  have hx : pathOffsets a x = 0 := by change zig q _ = _; rw [v]; unfold zig; split <;> omega
  have hy : pathOffsets a y = 1 := by change zig q _ = _; rw [w]; unfold zig; split <;> omega
  have ne : x ≠ y := by intro eq; rw [eq,hy] at hx; contradiction
  intro h
  have bad := h () x y ne (Subsingleton.elim _ _)
  dsimp at bad
  omega

private theorem centered_pair {q a x y : Nat} (ha : a < q) (hx : x < 2*q)
    (hy : y < 2*q) (hn : x ≠ y)
    (phase : x+y = 2*a ∨ x+y+1 = 2*a ∨ x+y = 2*a+2*q ∨ x+y+1 = 2*a+2*q) :
    rotate q a x + rotate q a y = 2*q ∨ rotate q a x + rotate q a y + 1 = 2*q := by
  unfold rotate
  split <;> split <;> omega

private theorem zig_adjacent {q v w : Nat} (hv : v < 2*q) (hw : w < 2*q)
    (hn : v ≠ w) (hs : v+w = 2*q ∨ v+w+1 = 2*q) :
    zig q v + 1 = zig q w ∨ zig q w + 1 = zig q v := by
  unfold zig
  split <;> split <;> omega

/-- Walecki's even-order construction: any two distinct states appear
consecutively in at least one queried order. The query is given by half
the rounded-up endpoint sum, reduced modulo q. -/
theorem path_all_edges {q : Nat} (x y : Fin (2*q)) (hn : x ≠ y) :
    ∃ a : Fin q, pathOffsets a x + 1 = pathOffsets a y ∨
      pathOffsets a y + 1 = pathOffsets a x := by
  have hx := x.isLt
  have hy := y.isLt
  have hd : x.val ≠ y.val := fun eq => hn (Fin.ext eq)
  let s := x.val + y.val
  let b := (s+1)/2
  let a := if b < q then b else b-q
  have ha : a < q := by dsimp [a,b,s]; split <;> omega
  have he : x.val+y.val = 2*a ∨ x.val+y.val+1 = 2*a ∨
      x.val+y.val = 2*a+2*q ∨ x.val+y.val+1 = 2*a+2*q := by
    dsimp [a,b,s]; split <;> omega
  refine ⟨⟨a,ha⟩, ?_⟩
  apply zig_adjacent (rotate_lt ha hx) (rotate_lt ha hy)
  · exact fun eq => hd (rotate_inj ha hx hy eq)
  · exact centered_pair ha hx hy hd he

/-- Exact size of the pre-query alphabet in this explicit q-query family. -/
theorem path_shared_iff {q N : Nat} :
    (∃ m : Fin (2*q) → Fin N, Separated (@pathOffsets q) 2 m) ↔ 2*q ≤ N := by
  constructor
  · rintro ⟨m,h⟩
    apply fin_card_bound m
    intro x y eq
    by_cases ne : x = y
    · exact ne
    obtain ⟨a,adj⟩ := path_all_edges x y ne
    have := h a x y ne eq
    omega
  · intro h
    refine ⟨fun x => x.castLE h, ?_⟩
    intro q x y ne eq
    exact False.elim (ne (Fin.ext (congrArg (fun i : Fin N => i.val) eq)))

#print axioms path_injective
#print axioms path_exact
#print axioms path_single_two
#print axioms path_single_no_one
#print axioms path_all_edges
#print axioms path_shared_iff

#print axioms fin_card_bound
#print axioms rotate_lt
#print axioms rotate_inj
#print axioms centered_pair
#print axioms zig_adjacent

end M5.LateQueries
