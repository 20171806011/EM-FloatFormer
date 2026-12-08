import OneBit

/-!
Two late Boolean queries, two candidate actions at each query. An action
tuple is fixed per label everywhere, including between different blocks.
When all cross-block pairs are safe, each block can be colored independently
after the multiplicities of the four tuples have been chosen once.
-/
namespace M5.Blocks

open M5.OneBit
variable {H M G : Type}

def Fixed (clash : Plan → H → H → Prop) (palette : M → Plan) (c : H → M) : Prop :=
  ∀ x y, c x = c y → ¬clash (palette (c x)) x y

def Feasible (clash : Plan → H → H → Prop) (k : Nat) : Prop :=
  ∃ (palette : Fin k → Plan) (c : H → Fin k), Fixed clash palette c

def Separated (clash : Plan → H → H → Prop) (block : H → G) : Prop :=
  ∀ p x y, block x ≠ block y → ¬clash p x y

/-- A block assignment is defined only on its own rows; empty blocks need no labels. -/
def Local (clash : Plan → H → H → Prop) (palette : M → Plan) (block : H → G) (g : G) : Prop :=
  ∃ c : {x // block x = g} → M, ∀ x y, c x = c y → ¬clash (palette (c x)) x.val y.val

theorem fixedPalette_iff_blocks (clash : Plan → H → H → Prop) (p : M → Plan)
    (block : H → G) (apart : Separated clash block) :
    (∃ c : H → M, Fixed clash p c) ↔ ∀ g, Local clash p block g := by
  constructor
  · rintro ⟨c,safe⟩ g
    exact ⟨fun x => c x.val, fun x y h => safe x.val y.val h⟩
  · intro loc
    let c (x : H) := (loc (block x)).choose ⟨x,rfl⟩
    refine ⟨c, ?_⟩
    intro x y same
    by_cases B : block x = block y
    · have coherent (g : G) (e : block y = g) : (loc g).choose ⟨y,e⟩ = c y := by
        subst g; rfl
      exact (loc (block x)).choose_spec ⟨x,rfl⟩ ⟨y,B.symm⟩ (same.trans (coherent _ B.symm).symm)
    · exact apart _ x y B

abbrev Counts := Plan → Nat
abbrev Slot (n : Counts) := (p : Plan) × Fin (n p)

def total (n : Counts) := n .aa + n .ab + n .ba + n .bb

private def bucket {k} (palette : Fin k → Plan) (p : Plan) :=
  (List.finRange k).filter (fun i => decide (palette i = p))

private theorem partition_count {T : Type} (l : List T) (p : T → Plan) :
    total (fun a => (l.filter fun x => decide (p x = a)).length) = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases eq : p x <;> simp [total,List.filter_cons,eq] at * <;> omega

/-- Relabel arbitrary messages by (complete tuple, ordinal within that tuple).
Original label recovery proves injectivity even for repeated tuples. -/
theorem normalize {k : Nat} (palette : Fin k → Plan) :
    ∃ n : Counts, total n = k ∧ ∃ embed : Fin k → Slot n,
      (∀ i, (embed i).1 = palette i) ∧ ∀ i j, embed i = embed j → i = j := by
  let n : Counts := fun p => (bucket palette p).length
  have member (i : Fin k) : i ∈ bucket palette (palette i) := by
    simp [bucket,List.finRange,List.mem_ofFn]
  have idx (i : Fin k) : ∃ j : Fin (n (palette i)), (bucket palette (palette i)).get j = i :=
    List.get_of_mem (member i)
  let embed (i : Fin k) : Slot n := ⟨palette i,(idx i).choose⟩
  let recover (s : Slot n) := (bucket palette s.1).get s.2
  refine ⟨n, ?_, embed, fun _ => rfl, ?_⟩
  · simpa [n,bucket] using partition_count (List.finRange k) palette
  · intro i j same
    exact (idx i).choose_spec.symm.trans ((congrArg recover same).trans (idx j).choose_spec)

/-- Linearize slots as four consecutive intervals of labels. -/
def start (n : Counts) : Plan → Nat
  | .aa => 0
  | .ab => n .aa
  | .ba => n .aa + n .ab
  | .bb => n .aa + n .ab + n .ba

def slotIndex (n : Counts) (s : Slot n) : Fin (total n) :=
  ⟨start n s.1 + s.2.val, by
    obtain ⟨p,i⟩ := s
    have h := i.isLt
    cases p <;> simp only [start,total] at * <;> omega⟩

def tupleAt (n : Counts) (i : Fin (total n)) : Plan :=
  if i.val < n .aa then .aa
  else if i.val < n .aa + n .ab then .ab
  else if i.val < n .aa + n .ab + n .ba then .ba
  else .bb

theorem tuple_index (n : Counts) (s : Slot n) : tupleAt n (slotIndex n s) = s.1 := by
  obtain ⟨p,i⟩ := s
  have hi := i.isLt
  cases p <;> simp only [tupleAt,slotIndex,start,Nat.zero_add] <;> split <;>
    first | rfl | (exfalso; omega) | split <;> first | rfl | (exfalso; omega) | split <;> first | rfl | omega

theorem slotIndex_injective (n : Counts) (s t : Slot n)
    (same : slotIndex n s = slotIndex n t) : s = t := by
  have tags := (tuple_index n s).symm.trans ((congrArg (tupleAt n) same).trans (tuple_index n t))
  obtain ⟨p,i⟩ := s
  obtain ⟨q,j⟩ := t
  change p = q at tags
  cases tags
  have val := congrArg Fin.val same
  change start n p + i.val = start n p + j.val at val
  have ij := Fin.ext (Nat.add_left_cancel val)
  cases ij
  rfl

/-- For all budgets, including infeasible budgets, the only information
shared across blocks is the same vector of four multiplicities. -/
theorem multiplicities_iff (clash : Plan → H → H → Prop) (block : H → G)
    (apart : Separated clash block) (k : Nat) :
    Feasible clash k ↔ ∃ n : Counts, total n = k ∧
      ∀ g, Local clash (fun s : Slot n => s.1) block g := by
  constructor
  · rintro ⟨palette,c,safe⟩
    obtain ⟨n,card,f,tag,inj⟩ := normalize palette
    refine ⟨n,card,(fixedPalette_iff_blocks _ _ _ apart).mp ⟨fun x => f (c x), ?_⟩⟩
    intro x y same
    change ¬clash (f (c x)).1 x y
    rw [tag]
    exact safe x y (inj _ _ same)
  · rintro ⟨n,card,blocks⟩
    subst k
    obtain ⟨c,safe⟩ := (fixedPalette_iff_blocks _ _ _ apart).mpr blocks
    refine ⟨tupleAt n,fun x => slotIndex n (c x),?_⟩
    intro x y same
    rw [tuple_index]
    exact safe x y (slotIndex_injective _ _ _ same)

/-- Once the common palette has at least as many labels as the largest
block, *every* tuple selection works. Reuse the local row number across
blocks. The index input is a certificate of the promised block size. -/
theorem large_palette (clash : Plan → H → H → Prop) (block : H → G)
    (apart : Separated clash block) (irref : ∀ p x, ¬clash p x x)
    {b k : Nat} (index : H → Fin b)
    (numbered : ∀ x y, block x = block y → index x = index y → x = y)
    (hk : b ≤ k) (palette : Fin k → Plan) :
    ∃ c : H → Fin k, Fixed clash palette c := by
  refine ⟨fun x => (index x).castLE hk, ?_⟩
  intro x y h
  by_cases B : block x = block y
  · have eq := numbered x y B (Fin.ext (congrArg (fun z : Fin k => z.val) h))
    cases eq
    exact irref _ x
  · exact apart _ _ _ B

theorem trim_to_block_size (clash : Plan → H → H → Prop) (block : H → G)
    (apart : Separated clash block) (irref : ∀ p x, ¬clash p x x)
    {b k : Nat} (index : H → Fin b)
    (numbered : ∀ x y, block x = block y → index x = index y → x = y) :
    Feasible clash k ↔ Feasible clash (min b k) := by
  by_cases le : b ≤ k
  · rw [Nat.min_eq_left le]
    have enough (r : Nat) (bound : b ≤ r) : Feasible clash r :=
      ⟨fun _ => .aa, large_palette clash block apart irref index numbered bound _⟩
    exact ⟨fun _ => enough b (Nat.le_refl _),fun _ => enough k le⟩
  · rw [Nat.min_eq_right (by omega : k ≤ b)]

/-- Bridge an actual two-query selector to the four possible tuple types. -/
def encodePlan (a : Bool → Bool) : Plan :=
  match a false, a true with
  | false,false => .aa
  | false,true => .ab
  | true,false => .ba
  | true,true => .bb

theorem action_encode (a : Bool → Bool) (q : Bool) : action (encodePlan a) q = a q := by
  cases q <;> cases f : a false <;> cases t : a true <;> simp [encodePlan,action,f,t]

/-- A real protocol must select one action per label and query before the
read is obtained, exactly as in the gap threshold for quadratic risk. -/
theorem feasible_gap (t : Table H) (g k : Nat) :
    Feasible (conflict t g) k ↔
    ∃ (c : H → Fin k) (a : Fin k → Bool → Bool), ∀ q x y, x ≠ y → c x = c y →
      Apart g (t q (a (c x) q) x) (t q (a (c y) q) y) := by
  constructor
  · rintro ⟨p,c,ok⟩
    refine ⟨c,fun m q => action (p m) q,?_⟩
    intro q x y different eq
    rw [←eq]
    apply Classical.byContradiction
    intro no
    exact ok x y eq ⟨different,q,no⟩
  · rintro ⟨c,a,ok⟩
    refine ⟨fun m => encodePlan (a m),c,?_⟩
    intro x y same bad
    obtain ⟨diff,q,no⟩ := bad
    have good := ok q x y diff same
    rw [←same] at good
    exact no (by simpa only [action_encode] using good)

/-- Exhaust only the assignments of a *single block* of r rows to a fixed
palette of k labels. Emptiness of the palette and of the block is allowed. -/
def assignments (k : Nat) : (r : Nat) → List (Fin r → Fin k)
  | 0 => [Fin.elim0]
  | r+1 => (List.finRange k).flatMap (fun m => (assignments k r).map (Fin.cases m))

theorem assignments_complete (k r : Nat) (f : Fin r → Fin k) : f ∈ assignments k r := by
  induction r with
  | zero =>
    have eq : f = Fin.elim0 := funext (fun x => x.elim0)
    simp [assignments,eq]
  | succ r ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0, by simp [List.finRange,List.mem_ofFn], ?_⟩
    apply List.mem_map.mpr
    refine ⟨fun i => f i.succ,ih _,funext ?_⟩
    exact Fin.cases rfl (fun _ => rfl)

theorem assignments_length (k r : Nat) : (assignments k r).length = k^r := by
  induction r with
  | zero => simp [assignments]
  | succ r ih =>
    simp [assignments, List.length_flatMap, ih, List.map_const', Nat.pow_succ, Nat.mul_comm]

theorem block_search_bound (k r b : Nat) (hk : k ≤ b) (hr : r ≤ b) :
    (assignments k r).length ≤ b^b := by
  rw [assignments_length]
  have le := Nat.pow_le_pow_left hk r
  cases b with
  | zero =>
    have eq : r=0 := by omega
    simp [eq]
  | succ b => exact Nat.le_trans le (Nat.pow_le_pow_right (Nat.succ_pos b) hr)

/-- The search over local assignments is sufficient and necessary even if
the enumeration of rows has duplicates, provided it contains the whole block.
Using each row once gives r equal to its cardinality. -/
theorem local_iff_assignments {r k : Nat} (clash : Plan → H → H → Prop)
    (p : Fin k → Plan) (block : H → G) (g : G) (row : Fin r → H)
    (inside : ∀ i, block (row i) = g) (covers : ∀ x, block x = g → ∃ i, row i = x) :
    Local clash p block g ↔ ∃ f ∈ assignments k r,
      ∀ i j, f i = f j → ¬clash (p (f i)) (row i) (row j) := by
  constructor
  · rintro ⟨c,ok⟩
    let f (i : Fin r) := c ⟨row i,inside i⟩
    exact ⟨f,assignments_complete _ _ _,fun i j => ok ⟨_,inside i⟩ ⟨_,inside j⟩⟩
  · rintro ⟨f,_,ok⟩
    let idx (x : {z // block z = g}) := (covers x.val x.property).choose
    have recover (x : {z // block z = g}) : row (idx x) = x.val := (covers x.val x.property).choose_spec
    refine ⟨fun x => f (idx x),?_⟩
    intro x y same
    simpa only [recover] using ok (idx x) (idx y) same

#print axioms fixedPalette_iff_blocks
#print axioms partition_count
#print axioms normalize
#print axioms tuple_index
#print axioms slotIndex_injective
#print axioms multiplicities_iff
#print axioms large_palette
#print axioms trim_to_block_size
#print axioms action_encode
#print axioms feasible_gap
#print axioms assignments_complete
#print axioms assignments_length
#print axioms block_search_bound
#print axioms local_iff_assignments
end M5.Blocks
