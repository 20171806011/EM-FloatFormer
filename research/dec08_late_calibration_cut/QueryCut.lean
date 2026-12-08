import Lean
namespace QueryCut

abbrev Edge := Nat × Nat

def count {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + count f xs

theorem count_mono {α : Type} (f g : α → Bool) (xs : List α)
    (h : ∀ x, f x = true → g x = true) : count f xs ≤ count g xs := by
  induction xs with
  | nil => simp [count]
  | cons a as ih =>
    cases hf : f a with
    | false => simp only [count, hf]; split <;> simp_all <;> omega
    | true => simp [count, hf, h a hf, Nat.add_le_add_left ih]

def readEdge (x : Nat → Int) (p : Edge) : Int := x p.2 - x p.1
def shift (x y : Nat → Int) (v : Nat) : Int := y v - x v

theorem same_edge_iff (x y : Nat → Int) (p : Edge) :
    readEdge x p = readEdge y p ↔ shift x y p.1 = shift x y p.2 := by
  simp only [readEdge, shift]
  omega

def side (x y : Nat → Int) (s v : Nat) : Bool := decide (shift x y v = shift x y s)
def cut (A : Nat → Bool) (p : Edge) : Bool := decide (A p.1 ≠ A p.2)

theorem two_truths_create_separating_cut (x y : Nat → Int) (s t : Nat)
    (h : readEdge x (s,t) ≠ readEdge y (s,t)) :
    side x y s s = true ∧ side x y s t = false := by
  have ne : shift x y t ≠ shift x y s := by
    intro h'
    exact h ((same_edge_iff x y (s,t)).2 h'.symm)
  simp [side, ne]

theorem cut_lower_distance (x y : Nat → Int) (s : Nat) (edges : List Edge) :
    count (cut (side x y s)) edges ≤ count (fun p => decide (readEdge x p ≠ readEdge y p)) edges := by
  apply count_mono
  intro p hp
  apply decide_eq_true
  intro h
  have eq := (same_edge_iff x y p).1 h
  exact (of_decide_eq_true hp) (by simp [side, eq])

def stateFor (A : Nat → Bool) (v : Nat) : Int := if A v then 1 else 0

theorem cut_witness (A : Nat → Bool) (p : Edge) :
    readEdge (fun _ => 0) p ≠ readEdge (stateFor A) p ↔ cut A p = true := by
  cases ha : A p.1 <;> cases hb : A p.2 <;> simp [readEdge,stateFor,cut,ha,hb]

abbrev Row := Int × Int × Option Int

def differ (r : Row) : Bool := decide (r.1 ≠ r.2.1)
def dropped (r : Row) : Bool := r.2.2.isNone
def wrongA (r : Row) : Bool :=
  match r.2.2 with
  | none => false
  | some v => decide (r.1 ≠ v)
def wrongB (r : Row) : Bool :=
  match r.2.2 with
  | none => false
  | some v => decide (r.2.1 ≠ v)

theorem row_budget (r : Row) :
    (if differ r then 1 else 0 : Nat) ≤
      (if dropped r then 1 else 0) + (if wrongA r then 1 else 0) + (if wrongB r then 1 else 0) := by
  obtain ⟨a,b,o⟩ := r
  cases o with
  | none => simp [differ,dropped,wrongA,wrongB]; split <;> omega
  | some v =>
    by_cases h : a = v
    · simp [differ,dropped,wrongA,wrongB,h,ne_comm]
    · simp [differ,dropped,wrongA,wrongB,h]; split <;> split <;> omega

theorem ambiguity_budget (rows : List Row) :
    count differ rows ≤ count dropped rows + count wrongA rows + count wrongB rows := by
  induction rows with
  | nil => simp [count]
  | cons r rs ih =>
    have hr := row_budget r
    simp only [count]
    omega

theorem split_budget (d e s : Nat) (h : d ≤ 2*e+s) :
    ∃ a b c, d=a+b+c ∧ a≤e ∧ b≤e ∧ c≤s := by
  let c := min d s
  let a := min (d-c) e
  exact ⟨a,d-c-a,c, by dsimp [a,c]; omega, by dsimp [a,c]; omega,
    by dsimp [a,c]; omega, by dsimp [a,c]; omega⟩

theorem one_read_at_threshold (current threshold : Nat) (crosses : Bool)
    (h : threshold ≤ current) :
    threshold+1 ≤ current + (if crosses then 1 else 0) ↔
      (current=threshold → crosses=true) := by
  cases crosses <;> simp <;> omega

-- Parallel edges/reads are separate list entries.
def sharedRelay : List Edge := [(0,1),(0,2),(0,3),(1,4),(2,4),(3,4),(4,5),(4,5),(4,5)]
def separateRelays : List Edge := [(0,1),(1,5),(0,2),(2,5),(0,3),(3,5),(1,4),(2,4),(3,4)]
def mask (m v : Nat) : Bool := m.testBit v
def relevant (m : Nat) : Bool := mask m 0 != mask m 5
def cuts (edges : List Edge) :=
  ((List.range 64).filter relevant).map (fun m => count (cut (mask m)) edges)

theorem both_examples_edge_cut_three :
    (cuts sharedRelay).all (fun n => decide (3≤n)) = true ∧
    (cuts separateRelays).all (fun n => decide (3≤n)) = true ∧
    (cuts sharedRelay).contains 3 = true ∧ (cuts separateRelays).contains 3 = true := by decide

def hit (F : Nat → Bool) (p : Edge) := F p.1 || F p.2
theorem group_union_covers_cut (x y : Nat → Int) (s : Nat) (p : Edge)
    (f g erased : Edge → Bool)
    (ok : f p = false → g p = false → erased p = false → readEdge x p = readEdge y p)
    (hc : cut (side x y s) p = true) :
    f p || g p || erased p := by
  cases hf : f p <;> cases hg : g p <;> cases hz : erased p <;> simp [hf,hg,hz]
  have eq := (same_edge_iff x y p).1 (ok hf hg hz)
  exact (of_decide_eq_true hc) (by simp [side,eq])

theorem vertex_union_hides_cut (x y : Nat → Int) (s : Nat) (p : Edge)
    (f g : Nat → Bool)
    (ok : hit f p = false → hit g p = false → readEdge x p = readEdge y p)
    (hc : cut (side x y s) p = true) :
    hit f p || hit g p := by
  cases hf : hit f p <;> cases hg : hit g p <;> simp [hf,hg]
  have eq := (same_edge_iff x y p).1 (ok hf hg)
  exact (of_decide_eq_true hc) (by simp [side,eq])

def crossOutside (edges : List Edge) (m : Nat) (F : Nat → Bool) :=
  edges.any (fun p => cut (mask m) p && !hit F p)

theorem shared_vertex_cut :
    crossOutside sharedRelay 15 (fun v => v==4) = false ∧ relevant 15 = true := by decide

theorem separate_survives_two_bad :
    ([1,2,3,4] : List Nat).all (fun i =>
      ([1,2,3,4] : List Nat).all (fun j =>
        ((List.range 64).filter relevant).all (fun m =>
          crossOutside separateRelays m (fun v => v==i || v==j)))) = true := by decide

#print axioms count_mono
#print axioms same_edge_iff
#print axioms two_truths_create_separating_cut
#print axioms cut_lower_distance
#print axioms cut_witness
#print axioms row_budget
#print axioms ambiguity_budget
#print axioms split_budget
#print axioms one_read_at_threshold
#print axioms both_examples_edge_cut_three
#print axioms group_union_covers_cut
#print axioms vertex_union_hides_cut
#print axioms shared_vertex_cut
#print axioms separate_survives_two_bad
end QueryCut
