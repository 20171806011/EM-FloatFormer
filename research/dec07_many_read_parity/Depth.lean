import Std

namespace ManyRead

abbrev X (n : Nat) := Fin n → Bool

inductive Tree (n : Nat) where
  | leaf : Bool → Tree n
  | node : Fin n → Tree n → Tree n → Tree n

def depth : Tree n → Nat
  | .leaf _ => 0
  | .node _ a b => max (depth a) (depth b) + 1

def eval : Tree n → X n → Bool
  | .leaf b, _ => b
  | .node i a b, x => if x i then eval b x else eval a x

def reads : Tree n → X n → List (Fin n)
  | .leaf _, _ => []
  | .node i a b, x => i :: if x i then reads b x else reads a x

theorem length_reads_le (t : Tree n) (x : X n) : (reads t x).length ≤ depth t := by
  induction t with
  | leaf b => simp [reads, depth]
  | node i a b ha hb =>
    cases hx : x i <;> simp [reads, depth, hx]
    · exact Nat.le_trans ha (Nat.le_max_left _ _)
    · exact Nat.le_trans hb (Nat.le_max_right _ _)

theorem equal_on_path (t : Tree n) (x y : X n)
    (h : ∀ i, i ∈ reads t x → x i = y i) : eval t x = eval t y := by
  induction t with
  | leaf b => rfl
  | node i a b ha hb =>
    have hi : x i = y i := h i (by simp [reads])
    cases hxi : x i <;> have hyi := hi.symm.trans hxi <;>
      simp [eval, reads, hxi, hyi] at *
    · exact ha (fun j hj => h j hj)
    · exact hb (fun j hj => h j hj)

def bit (b : Bool) : Int := if b then 1 else 0

abbrev P (n : Nat) := List (Int × List (Fin n))

def monomial (x : X n) : List (Fin n) → Int
  | [] => 1
  | i :: is => bit (x i) * monomial x is

def sum (x : X n) : P n → Int
  | [] => 0
  | (c,m) :: rest => c * monomial x m + sum x rest

def neg (p : P n) : P n := p.map (fun (c,m) => (-c,m))
def mulBit (i : Fin n) (p : P n) : P n := p.map (fun (c,m) => (c,i::m))

theorem sum_append (x : X n) (p q : P n) : sum x (p++q) = sum x p + sum x q := by
  induction p with
  | nil => simp [sum]
  | cons u p ih =>
    obtain ⟨c,m⟩ := u
    simp [sum, ih, Int.add_assoc]

theorem sum_neg (x : X n) (p : P n) : sum x (neg p) = -sum x p := by
  induction p with
  | nil => simp [sum, neg]
  | cons u p ih =>
    obtain ⟨c,m⟩ := u
    simp [sum, neg, Int.neg_mul] at *
    omega

theorem sum_mulBit (x : X n) (i : Fin n) (p : P n) :
    sum x (mulBit i p) = bit (x i) * sum x p := by
  induction p with
  | nil => simp [sum, mulBit]
  | cons u p ih =>
    obtain ⟨c,m⟩ := u
    simp [sum, mulBit, monomial] at *
    cases hx : x i <;> simp [bit, hx] at *
    · omega
    · exact ih

def poly : Tree n → P n
  | .leaf b => [(bit b,[])]
  | .node i a b => poly a ++ mulBit i (poly b ++ neg (poly a))

theorem poly_correct (t : Tree n) (x : X n) : sum x (poly t) = bit (eval t x) := by
  induction t with
  | leaf b => simp [poly, eval, sum, monomial]
  | node i a b ha hb =>
    simp only [poly, sum_append, sum_mulBit, sum_neg, ha, hb]
    cases hx : x i <;> simp [bit, eval, hx] <;> omega

theorem poly_degree (t : Tree n) (term : Int × List (Fin n))
    (h : term ∈ poly t) : term.2.length ≤ depth t := by
  induction t generalizing term with
  | leaf b =>
    have ht : term = (bit b,[]) := by simpa [poly] using h
    simp [ht, depth]
  | node i a b ha hb =>
    rw [poly, List.mem_append] at h
    rcases h with h | h
    · exact Nat.le_trans (ha term h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))
    · rcases List.mem_map.mp h with ⟨u,hu,rfl⟩
      obtain ⟨c,m⟩ := u
      rw [List.mem_append] at hu
      rcases hu with hu | hu
      · have ht := Nat.le_trans (hb (c,m) hu) (Nat.le_max_right (depth a) (depth b))
        simpa [depth] using Nat.succ_le_succ ht
      · rcases List.mem_map.mp hu with ⟨v,hv,he⟩
        obtain ⟨d,k⟩ := v
        have he2 : k = m := congrArg Prod.snd he
        have ht := Nat.le_trans (ha (d,k) hv) (Nat.le_max_left (depth a) (depth b))
        simpa [depth, he2] using Nat.succ_le_succ ht

def mapResult (f : Bool → Bool) : Tree n → Tree n
  | .leaf a => .leaf (f a)
  | .node i l r => .node i (mapResult f l) (mapResult f r)

theorem eval_mapResult (f : Bool → Bool) (t : Tree n) (x : X n) :
    eval (mapResult f t) x = f (eval t x) := by
  induction t with
  | leaf b => rfl
  | node i l r hl hr => cases h : x i <;> simp [mapResult, eval, h, hl, hr]

theorem depth_mapResult (f : Bool → Bool) (t : Tree n) :
    depth (mapResult f t) = depth t := by
  induction t with
  | leaf b => rfl
  | node i l r hl hr => simp [mapResult, depth, hl, hr]

def xorTrees (b : Tree n) : Tree n → Tree n
  | .leaf a => mapResult (fun r => a ^^ r) b
  | .node i l r => .node i (xorTrees b l) (xorTrees b r)

theorem eval_xorTrees (a b : Tree n) (x : X n) :
    eval (xorTrees b a) x = (eval a x ^^ eval b x) := by
  induction a with
  | leaf v => exact eval_mapResult (fun r => v ^^ r) b x
  | node i l r hl hr => cases h : x i <;> simp [xorTrees, eval, h, hl, hr]

theorem depth_xorTrees (a b : Tree n) : depth (xorTrees b a) ≤ depth a + depth b := by
  induction a with
  | leaf z => simp [xorTrees, depth, depth_mapResult]
  | node i l r hl hr =>
    have il : depth (xorTrees b l) ≤ max (depth l) (depth r) + depth b :=
      Nat.le_trans hl (Nat.add_le_add_right (Nat.le_max_left _ _) _)
    have ir : depth (xorTrees b r) ≤ max (depth l) (depth r) + depth b :=
      Nat.le_trans hr (Nat.add_le_add_right (Nat.le_max_right _ _) _)
    have mm := Nat.max_le.mpr ⟨il,ir⟩
    simp only [xorTrees, depth]
    omega

#print axioms length_reads_le
#print axioms equal_on_path
#print axioms poly_correct
#print axioms poly_degree
#print axioms eval_xorTrees
#print axioms depth_xorTrees
end ManyRead
