import Std

/-! Natural weights model rational masses after common scaling.
    Join is disjoint color allocation; Overlay reuses the same labels. -/
namespace Correlated.Spectrum
set_option maxHeartbeats 5000000

def pref (k : Nat) (a : List Nat) := (a.take k).sum
def descending (a : List Nat) := a.Pairwise (fun x y => y ≤ x)

def overlay : List Nat → List Nat → List Nat
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::overlay xs ys

def merge : List Nat → List Nat → List Nat
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys =>
    if y ≤ x then x::merge xs (y::ys) else y::merge (x::xs) ys
termination_by a b => a.length + b.length

theorem pref_zero (a : List Nat) : pref 0 a = 0 := by simp [pref]
theorem pref_nil (k : Nat) : pref k [] = 0 := by simp [pref]
theorem pref_cons (k x : Nat) (a : List Nat) : pref (k+1) (x::a) = x + pref k a := by
  simp [pref]

theorem pref_monotone (a : List Nat) (i j : Nat) (h : i ≤ j) :
    pref i a ≤ pref j a := by
  induction a generalizing i j with
  | nil => simp [pref]
  | cons x xs ih =>
    cases i with
    | zero => simp [pref]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [pref_cons,pref_cons]
        exact Nat.add_le_add_left (ih i j (by omega)) _

theorem pref_head_step (a : List Nat) (k b : Nat) (cap : ∀ x ∈ a, x ≤ b) :
    pref (k+1) a ≤ b + pref k a := by
  induction a generalizing k with
  | nil => simp [pref]
  | cons x xs ih =>
    cases k with
    | zero => simpa [pref] using cap x (by simp)
    | succ k =>
      rw [pref_cons,pref_cons]
      have h := ih k (fun y hy => cap y (by simp [hy]))
      omega

theorem pref_overlay : ∀ (a b : List Nat) (k : Nat),
    pref k (overlay a b) = pref k a + pref k b
  | [], b, k => by simp [overlay,pref]
  | x::xs, [], k => by simp [overlay,pref]
  | x::xs, y::ys, 0 => by simp [pref]
  | x::xs, y::ys, k+1 => by
    simp only [overlay,pref_cons,pref_overlay xs ys k]
    omega

theorem overlay_cap (a b : List Nat) (x y : Nat)
    (ha : ∀ z ∈ a, z ≤ x) (hb : ∀ z ∈ b, z ≤ y) :
    ∀ z ∈ overlay a b, z ≤ x+y := by
  induction a generalizing b with
  | nil =>
    intro z hh; have p := hb z hh; omega
  | cons u a ih =>
    cases b with
    | nil =>
      intro z hh; have p := ha z hh; omega
    | cons v b =>
      intro z hz
      rw [overlay,List.mem_cons] at hz
      rcases hz with eq|rest
      · have p := ha u (by simp)
        have q := hb v (by simp)
        omega
      · exact ih b (fun w hw => ha w (by simp [hw]))
          (fun w hw => hb w (by simp [hw])) z rest

theorem overlay_descending (a b : List Nat) (ha : descending a) (hb : descending b) :
    descending (overlay a b) := by
  induction a generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    cases b with
    | nil => exact ha
    | cons y ys =>
      obtain ⟨p,q⟩ := List.pairwise_cons.mp ha
      obtain ⟨r,s⟩ := List.pairwise_cons.mp hb
      unfold descending
      rw [overlay,List.pairwise_cons]
      exact ⟨overlay_cap xs ys x y p r,ih ys q s⟩

theorem merge_cap (a b : List Nat) (x : Nat) (ha : ∀ z ∈ a, z ≤ x) (hb : ∀ z ∈ b, z ≤ x) :
    ∀ z ∈ merge a b, z ≤ x := by
  cases a with
  | nil => simpa only [merge] using hb
  | cons u a =>
    cases b with
    | nil => simpa only [merge] using ha
    | cons v b =>
      intro z hz
      rw [merge] at hz
      split at hz
      · rcases List.mem_cons.mp hz with hz|hz
        · subst z; exact ha _ (by simp)
        · exact merge_cap a (v::b) x (fun w hw => ha w (by simp [hw])) hb z hz
      · rcases List.mem_cons.mp hz with hz|hz
        · subst z; exact hb _ (by simp)
        · exact merge_cap (u::a) b x ha (fun w hw => hb w (by simp [hw])) z hz
termination_by a.length + b.length

theorem merge_descending (a b : List Nat) (ha : descending a) (hb : descending b) :
    descending (merge a b) := by
  cases a with
  | nil => simpa only [merge] using hb
  | cons x xs =>
    cases b with
    | nil => simpa only [merge] using ha
    | cons y ys =>
      obtain ⟨p,q⟩ := List.pairwise_cons.mp ha
      obtain ⟨r,s⟩ := List.pairwise_cons.mp hb
      rw [merge]
      split
      · rename_i h
        apply List.pairwise_cons.mpr
        refine ⟨merge_cap _ _ _ p ?_,merge_descending xs (y::ys) q hb⟩
        intro z hz
        rcases List.mem_cons.mp hz with a|b
        · omega
        · exact Nat.le_trans (r z b) h
      · rename_i h
        apply List.pairwise_cons.mpr
        refine ⟨merge_cap _ _ _ ?_ r,merge_descending (x::xs) ys ha s⟩
        intro z hz
        rcases List.mem_cons.mp hz with a|b
        · omega
        · have z := p z b
          omega
termination_by a.length + b.length

theorem merge_upper (a b : List Nat) (ha : descending a) (hb : descending b)
    (i j : Nat) : pref i a + pref j b ≤ pref (i+j) (merge a b) := by
  cases a with
  | nil =>
    rw [merge,pref_nil,Nat.zero_add]
    exact pref_monotone b j (i+j) (by omega)
  | cons x xs =>
    cases b with
    | nil =>
      rw [merge,pref_nil,Nat.add_zero]
      exact pref_monotone (x::xs) i (i+j) (by omega)
    | cons y ys =>
      obtain ⟨p,q⟩ := List.pairwise_cons.mp ha
      obtain ⟨r,s⟩ := List.pairwise_cons.mp hb
      rw [merge]
      split
      · rename_i h
        cases i with
        | zero =>
          cases j with
          | zero => simp [pref]
          | succ j =>
            rw [pref_zero,Nat.zero_add,Nat.zero_add,pref_cons]
            have c := pref_head_step (y::ys) j x (by
              intro z hz
              rcases List.mem_cons.mp hz with h'|h'
              · omega
              · exact Nat.le_trans (r z h') h)
            have g := merge_upper xs (y::ys) q hb 0 j
            simp only [pref_zero,Nat.zero_add] at g
            simp only [pref_cons] at c ⊢
            omega
        | succ i =>
          rw [show i+1+j = (i+j)+1 by omega,pref_cons,pref_cons]
          have g := merge_upper xs (y::ys) q hb i j
          omega
      · rename_i h
        cases j with
        | zero =>
          cases i with
          | zero => simp [pref]
          | succ i =>
            rw [pref_zero,Nat.add_zero,Nat.add_zero,pref_cons]
            have c := pref_head_step (x::xs) i y (by
              intro z hz
              rcases List.mem_cons.mp hz with h'|h'
              · omega
              · have t := p z h'
                omega)
            have g := merge_upper (x::xs) ys ha s i 0
            simp only [pref_zero,Nat.add_zero] at g
            simp only [pref_cons] at c ⊢
            omega
        | succ j =>
          rw [show i+(j+1) = (i+j)+1 by omega,pref_cons,pref_cons]
          have g := merge_upper (x::xs) ys ha s i j
          omega
termination_by a.length + b.length

theorem merge_witness (a b : List Nat) (k : Nat) :
    ∃ i j, i+j = k ∧ pref k (merge a b) = pref i a + pref j b := by
  cases k with
  | zero =>
    exact ⟨0,0,rfl,by simp [pref]⟩
  | succ k =>
    cases a with
    | nil => exact ⟨0,k+1,by omega,by simp [merge,pref]⟩
    | cons x xs =>
      cases b with
      | nil => exact ⟨k+1,0,by omega,by simp [merge,pref]⟩
      | cons y ys =>
        rw [merge]
        split
        · obtain ⟨i,j,h,g⟩ := merge_witness xs (y::ys) k
          exact ⟨i+1,j,by omega,by rw [pref_cons,pref_cons,g]; omega⟩
        · obtain ⟨i,j,h,g⟩ := merge_witness (x::xs) ys k
          exact ⟨i,j+1,by omega,by rw [pref_cons,pref_cons,g]; omega⟩
termination_by k

theorem join_allocation (a b : List Nat) (ha : descending a) (hb : descending b)
    (k B : Nat) :
    pref k (merge a b) ≤ B ↔ ∀ i j, i+j ≤ k → pref i a + pref j b ≤ B := by
  constructor
  · intro h i j hij
    exact Nat.le_trans (merge_upper a b ha hb i j)
      (Nat.le_trans (pref_monotone _ _ _ hij) h)
  · intro h
    obtain ⟨i,j,eq,h'⟩ := merge_witness a b k
    rw [h']
    exact h i j (by omega)

inductive Cotree where
  | atom (weight : Nat)
  | sum (a b : Cotree) -- same palette, disjoint observation branches
  | join (a b : Cotree) -- disjoint palettes, different answer branches

def shape : Cotree → List Nat
  | .atom w => [w]
  | .sum a b => overlay (shape a) (shape b)
  | .join a b => merge (shape a) (shape b)

/-- A weight attainable by recursive palette allocation.
    No premise relating distribution to independence enters. -/
inductive Attain : Cotree → Nat → Nat → Prop where
  | drop (w k : Nat) : Attain (.atom w) k 0
  | keep (w k : Nat) (h : 0 < k) : Attain (.atom w) k w
  | reuse {a b k u v} (p : Attain a k u) (q : Attain b k v) :
     Attain (.sum a b) k (u+v)
  | split {a b k i j u v} (h : i+j ≤ k) (p : Attain a i u) (q : Attain b j v) :
     Attain (.join a b) k (u+v)

theorem shape_descending (T : Cotree) : descending (shape T) := by
  induction T with
  | atom w => simp [shape,descending]
  | sum a b ih₁ ih₂ => exact overlay_descending _ _ ih₁ ih₂
  | join a b ih₁ ih₂ => exact merge_descending _ _ ih₁ ih₂

theorem upper {T k u} (h : Attain T k u) : u ≤ pref k (shape T) := by
  induction h with
  | drop => omega
  | keep w k h =>
    cases k with
    | zero => omega
    | succ k => simp [shape,pref]
  | reuse p q h₁ h₂ =>
    simp only [shape,pref_overlay]
    omega
  | split h p q h₁ h₂ =>
    simp only [shape]
    apply Nat.le_trans (Nat.add_le_add h₁ h₂)
    exact Nat.le_trans (merge_upper _ _ (shape_descending _) (shape_descending _) _ _)
      (pref_monotone _ _ _ h)

theorem attain_max (T : Cotree) (k : Nat) : Attain T k (pref k (shape T)) := by
  induction T generalizing k with
  | atom w =>
    cases k with
    | zero => exact Attain.drop w 0
    | succ k => simpa [shape,pref] using Attain.keep w (k+1) (by omega)
  | sum a b p q =>
    simp only [shape,pref_overlay]
    exact Attain.reuse (p k) (q k)
  | join a b p q =>
    obtain ⟨i,j,h,g⟩ := merge_witness (shape a) (shape b) k
    rw [shape,g]
    exact Attain.split (by omega) (p i) (q j)

theorem fixed_budget_iff (T : Cotree) (k B : Nat) :
    (∃ u, Attain T k u ∧ B ≤ u) ↔ B ≤ pref k (shape T) := by
  constructor
  · rintro ⟨u,a,b⟩; exact Nat.le_trans b (upper a)
  · intro h; exact ⟨_,attain_max T k,h⟩

def tails (w : List Nat) (k : Nat) := w.sum - pref k w
def expectedCost (w charges : List Nat) (off : Nat) :=
  ((List.zipIdx charges off).map (fun p => p.1 * tails w p.2)).sum

theorem tails_domination (a b : List Nat) (h : a.sum = b.sum)
    (p : ∀ k, pref k b ≤ pref k a) (k : Nat) : tails a k ≤ tails b k := by
  have q := p k
  unfold tails
  omega

theorem nested_cost (a b costs : List Nat) (h : a.sum = b.sum)
    (p : ∀ k, pref k b ≤ pref k a) (i : Nat) :
    expectedCost a costs i ≤ expectedCost b costs i := by
  induction costs generalizing i with
  | nil => simp [expectedCost]
  | cons x xs ih =>
    have q := Nat.mul_le_mul_left x (tails_domination a b h p i)
    have r := ih (i+1)
    unfold expectedCost at r ⊢
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons]
    omega

end Correlated.Spectrum
