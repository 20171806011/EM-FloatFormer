import Std

namespace Corruption

abbrev X (n : Nat) := Fin n → Bool

inductive Tree (n : Nat) where
  | leaf : Bool → Tree n
  | node : Fin n → Tree n → Tree n → Tree n → Tree n

def depth : Tree n → Nat
  | .leaf _ => 0
  | .node _ l r e => max (depth l) (max (depth r) (depth e)) + 1

def cost (actual reported : Bool) : Nat := if actual = reported then 0 else 1

def Reach (x : X n) (f s : Nat) (answer : Bool) : Tree n → Prop
  | .leaf b => b = answer
  | .node i l r e =>
      (cost (x i) false ≤ f ∧ Reach x (f-cost (x i) false) s answer l) ∨
      (cost (x i) true ≤ f ∧ Reach x (f-cost (x i) true) s answer r) ∨
      (0 < s ∧ Reach x f (s-1) answer e)

def Correct (t : Tree n) (x : X n) (f s : Nat) (wanted : Bool) : Prop :=
  ∀ a, Reach x f s a t → a = wanted

theorem costs_one_report (a b : Bool) (f g : Nat) (h : 0 < f+g) :
    ∃ c, cost a c ≤ f ∧ cost b c ≤ g ∧ cost a c + cost b c ≤ 1 := by
  by_cases hf : 0 < f
  · refine ⟨b, ?_, ?_, ?_⟩ <;> cases a <;> cases b <;> simp [cost] <;> omega
  · refine ⟨a, ?_, ?_, ?_⟩ <;> cases a <;> cases b <;> simp [cost] <;> omega

-- An adversary can choose a common emitted sequence by exhausting initial
-- erasures and then distributing disagreements between the two worlds.
theorem coupled_answer (t : Tree n) (x y : X n) (f g s : Nat)
    (h : depth t ≤ f+g+s) : ∃ a, Reach x f s a t ∧ Reach y g s a t := by
  induction t generalizing f g s with
  | leaf a => exact ⟨a,rfl,rfl⟩
  | node i l r e hl hr he =>
    have hL := Nat.le_max_left (depth l) (max (depth r) (depth e))
    have hR := Nat.le_trans (Nat.le_max_left (depth r) (depth e))
        (Nat.le_max_right (depth l) (max (depth r) (depth e)))
    have hE := Nat.le_trans (Nat.le_max_right (depth r) (depth e))
        (Nat.le_max_right (depth l) (max (depth r) (depth e)))
    change max (depth l) (max (depth r) (depth e)) + 1 ≤ f+g+s at h
    by_cases hs : 0 < s
    · obtain ⟨a,hx,hy⟩ := he f g (s-1) (by omega)
      exact ⟨a,Or.inr (Or.inr ⟨hs,hx⟩),Or.inr (Or.inr ⟨hs,hy⟩)⟩
    · obtain ⟨c,hx,hy,hz⟩ := costs_one_report (x i) (y i) f g (by omega)
      cases c
      · obtain ⟨a,ax,ay⟩ := hl (f-cost (x i) false) (g-cost (y i) false) s (by omega)
        exact ⟨a,Or.inl ⟨hx,ax⟩,Or.inl ⟨hy,ay⟩⟩
      · obtain ⟨a,ax,ay⟩ := hr (f-cost (x i) true) (g-cost (y i) true) s (by omega)
        exact ⟨a,Or.inr (Or.inl ⟨hx,ax⟩),Or.inr (Or.inl ⟨hy,ay⟩)⟩

def SameCleanPrefix (x y : X n) : Nat → Tree n → Prop
  | 0, _ => True
  | _+1, .leaf _ => True
  | m+1, .node i l r _ =>
      x i = y i ∧ (if x i then SameCleanPrefix x y m r else SameCleanPrefix x y m l)

theorem prefix_coupled (t : Tree n) (x y : X n) (p f g s : Nat)
    (hp : SameCleanPrefix x y p t) (h : depth t ≤ p+f+g+s) :
    ∃ a, Reach x f s a t ∧ Reach y g s a t := by
  induction t generalizing p with
  | leaf a => exact ⟨a,rfl,rfl⟩
  | node i l r er hl hr he =>
    cases p with
    | zero => exact coupled_answer (.node i l r er) x y f g s (by simpa using h)
    | succ m =>
      have hL := Nat.le_max_left (depth l) (max (depth r) (depth er))
      have hR := Nat.le_trans (Nat.le_max_left (depth r) (depth er))
        (Nat.le_max_right (depth l) (max (depth r) (depth er)))
      change max (depth l) (max (depth r) (depth er)) + 1 ≤ m+1+f+g+s at h
      obtain ⟨hv,ht⟩ := hp
      cases hx : x i <;> have hy := hv.symm.trans hx
      · have ht' : SameCleanPrefix x y m l := by simpa [hx] using ht
        obtain ⟨a,ax,ay⟩ := hl m ht' (by omega)
        refine ⟨a, Or.inl ⟨?_,?_⟩, Or.inl ⟨?_,?_⟩⟩ <;> simp [cost,hx,hy,ax,ay]
      · have ht' : SameCleanPrefix x y m r := by simpa [hx] using ht
        obtain ⟨a,ax,ay⟩ := hr m ht' (by omega)
        refine ⟨a, Or.inr (Or.inl ⟨?_,?_⟩), Or.inr (Or.inl ⟨?_,?_⟩)⟩ <;>
          simp [cost,hx,hy,ax,ay]

theorem truthful_prefix_determines_target (t : Tree n) (x y : X n)
    (p f s : Nat) (a b : Bool)
    (hp : SameCleanPrefix x y p t) (h : depth t ≤ p+2*f+s)
    (cx : Correct t x f s a) (cy : Correct t y f s b) : a = b := by
  obtain ⟨o,hx,hy⟩ := prefix_coupled t x y p f f s hp (by omega)
  exact (cx o hx).symm.trans (cy o hy)

theorem majority_after_corruption (f s marked wrong : Nat)
    (hm : marked ≤ s) (hw : wrong ≤ f) :
    2*wrong < (2*f+s+1)-marked := by omega

-- If initial sampling uses f+1 non-erased reports per coordinate,
-- overturning a majority costs that coordinate's maximum count plus
-- every other coordinate's minimum count, not just its local margin.
theorem ambiguous_majority_consumes_half (f min total max : Nat)
    (hreads : min+max=f+1) (hm : min ≤ total)
    (hpossible : max+(total-min)≤f) :
    total < 2*min := by omega

theorem two_ambiguities_impossible (m u v : Nat)
    (sum_min : u+v≤m) (h1 : m < 2*u) (h2 : m < 2*v) : False := by omega

theorem last_completion_remaining (n f time budget : Nat)
    (last : (f+1)*n≤time) (short : budget < (f+1)*n+f) :
    budget-(time-1)≤f := by omega

#print axioms costs_one_report
#print axioms coupled_answer
#print axioms prefix_coupled
#print axioms truthful_prefix_determines_target
#print axioms majority_after_corruption
#print axioms ambiguous_majority_consumes_half
#print axioms two_ambiguities_impossible
#print axioms last_completion_remaining
end Corruption
