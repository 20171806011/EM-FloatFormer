import Std
/-!
Independent kernel checks for the local-repair manuscript.
No claim about entropy, asymptotic optimality or the physical model is
formalised here.  All probabilities in the counting lemma are ratios of
finite cardinalities; the application to uniformly permuted labels is
explained separately in the paper.
-/
namespace EarlyPilot

/-- A deterministic read tree once a sealed message, question, failed
track, and a private tape have been fixed. No nonadaptivity assumption. -/
inductive Tree (A : Type) where
 | done : Bool → Tree A
 | ask : A → Tree A → Tree A → Tree A

namespace Tree
variable {A : Type}

def eval : Tree A → (A → Bool) → Bool
 | .done b, _ => b
 | .ask i l r, x => if x i then r.eval x else l.eval x

def path : Tree A → (A → Bool) → List A
 | .done _, _ => []
 | .ask i l r, x => i :: (if x i then r.path x else l.path x)

def tape : Tree A → (A → Bool) → List Bool
 | .done _, _ => []
 | .ask i l r, x => x i :: (if x i then r.tape x else l.tape x)

def replay : Tree A → (A → Option Bool) → Option Bool
 | .done b, _ => some b
 | .ask i l r, y =>
   match y i with
   | none => none
   | some false => l.replay y
   | some true => r.replay y

def visible (x seen : A → Bool) : A → Option Bool :=
 fun i => if seen i then some (x i) else none

/-- Knowing only the visible prefix is enough to tell whether the
actual adaptive path lies inside it. Success returns the actual output. -/
theorem replay_exact (t : Tree A) (x seen : A → Bool) :
    t.replay (visible x seen) =
      if (t.path x).all seen then some (t.eval x) else none := by
  induction t with
  | done b => simp [eval, path, replay]
  | ask i l r hl hr =>
    cases hs : seen i <;> cases hx : x i <;>
      simp [eval, path, replay, visible, hs, hx] at hl hr ⊢ <;> assumption

/-- A transcript of values determines addresses and output for any
adaptive tree. Repeated probes and early terminations are permitted. -/
theorem transcript (t : Tree A) (x y : A → Bool)
    (h : t.tape x = t.tape y) :
    t.path x = t.path y ∧ t.eval x = t.eval y ∧
      ∀ i ∈ t.path x, x i = y i := by
  induction t with
  | done b => simp [path,eval]
  | ask i l r hl hr =>
    cases hx : x i <;> cases hy : y i <;> simp [tape,hx,hy] at h
    · obtain ⟨hp,he,hv⟩ := hl h
      simp [path,eval,hx,hy,hp,he]
      rw [← hp]
      exact hv
    · obtain ⟨hp,he,hv⟩ := hr h
      simp [path,eval,hx,hy,hp,he]
      rw [← hp]
      exact hv

/-- Revealing the selected values plus all residual values is invertible;
the addresses of selected entries do not need an extra description. -/
theorem injective_disclosure (t : Tree A) (x y : A → Bool)
    (h : t.tape x = t.tape y) (outside : ∀ i, i ∉ t.path x → x i = y i) :
    x = y := by
  funext i
  by_cases p : i ∈ t.path x
  · exact (transcript t x y h).2.2 i p
  · exact outside i p

end Tree

/-- Every ordering of the helper set permits r+1 insertion ranks for
the target, exactly one of which lies after every helper. -/
theorem one_last_rank (r : Nat) :
    ((List.range (r+1)).filter (fun k => k == r)).length = 1 := by
  have h : (List.range r).filter (fun k => k == r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have lt : a < r := List.mem_range.mp ha
    simp [Nat.ne_of_lt lt]
  rw [List.range_succ, List.filter_append, h]
  simp

/-- An arbitrary bit-estimation error f attached to a fixed helper
ordering contributes exactly once among its r+1 target-rank insertions. -/
theorem counted_errors {A : Type} (rows : List A) (r : Nat) (f : A → Nat) :
    ((rows.flatMap (fun a =>
        ((List.range (r+1)).filter (fun j => j == r)).map (fun _ => f a)))).sum =
     (rows.map f).sum := by
  have h : (List.range (r+1)).filter (fun j => j == r) = [r] := by
    have hh : (List.range r).filter (fun j => j == r) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have lt : a < r := List.mem_range.mp ha
      simp [Nat.ne_of_lt lt]
    rw [List.range_succ, List.filter_append, hh]
    simp
  rw [h]
  induction rows with
  | nil => simp
  | cons a tail ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons]
    exact congrArg (fun z => f a + z) ih

/-- Noisy group parity followed by exact helper reads: the error bit
on the recovered original is exactly the parity-code error bit. -/
theorem parity_transfer (target helper err : Bool) :
    (((target ^^ helper) ^^ err) ^^ helper) = (target ^^ err) := by
  cases target <;> cases helper <;> cases err <;> decide

#print axioms Tree.replay_exact
#print axioms Tree.transcript
#print axioms Tree.injective_disclosure
#print axioms one_last_rank
#print axioms counted_errors
#print axioms parity_transfer
end EarlyPilot

