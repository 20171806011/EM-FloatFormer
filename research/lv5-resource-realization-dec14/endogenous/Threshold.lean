import Parity
/- Exact mode-count upper bounds on adaptive comparator trees and
   fixed threshold lists with an arbitrary final terminal decoder. -/
namespace Steering
set_option maxHeartbeats 1600000

inductive Sweep where
  | guess (j : Nat)
  | probe (l : Nat) (lo hi : Sweep)

def depth : Sweep → Nat
  | .guess _ => 0
  | .probe _ lo hi => 1+max (depth lo) (depth hi)

def sweep : Sweep → Nat → Nat
  | .guess m,_ => m
  | .probe l lo hi,j => if j<l then sweep lo j else sweep hi j

def guesses : Sweep → List Nat
  | .guess m => [m]
  | .probe _ lo hi => guesses lo ++ guesses hi

theorem sweep_out (t : Sweep) (j : Nat) : sweep t j ∈ guesses t := by
  induction t with
  | guess m => simp [sweep,guesses]
  | probe l lo hi hl hh =>
    by_cases ht : j<l <;> simp [sweep,guesses,ht,hl,hh]

theorem adaptive_cap (t : Sweep) (h : Nat) (ht : depth t ≤ h) :
    (guesses t).length ≤ 2^h := by
  induction h generalizing t with
  | zero =>
    cases t <;> simp [depth,guesses] at * <;> omega
  | succ h ih =>
    cases t with
    | guess _ => simp [guesses]; exact Nat.one_le_pow _ _ (by decide)
    | probe l lo hi =>
      unfold depth at ht
      have a := ih lo (by omega)
      have b := ih hi (by omega)
      simp only [guesses,List.length_append,Nat.pow_succ]
      omega

theorem adaptive_coverage (t : Sweep) (h : Nat) (ht : depth t ≤ h)
    (modes : List Nat) (hn : modes.Nodup) (he : ∀ j ∈ modes, sweep t j=j) :
    modes.length ≤ 2^h := by
  apply Nat.le_trans _ (adaptive_cap t h ht)
  apply List.Nodup.length_le_of_subset hn
  intro j hj
  simpa [he j hj] using sweep_out t j

def trace (ts : List Nat) (j : Nat) : List Bool := ts.map (fun k => decide (k≤j))

def order (ts : List Nat) (j : Nat) :=
  ts.countP (fun k => decide (k≤j))

theorem order_cap (ts : List Nat) (j : Nat) : order ts j ≤ ts.length := by
  induction ts with
  | nil => simp [order]
  | cons k ts ih =>
    by_cases h : k≤j <;> simp [order,h] at * <;> omega

theorem order_mono (ts : List Nat) (a b : Nat) (h : a≤b) :
    order ts a≤order ts b := by
  induction ts with
  | nil => simp [order]
  | cons k ts ih =>
    by_cases ha : k≤a
    · have hb : k≤b := by omega
      simpa [order,ha,hb] using Nat.add_le_add_right ih 1
    · by_cases hb : k≤b
      · simpa [order,ha,hb] using Nat.le_trans ih (Nat.le_succ _)
      · simpa [order,ha,hb] using ih

theorem order_is_trace (ts : List Nat) (a b : Nat) (h : a≤b)
    (he : order ts a=order ts b) : trace ts a=trace ts b := by
  induction ts with
  | nil => simp [trace]
  | cons k ts ih =>
    have ho := order_mono ts a b h
    by_cases ha : k≤a <;> by_cases hb : k≤b
    · have hx : order ts a = order ts b := by
        simp [order,ha,hb] at he ⊢; omega
      simp [trace,ha,hb,trace] at *
      exact ih hx
    · omega
    · simp [order,ha,hb] at he ho
      omega
    · have hx : order ts a = order ts b := by
        simpa [order,ha,hb] using he
      simp [trace,ha,hb,trace] at *
      exact ih hx

theorem order_key (ts : List Nat) (a b : Nat)
    (he : order ts a=order ts b) : trace ts a=trace ts b := by
  by_cases h : a≤b
  · exact order_is_trace ts a b h he
  · exact (order_is_trace ts b a (by omega) he.symm).symm

theorem map_distinct {I J : Type} (xs : List I) (f : I → J) (hn : xs.Nodup)
    (hr : ∀ i ∈ xs, ∀ j ∈ xs, f i=f j → i=j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at *
    refine ⟨?_,ih hn.2 (fun i hi j hj => hr i (by simp [hi]) j (by simp [hj]))⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    have eq := hr y (by simp [hy]) x (by simp) he
    rw [eq] at hy
    exact hn.1 hy

theorem static_coverage (ts : List Nat) (decoder : List Bool → Nat)
    (modes : List Nat) (hn : modes.Nodup)
    (he : ∀ j ∈ modes, decoder (trace ts j)=j) :
    modes.length≤ts.length+1 := by
  have hj := map_distinct modes (order ts) hn (by
    intro a ha b hb hh
    have g := congrArg decoder (order_key ts a b hh)
    rwa [he a ha,he b hb] at g)
  have hc : modes.map (order ts) ⊆ List.range (ts.length+1) := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    rw [List.mem_range]
    have := order_cap ts j
    omega
  have ht := List.Nodup.length_le_of_subset hj hc
  simpa using ht

end Steering
