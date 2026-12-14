import Std
/- Finite first-crossing extraction: safe continuous reports imply
   a discrete schedule even without monotone intermediate behavior. -/
namespace RobustRevision
set_option maxHeartbeats 1900000

def firstHit (hit : Nat → Bool) : Nat → Option Nat
  | 0 => if hit 0 then some 0 else none
  | t+1 => match firstHit hit t with
    | some s => some s
    | none => if hit (t+1) then some (t+1) else none

def First (hit : Nat → Bool) (T s : Nat) : Prop :=
  s≤T ∧ hit s=true ∧ ∀ j, j<s → hit j=false

theorem first_spec (hit : Nat → Bool) (T : Nat) :
    (firstHit hit T=none → ∀ j, j≤T → hit j=false) ∧
    (∀ s, firstHit hit T=some s → First hit T s) := by
  induction T with
  | zero =>
    by_cases h : hit 0=true
    · simp [firstHit,h,First]
    · have he : hit 0=false := by cases hh : hit 0 <;> simp_all
      constructor
      · intro _ j hj
        have eq : j=0 := by omega
        simpa [eq] using he
      · simp [firstHit,he]
  | succ T ih =>
    cases hh : firstHit hit T with
    | none =>
      have hx := ih.1 hh
      by_cases ht : hit (T+1)=true
      · constructor
        · simp [firstHit,hh,ht]
        · intro s hs
          simp [firstHit,hh,ht] at hs
          subst s
          exact ⟨by omega,ht,fun j hj => hx j (by omega)⟩
      · have hb : hit (T+1)=false := by cases hz : hit (T+1) <;> simp_all
        constructor
        · intro _ j hj
          by_cases h : j=T+1
          · simpa [h] using hb
          · exact hx j (by omega)
        · simp [firstHit,hh,hb]
    | some a =>
      have ha := ih.2 _ hh
      constructor
      · simp [firstHit,hh]
      · intro s hs
        simp [firstHit,hh] at hs
        subst s
        exact ⟨by have := ha.1;omega,ha.2⟩

theorem exists_first (hit : Nat → Bool) (T : Nat) (h : hit T=true) :
    ∃ s, First hit T s := by
  cases hh : firstHit hit T with
  | none =>
    have hn := (first_spec hit T).1 hh T (by omega)
    simp [h] at hn
  | some s => exact ⟨s,(first_spec hit T).2 _ hh⟩

variable {V : Type}

def Cut (x : Nat → V → Rat) (c : Rat) (v : V) : Nat → Bool :=
  fun t => decide (c ≤ x t v)

theorem precedes (x : Nat → V → Rat) (c : Rat) (a b : V) (T A B : Nat)
    (ha : First (Cut x c a) T A) (hb : First (Cut x c b) T B)
    (h : ∀ t, x t a≤x t b) : B≤A := by
  by_cases hh : B≤A
  · exact hh
  have h1 : c≤x A a := of_decide_eq_true ha.2.1
  have h2 : c≤x A b := Rat.le_trans h1 (h _)
  have hn := hb.2.2 A (by omega)
  have hc : Cut x c b A=true := decide_eq_true h2
  rw [hc] at hn
  contradiction

inductive Walk (edge : V → V → Prop) : V → V → Prop
  | stay (v : V) : Walk edge v v
  | go {a b c : V} : edge a b → Walk edge b c → Walk edge a c

theorem walk_order (ed : V → V → Prop) (phase : V → Nat)
    (he : ∀ a b, ed a b → phase b≤phase a) {a b : V} (h : Walk ed a b) :
    phase b≤phase a := by
  induction h with
  | stay _ => omega
  | go h _ ih =>
    have hh := he _ _ h
    omega

theorem same_component (ed : V → V → Prop) (phase : V → Nat)
    (he : ∀ a b, ed a b → phase b≤phase a) {a b : V}
    (h : Walk ed a b) (g : Walk ed b a) : phase b=phase a := by
  have h1 := walk_order ed phase he h
  have h2 := walk_order ed phase he g
  omega

theorem first_write (x : Nat → V → Rat) (c : Rat) (v : V) (T s : Nat)
    (h0 : x 0 v<c) (hf : First (Cut x c v) T s) (W : Nat → List V)
    (hw : ∀ t v, v∉W (t+1) → x (t+1) v=x t v) :
    v ∈ W s := by
  have hs : 0<s := by
    by_cases he : s=0
    · subst s
      have a : c≤x 0 v := of_decide_eq_true hf.2.1
      grind
    · omega
  by_cases h : v∈W s
  · exact h
  have he : s-1+1=s := by omega
  have hu := hw (s-1) v (by simpa [he] using h)
  rw [he] at hu
  have hh : c≤x s v := of_decide_eq_true hf.2.1
  have ht := hf.2.2 (s-1) (by omega)
  rw [hu] at hh
  have hg : Cut x c v (s-1)=true := decide_eq_true hh
  rw [hg] at ht
  contradiction

theorem batch_peak (members W : List V) (hn : members.Nodup)
    (hw : ∀ v ∈ members, v∈W) : members.length≤W.length :=
  List.Nodup.length_le_of_subset hn hw

def emit (lo hi : Rat) (phase : V → Nat) (t : Nat) (v : V) :=
  if phase v≤t then hi else lo

theorem monotone_emit (lo hi : Rat) (hab : lo≤hi)
    (phase : V → Nat) (a b : V) (h : phase b≤phase a) (t : Nat) :
    emit lo hi phase t a≤emit lo hi phase t b := by
  by_cases ha : phase a≤t
  · have hb : phase b≤t := by omega
    simp [emit,ha,hb]
  · by_cases hb : phase b≤t
    · simpa [emit,ha,hb] using hab
    · simp [emit,ha,hb]

theorem emit_once (lo hi : Rat) (phase : V → Nat) (t : Nat) (v : V)
    (ht : phase v≠t+1) : emit lo hi phase (t+1) v=emit lo hi phase t v := by
  by_cases h : phase v≤t
  · have h' : phase v≤t+1 := by omega
    simp [emit,h,h']
  · have h' : ¬phase v≤t+1 := by omega
    simp [emit,h,h']

end RobustRevision
