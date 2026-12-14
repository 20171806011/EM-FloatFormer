import Ports
namespace SerialPulse

def win {X : Type} (step : X → Bool → X) (target : X → Bool) : Nat → X → Bool
  | 0,w => target w
  | fuel+1,w =>
    target w || (win step target fuel (step w false) && win step target fuel (step w true))

theorem avoid_two_fails {X : Type} (step : X → Bool → X) (target : X → Bool)
    (a : X) (e f : Bool) (ha : target a = false)
    (hb : target (step a e) = false)
    (hc : target (step (step a e) f) = false) :
    win step target 2 a = false := by
  cases e <;> cases f <;> simp [win,ha,hb,hc]

theorem loop_requires_target {X : Type} (step : X → Bool → X) (target : X → Bool)
    (a : X) (e : Bool) (hloop : step a e = a)
    (hg : win step target 2 a = true) : target a = true := by
  cases ha : target a
  · have hb : target (step a e) = false := by simpa only [hloop]
    have hc : target (step (step a e) e) = false := by simpa only [hloop]
    rw [avoid_two_fails step target a e e ha hb hc] at hg
    contradiction
  · rfl

theorem two_cycle_hit {X : Type} (step : X → Bool → X) (target : X → Bool)
    (a b : X) (e f : Bool) (hab : step a e = b) (hba : step b f = a)
    (hg : win step target 2 a = true) :
    target a = true ∨ target b = true := by
  cases ha : target a
  · cases hb : target b
    · have hb' : target (step a e) = false := by simpa only [hab]
      have hc' : target (step (step a e) f) = false := by simpa only [hab,hba]
      rw [avoid_two_fails step target a e f ha hb' hc'] at hg
      contradiction
    · simp
  · simp

def hit (a : Bool) : Nat := if a then 1 else 0

theorem one_of_two_charged (a b : Bool) (h : a=true ∨ b=true) :
    1 ≤ hit a + hit b := by
  cases a <;> cases b <;> simp_all [hit]

theorem four_cycle_two_hits (a b c d : Bool)
    (h₁ : (a || b || c) = true) (h₂ : (b || c || d) = true)
    (h₃ : (c || d || a) = true) (h₄ : (d || a || b) = true) :
    2 ≤ hit a + hit b + hit c + hit d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [hit]

theorem three_path_hit {X : Type} (step : X → Bool → X) (target : X → Bool)
    (a b c : X) (e f : Bool) (hab : step a e = b) (hbc : step b f = c)
    (hg : win step target 2 a = true) :
    (target a || target b || target c) = true := by
  cases ha : target a <;> cases hb : target b <;> cases hc : target c <;> simp_all
  have hb' : target (step a e) = false := by simpa only [hab]
  have hc' : target (step (step a e) f) = false := by simpa only [hab,hbc]
  rw [avoid_two_fails step target a e f ha hb' hc'] at hg
  contradiction

def stepWord (m : Nat) (v : Nat) (e : Bool) : Nat := (2*v+hit e) % (2^m)

def covered (T : Nat → Bool) (m : Nat) := (List.range (2^m)).countP T

theorem three_bit_terminal_lower (T : Nat → Bool)
    (h : ∀ v < 8, win (stepWord 3) T 2 v = true) :
    5 ≤ covered T 3 := by
  have h0 := loop_requires_target (stepWord 3) T 0 false (by decide) (h 0 (by decide))
  have h7 := loop_requires_target (stepWord 3) T 7 true (by decide) (h 7 (by decide))
  have h25 := two_cycle_hit (stepWord 3) T 2 5 true false
      (by decide) (by decide) (h 2 (by decide))
  have h25' := one_of_two_charged _ _ h25
  have h136 := three_path_hit (stepWord 3) T 1 3 6 true false
      (by decide) (by decide) (h 1 (by decide))
  have h364 := three_path_hit (stepWord 3) T 3 6 4 false false
      (by decide) (by decide) (h 3 (by decide))
  have h641 := three_path_hit (stepWord 3) T 6 4 1 false true
      (by decide) (by decide) (h 6 (by decide))
  have h413 := three_path_hit (stepWord 3) T 4 1 3 true true
      (by decide) (by decide) (h 4 (by decide))
  have h1364 := four_cycle_two_hits _ _ _ _ h136 h364 h641 h413
  change 5 ≤ [0,1,2,3,4,5,6,7].countP T
  simp only [List.countP_cons, List.countP_nil]
  unfold hit at h25' h1364
  rw [h0,h7]
  simp <;> omega

theorem three_bit_one_credit_ge_six (K c : Nat)
    (ha : 4+c ≤ K) (hb : 8 ≤ K+2*c) : 6 ≤ K := by
  have h := one_credit_cut_lower 4 c K ha hb
  omega

inductive Door where
  | skip (next : Nat)
  | pulse (k0 k1 : Nat)

structure Row where
  word : Nat
  spent : Nat
  label : Nat
  deriving DecidableEq

def pass (m : Nat) (action : Nat → Door) (x : Row) : List Row :=
  match action x.label with
  | .skip k => [⟨x.word,x.spent,k⟩]
  | .pulse k j => [⟨stepWord m x.word false,x.spent+1,k⟩,
                   ⟨stepWord m x.word true,x.spent+1,j⟩]

def start (m : Nat) (f : Nat → Nat) : List Row :=
  (List.range (2^m)).map (fun w => ⟨w,0,f w⟩)

def labels (r : List Row) : Nat := (r.map Row.label).eraseDups.length

def hasBudget (r : List Row) (B : Nat) : Bool := r.all (fun x => x.spent ≤ B)

def correctEnd (r : List Row) : Bool := r.all (fun x => x.word = x.label)

def initial3 (w : Nat) : Nat :=
  if w%2=0 then 0 else if w%4=1 then 1 else if w=3 then 2 else 3

def first3 (k : Nat) : Door :=
  if k=0 then .pulse 0 1 else .skip k

def second3 (k : Nat) : Door :=
  if k=0 then .pulse 0 1 else if k=1 then .pulse 2 3
  else if k=2 then .skip 3 else .skip 7

def middle3 := (start 3 initial3).flatMap (pass 3 first3)
def final3 := middle3.flatMap (pass 3 second3)

theorem three_bit_width_table :
    labels (start 3 initial3) = 4 ∧ labels middle3 = 4 ∧ labels final3 = 5 := by decide

theorem three_bit_no_branch_channel :
    hasBudget final3 2 = true ∧ correctEnd final3 = true := by decide

theorem three_bit_spend_reset_falsifies :
    hasBudget final3 1 = false := by decide

theorem mixed_spent_at_one_label :
    (⟨1,0,1⟩ : Row) ∈ middle3 ∧ (⟨1,1,1⟩ : Row) ∈ middle3 := by decide

def initial2 (w : Nat) := w%2

def first2 (k : Nat) : Door :=
  if k=0 then .skip 0 else .pulse 0 1

def second2 (k : Nat) : Door :=
  if k=0 then .pulse 0 1 else .skip 3

def middle2 := (start 2 initial2).flatMap (pass 2 first2)
def final2 := middle2.flatMap (pass 2 second2)

theorem two_bit_asymmetric_shared_budget :
    labels (start 2 initial2) = 2 ∧ labels middle2 = 2 ∧ labels final2 = 3 ∧
    hasBudget final2 2 = true ∧ correctEnd final2 = true ∧ hasBudget final2 1 = false :=
  by decide

end SerialPulse
