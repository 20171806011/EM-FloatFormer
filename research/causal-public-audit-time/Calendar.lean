import Compose
import Opportunity
noncomputable section
namespace Transcript

-- The fixed-cut index is the number of stages left after the audit.
-- none permits any predictable choice. Last-stage audit is compulsory.
def well : Option ℕ → ℕ → Prop
  | none,n => 0<n
  | some i,n => i<n

def select : Option ℕ → ℕ → Bool → Bool
  | none,n,x => x || decide (n=0)
  | some i,n,_ => decide (n=i)

theorem go_valid {j : Option ℕ} {n : ℕ} {b : Bool} (e : well j (n+1))
    (z : ¬select j n b=true) : well j n := by
  cases j <;> simp [select,well] at * <;> omega

theorem now_valid {j : Option ℕ} {n : ℕ} {b : Bool} (z : select j n b=true) :
    j=none ∨ j=some n := by
  cases j <;> simp [select] at *; omega

def fairMean (f : Bool → Bool → ℝ) := mix f/2

theorem fair_high {f : Bool → Bool → ℝ} {c : ℝ} (e : ∀ a z, f a z ≤ c) :
    fairMean f ≤ c := by
  unfold fairMean mix
  linarith only [e true true,e true false,e false true,e false false]

def strike (h o : World) := max (-delta h o false) (-delta h o true)
def value (h o : World) (x : Bool) := if x then strike h o else 0

theorem strike_take (h o : World) (q : Bool) : -delta h o q ≤ strike h o := by
  cases q
  · exact le_max_left _ _
  exact le_max_right _ _

theorem strike_four (h : World) : four (strike h)=2 ∧
    four (fun o => max (strike h o) 0)=3 := by
  cases x : h false <;> cases y : h true <;>
    norm_num [four,strike,dir,delta,combine,x,y,max_def]

def visible (h o : World) (M : ℕ → Bool) (j : Option ℕ) :
    {n : ℕ} → Watch n → ℝ
  | 0,.done => 0
  | n+1,.play q b d =>
    if select j n b then (if M n then -delta h o q else 0)
    else if M n then (visible h o M j (d (o q) true)+visible h o M j (d (o q) false))/2
    else fairMean (fun a z => visible h o M j (d a z))

variable {n : ℕ} (h o : World) (M : ℕ → Bool) (j : Option ℕ)

theorem visible_cap (A : Watch n) (e : well j n) (v : ℝ)
    (u : ∀ i<n, j=none ∨ j=some i → value h o (M i) ≤ v) :
    visible h o M j A ≤ v := by
  induction A with
  | done => cases j <;> simp [well] at e
  | @play m q b d ih =>
    rw [visible]
    split
    next z =>
      have a := u m (by omega) (now_valid z)
      apply le_trans _ a
      unfold value
      split
      · exact strike_take h o q
      exact le_rfl
    next z =>
      have t (a x : Bool) := ih a x (go_valid e z) (fun i hi => u i (by omega))
      split
      · linarith only [t (o q) true,t (o q) false]
      exact fair_high t

theorem known_any (A : World → Watch n) (p : 0<n) :
    four (fun v => visible h v M none (A v)) ≤ 3 := by
  apply le_trans _ (strike_four h).2.le
  apply four_mono
  intro v
  apply visible_cap h v M none (A v) p
  intro i _ _
  cases M i
  · exact le_max_right _ _
  exact le_max_left _ _

theorem known_cut (A : World → Watch n) {i : ℕ} (p : i<n) :
    four (fun v => visible h v M (some i) (A v)) ≤ if M i then 2 else 0 := by
  have t (v : World) : visible h v M (some i) (A v) ≤ value h v (M i) := by
    apply visible_cap h v M (some i) (A v) p
    intro x _ g
    have b : i=x := by simpa using g
    rw [b]
  apply (four_mono t).trans
  cases M i
  · simp [four,value]
  exact (strike_four h).1.le

-- One more fair stage before a sealed all-deterministic suffix.
-- The final fair action and its raw sign determine the two orientations.
def sealedWatch (h : World) (j : Option ℕ) (k : ℕ) :
    (r : ℕ) → Watch (k+r+1) → ℝ
  | 0,.play _ b d =>
    if select j k b then 0 else
      fairMean (fun a z => visible h (combine a z) (fun _ => true) j (d a z))
  | r+1,.play _ b d =>
    if select j (k+r+1) b then 0 else
      fairMean (fun a z => sealedWatch h j k r (d a z))

def sealedCap (k : ℕ) : Option ℕ → ℝ
  | none => 1/2
  | some i => if i<k then 1/2 else 0

theorem sealed_bound (k r : ℕ) (A : Watch (k+r+1)) (e : well j (k+r+1)) :
    sealedWatch h j k r A ≤ sealedCap k j := by
  have b : 0 ≤ sealedCap k j := by
    cases j <;> simp only [sealedCap]
    · norm_num
    split <;> norm_num
  induction r with
  | zero =>
    cases A with
    | play q take d =>
      rw [sealedWatch]
      split
      · exact b
      next z =>
        have y := go_valid e z
        have x : sealedCap k j=1/2 := by
          cases j
          · rfl
          simp [sealedCap,show _ < k from y]
        rw [x]
        have g (a z : Bool) :
            visible h (combine a z) (fun _ => true) j (d a z) ≤ strike h (combine a z) :=
          visible_cap _ _ _ _ _ y _ (fun _ _ _ => le_rfl)
        have t := (strike_four h).1
        unfold fairMean mix
        unfold four at t
        linarith only [g true true,g true false,g false true,g false false,t]
  | succ r ih =>
    cases A with
    | play q take d =>
      rw [sealedWatch]
      split
      · exact b
      next z => exact fair_high fun a x => ih (d a x) (go_valid e z)

end Transcript
end

#print axioms Transcript.go_valid
#print axioms Transcript.now_valid
#print axioms Transcript.fair_high
#print axioms Transcript.strike_take
#print axioms Transcript.strike_four
#print axioms Transcript.visible_cap
#print axioms Transcript.known_any
#print axioms Transcript.known_cut
#print axioms Transcript.sealed_bound
