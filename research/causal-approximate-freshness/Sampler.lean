import Parity
noncomputable section
namespace Transcript

-- Restricted witness machine: emit a newly drawn fair bit as the next action,
-- or permanently stop reading and alternate with the stored orientation.
-- Branches of draw are indexed by the emitted bit and the following public sign.
inductive Sampler : ℕ → Type
  | finish (n : ℕ) (o : World) : Sampler n
  | draw {n : ℕ} (k : Bool → Bool → Sampler n) : Sampler (n+1)

def mean4 (u : Bool → Bool → ℝ) :=
  (u true true + u true false + (u false true + u false false))/4

def drawCost : {n : ℕ} → Sampler n → Ask n → ℝ
  | _,.finish _ _,_ => 0
  | _+1,.draw k,.play _ d => 1+mean4 fun a z => drawCost (k a z) (d a z)

-- The newly drawn action has signed mean zero for any announced question.
def coinEdge (h : World) : {n : ℕ} → Sampler n → Ask n → ℝ
  | _,.finish t o,d => edge (fun _ : Unit => 1) h {()} (alternate o t initial) d
  | _+1,.draw k,.play _ d => mean4 fun a z => coinEdge h (k a z) (d a z)

def full : (n : ℕ) → Sampler n
  | 0 => .finish 0 initial
  | n+1 => .draw (fun _ _ => full n)

def bucket (m L : ℕ) (b : Bool) := if b then min L (2^m) else L-2^m
def frac (m L : ℕ) : ℝ := L / (2:ℝ)^m

theorem bucket_le (m L : ℕ) (v : L ≤ 2^(m+1)) (a : Bool) : bucket m L a ≤ 2^m := by
  rw [pow_succ] at v
  cases a <;> simp [bucket]; omega

theorem frac_add (m L : ℕ) :
    frac (m+1) L = (frac m (bucket m L true)+frac m (bucket m L false))/2 := by
  have v : L = bucket m L true+bucket m L false := by simp [bucket];omega
  unfold frac
  rw [pow_succ,← add_div,← Nat.cast_add,← v]
  field_simp

theorem full_cost {n : ℕ} (A : Ask n) : drawCost (full n) A=n := by
  induction A with
  | done => simp [full,drawCost]
  | play q d ih => simp only [full,drawCost,mean4,ih,Nat.cast_succ];ring

theorem full_score {n : ℕ} (h : World) (A : Ask n) : coinEdge h (full n) A=0 := by
  induction A with
  | done => simp [full,coinEdge,alternate,edge]
  | play q d ih => simp [full,coinEdge,mean4,ih]

theorem finish_score {n : ℕ} (h o : World) (A : Ask n) :
    terminal h o (parity initial n) ≤ coinEdge h (.finish n o) A := by
  have e := alt_floor (fun _ : Unit => (1:ℝ)) {()} (by simp [mass]) (by simp) h o initial A
  simpa [board_start,coinEdge,mass] using e

-- Of the 2^m prefixes, L of them spend no further bits. Others spend t more.
def sampleTail (t : ℕ) (o : World) : (m : ℕ) → ℕ → Sampler (t+m)
  | 0,L => if L=0 then full t else .finish t o
  | m+1,L => .draw fun a _ => sampleTail t o m (bucket m L a)

theorem split_cost (t m L : ℕ) (k : Bool → Bool → Sampler (t+m))
    (v : ∀ a z (A : Ask (t+m)),
      drawCost (k a z) A = (t:ℝ)+m-t*frac m (bucket m L a))
    (A : Ask (t+(m+1))) : drawCost (.draw k) A = (t:ℝ)+(m+1)-t*frac (m+1) L := by
  cases A with
  | play q d => simp only [drawCost,mean4,v,frac_add];ring

theorem split_score (t m L : ℕ) (k : Bool → Bool → Sampler (t+m)) (h : World)
    (u : Bool → ℝ)
    (v : ∀ a z (A : Ask (t+m)),
      u z*frac m (bucket m L a) ≤ coinEdge h (k a z) A)
    (A : Ask (t+(m+1))) :
    (u true + u false)/2 * frac (m+1) L ≤ coinEdge h (.draw k) A := by
  cases A with
  | play q d =>
    rw [coinEdge,frac_add]
    unfold mean4
    linarith only [v true true (d true true),v true false (d true false),
      v false true (d false true),v false false (d false false)]

theorem sample_cost (t m L : ℕ) (v : L ≤ 2^m) (o : World) (A : Ask (t+m)) :
    drawCost (sampleTail t o m L) A=(t:ℝ)+m-t*frac m L := by
  induction m generalizing L with
  | zero =>
    have h : L=0 ∨ L=1 := by simp at v;omega
    rcases h with rfl|rfl <;> simp [sampleTail,drawCost,full_cost,frac]
  | succ m ih =>
    rw [sampleTail,Nat.cast_succ]
    exact split_cost t m L _ (fun a _ B => ih _ (bucket_le m L v a) B) A

theorem sample_score (t m L : ℕ) (v : L ≤ 2^m) (o h : World) (A : Ask (t+m)) :
    terminal h o (parity initial t)*frac m L ≤ coinEdge h (sampleTail t o m L) A := by
  induction m generalizing L with
  | zero =>
    have a : L=0 ∨ L=1 := by simp at v;omega
    rcases a with rfl|rfl
    · simp [sampleTail,frac,full_score]
    simpa [sampleTail,frac] using finish_score h o A
  | succ m ih =>
    rw [sampleTail]
    have u := split_score t m L (fun a _ => sampleTail t o m (bucket m L a))
      h (fun _ => terminal h o (parity initial t))
      (fun a _ B => ih _ (bucket_le m L v a) B) A
    linarith only [u]

def second (t m L : ℕ) (z : Bool) : Sampler (t+(m+1)) :=
  .draw fun a y => sampleTail t (combine z y) m (bucket m L a)

def gate (t m L : ℕ) : Sampler (t+(m+2)) :=
  .draw fun a z => second t m (bucket (m+1) L a) z

theorem second_cost (t m L : ℕ) (v : L ≤ 2^(m+1)) (z : Bool) (A : Ask (t+(m+1))) :
    drawCost (second t m L z) A=(t:ℝ)+((m+1:ℕ):ℝ)-t*frac (m+1) L := by
  rw [second,Nat.cast_succ]
  exact split_cost t m L _ (fun a y B => sample_cost t m _ (bucket_le m L v a) (combine z y) B) A

theorem gate_cost (t m L : ℕ) (v : L ≤ 2^(m+2)) (A : Ask (t+(m+2))) :
    drawCost (gate t m L) A=(t:ℝ)+((m+2:ℕ):ℝ)-t*frac (m+2) L := by
  rw [gate,Nat.cast_succ]
  exact split_cost t (m+1) L _
    (fun a z B => second_cost t m _ (bucket_le (m+1) L v a) z B) A

theorem second_score (t m L : ℕ) (v : L ≤ 2^(m+1)) (z : Bool) (h : World)
    (A : Ask (t+(m+1))) :
    (terminal h (combine z true) (parity initial t)+
      terminal h (combine z false) (parity initial t))/2*frac (m+1) L ≤
        coinEdge h (second t m L z) A := by
  rw [second]
  exact split_score t m L _ h (fun y => terminal h (combine z y) (parity initial t))
    (fun a y B => sample_score t m _ (bucket_le m L v a) (combine z y) h B) A

theorem gate_score (t m L : ℕ) (v : L ≤ 2^(m+2)) (h : World) (A : Ask (t+(m+2))) :
    -2*(frac (m+2) L/4) ≤ coinEdge h (gate t m L) A := by
  rw [gate]
  have z := split_score t (m+1) L (fun a y => second t m (bucket (m+1) L a) y)
    h (fun y => (terminal h (combine y true) (parity initial t)+
      terminal h (combine y false) (parity initial t))/2)
    (fun a y B => second_score t m _ (bucket_le (m+1) L v a) y h B) A
  have c := congrArg (fun x : ℝ => x*frac (m+2) L) (four_floor h (parity initial t))
  simp only [Fintype.sum_bool] at c
  linarith only [z,c]

end Transcript
end

#print axioms Transcript.bucket_le
#print axioms Transcript.frac_add
#print axioms Transcript.full_cost
#print axioms Transcript.full_score
#print axioms Transcript.finish_score
#print axioms Transcript.split_cost
#print axioms Transcript.split_score
#print axioms Transcript.sample_cost
#print axioms Transcript.sample_score
#print axioms Transcript.second_cost
#print axioms Transcript.gate_cost
#print axioms Transcript.second_score
#print axioms Transcript.gate_score
