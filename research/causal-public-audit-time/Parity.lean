import Stop
noncomputable section
namespace Transcript

def combine (a b : Bool) : World := fun q => if q then b else a
def delta (h o : World) (q : Bool) := dir (h q)*dir (o q)
def toggle (p : World) (q : Bool) : World := fun j => if j=q then !(p j) else p j
def moveAt (o p : World) (q : Bool) := if p q then !(o q) else o q
def board (h o p : World) : ℝ :=
  (if p false then delta h o false else 0) + (if p true then delta h o true else 0)
def initial : World := fun _ => false

def parity (p : World) : ℕ → Bool
  | 0 => p false != p true
  | n+1 => !(parity p n)

def terminal (h o : World) (odd : Bool) :=
  if odd then min (delta h o false) (delta h o true)
  else min 0 (delta h o false+delta h o true)

theorem parity_step (p : World) (q : Bool) (n : ℕ) :
    parity (toggle p q) n=parity p (n+1) := by
  induction n with
  | zero =>
    cases q <;> cases a : p false <;> cases b : p true <;> simp [parity,toggle,a,b]
  | succ n ih => rw [parity,ih,← parity]

theorem board_step (h o p : World) (q : Bool) :
    board h o (toggle p q) = board h o p + dir (h q)*dir (moveAt o p q) := by
  have neg (x : Bool) : dir (!x)= -dir x := by cases x <;> simp [dir]
  cases q <;> cases a : p false <;> cases b : p true <;>
    simp [board,delta,moveAt,toggle,a,b,neg]; ring

theorem terminal_floor (h o p : World) : terminal h o (parity p 0) ≤ board h o p := by
  cases a : p false <;> cases b : p true <;> simp [board,terminal,parity,a,b]

theorem board_start (h o : World) : board h o initial=0 := by simp [board,initial]

theorem four_floor (h : World) (odd : Bool) :
    (∑ a : Bool,∑ b : Bool,terminal h (combine a b) odd) = -2 := by
  cases odd <;> cases a : h false <;> cases b : h true <;>
    norm_num [Fintype.sum_bool,terminal,delta,combine,dir,a,b,min_def]

-- Only the unused coordinate's orientation is chosen after round one.
def delayed (q z : Bool) : World := fun j => if j=q then true else z

theorem two_floor (h : World) (q odd : Bool) :
    -2 ≤ terminal h (delayed q false) odd + terminal h (delayed q true) odd := by
  cases q <;> cases odd <;> cases a : h false <;> cases b : h true <;>
    norm_num [terminal,delta,delayed,dir,a,b,min_def]

theorem boot_board (h : World) (q z : Bool) :
    board h (delayed q z) (toggle initial q)=dir (h q) := by
  rw [board_step,board_start]
  simp [dir,moveAt,initial,delayed]

variable {Ω : Type} {n : ℕ} (w : Ω → ℝ) (s : Finset Ω)

def alternate (o : World) : (n : ℕ) → World → Plan Ω n
  | 0,_ => .done
  | n+1,p => .act (fun q _ => moveAt o p q)
      (fun q _ _ => alternate o n (toggle p q))

theorem fixed_bias (x : Bool) : bias w s (fun _ => x)=dir x*mass w s := by
  cases x <;> simp [bias,cut,mass,dir]

theorem alt_floor (p : 0 ≤ mass w s) (nw : ∀ i, 0 ≤ w i) (h o a : World) (A : Ask n) :
    (terminal h o (parity a n)-board h o a)*mass w s ≤ edge w h s (alternate o n a) A := by
  induction A generalizing s a with
  | done =>
    rw [alternate,edge]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (terminal_floor _ _ _)) p
  | @play m q d ih =>
    let f : Ω → Bool := fun _ => moveAt o a q
    have c (b : Bool) : 0 ≤ mass w (cut s f b) := Finset.sum_nonneg fun i _ => nw i
    have g (b z : Bool) := ih b z (cut s f b) (c b) (toggle a q)
    have t (b z : Bool) :
        (terminal h o (parity a (m+1))-(board h o a+dir (h q)*dir (moveAt o a q)))*
          mass w (cut s f b) ≤
          edge w h (cut s f b) (alternate o m (toggle a q)) (d b z) := by
      rw [← parity_step a q,← board_step]
      exact g b z
    have e := congrArg (fun x : ℝ =>
      (terminal h o (parity a (m+1))-(board h o a+dir (h q)*dir (moveAt o a q)))*x)
      (split_mass w s f)
    rw [alternate,edge,fixed_bias]
    simp only [Fintype.sum_bool]
    unfold f at t e
    linarith only [e,t true true,t true false,t false true,t false false]

theorem mixed_floor (nw : ∀ i, 0 ≤ w i) (h : World) (A : Bool → Bool → Ask n) :
    -2*mass w s ≤
      ∑ a : Bool,∑ b : Bool,edge w h s (alternate (combine a b) n initial) (A a b) := by
  have p : 0 ≤ mass w s := Finset.sum_nonneg fun i _ => nw i
  have t (a b : Bool) := alt_floor w s p nw h (combine a b) initial (A a b)
  have j := congrArg (fun x : ℝ => x*mass w s) (four_floor h (parity initial n))
  simp only [Fintype.sum_bool] at j ⊢
  simp only [board_start] at t
  linarith only [j,t true true,t true false,t false true,t false false]

def noTape (n : ℕ) : Plan Ω (n+1) :=
  .act (fun _ _ => true) (fun q _ z => alternate (delayed q z) n (toggle initial q))

theorem no_tape_upper (nw : ∀ i, 0 ≤ w i) (m : ℕ) : good w s (noTape m) (1/2) := by
  intro h A
  cases A with
  | play q d =>
    let f : Ω → Bool := fun _ => true
    have c (b : Bool) : 0 ≤ mass w (cut s f b) := Finset.sum_nonneg fun i _ => nw i
    have t (b z : Bool) := alt_floor w (cut s f b) (c b) nw h
      (delayed q z) (toggle initial q) (d b z)
    simp only [parity_step,boot_board] at t
    have u (b : Bool) := mul_le_mul_of_nonneg_right
      (two_floor h q (parity initial (m+1))) (c b)
    have e := congrArg (fun x : ℝ => dir (h q)*x) (split_mass w s f)
    have l := split_mass w s f
    rw [noTape,edge,fixed_bias]
    simp only [Fintype.sum_bool,dir,ite_true]
    unfold dir at t e
    unfold f at t e l u
    linarith only [e,l,u true,u false,t true true,t true false,t false true,t false false]

theorem no_tape_lower {i : Ω} (p : 0 < w i) (P : Plan Ω (n+1)) {D : ℝ}
    (b : good w {i} P D) : 1/2 ≤ D := by
  cases P with
  | act f k =>
    let A : Ask (n+1) := .play false (fun _ _ => halt n)
    have e : probe w {i} (.act f k) A = bias w {i} (f false) := by
      simp [A,probe_step,mix,probe_halt]
    have u := edge_top w {i} _ b (fun _ => true) A
    have v := edge_top w {i} _ b (fun q => !q) A
    have g := b (fun _ => true) A
    have h := b (fun q => !q) A
    have z : mass w {i}=w i := by simp [mass]
    rw [z] at u v g h
    unfold probe at e
    apply le_of_mul_le_mul_right _ p
    cases j : f false i <;> simp [bias,cut,mass,Finset.sum_filter,j] at e <;> linarith only [e,u,v,g,h]

def oneBit (n : ℕ) (f : Ω → Bool) : Plan Ω (n+1) :=
  .act (fun _ => f) (fun _ a z => alternate (combine a z) n initial)

theorem one_bit_upper (m : ℕ) (f : Ω → Bool) (nw : ∀ i, 0 ≤ w i) (b : bias w s f=0) :
    good w s (oneBit m f) (1/4) := by
  intro h A
  cases A with
  | play q d =>
    have c (a : Bool) : 0 ≤ mass w (cut s f a) := Finset.sum_nonneg fun i _ => nw i
    have t (a z : Bool) :
        terminal h (combine a z) (parity initial m)*(mass w s/2) ≤
        edge w h (cut s f a) (alternate (combine a z) m initial) (d a z) := by
      have v := alt_floor w (cut s f a) (c a) nw h (combine a z) initial (d a z)
      have r : mass w (cut s f a) = mass w s/2 := by linarith only [halves w s f b a]
      rw [board_start,sub_zero,r] at v
      exact v
    have j := congrArg (fun x : ℝ => x*mass w s) (four_floor h (parity initial m))
    rw [oneBit,edge,b]
    simp only [Fintype.sum_bool] at j ⊢
    linarith only [j,t true true,t true false,t false true,t false false]

end Transcript
end

#print axioms Transcript.parity_step
#print axioms Transcript.board_step
#print axioms Transcript.terminal_floor
#print axioms Transcript.board_start
#print axioms Transcript.four_floor
#print axioms Transcript.two_floor
#print axioms Transcript.boot_board
#print axioms Transcript.fixed_bias
#print axioms Transcript.alt_floor
#print axioms Transcript.mixed_floor
#print axioms Transcript.no_tape_upper
#print axioms Transcript.no_tape_lower
#print axioms Transcript.one_bit_upper
