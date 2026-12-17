import Swap
namespace Bridge
open Rolling

variable {P : Machine} {s d L b : Nat}

def Bounded (d L : Nat) (P : Machine) := ∀ w, Legal d w → state P w<2^L

def emit (P : Machine) (s L t : Nat) (p : Reg b) (a : Nat) :=
  put s L t p (request P L t (slot s L p) a)

theorem emit_ok (p : 0<L) (c : width s L≤b) (cap : d≤2^s)
    (P : Machine) (t : Nat) (z : Reg b) {a : Nat} (h : a<d) :
    emit P s L t z a≤b ∧
    slot s L (flip z (emit P s L t z a)) t=request P L t (slot s L z) a ∧
    ∀ j, j<t → t<j+2*L →
      slot s L (flip z (emit P s L t z a)) j=slot s L z j :=
  put_correct p c _ _ (pair_bound cap h _)

theorem valid (p : 0<L) (c : width s L≤b) (cap : d≤2^s)
    (bound : Bounded d L P) {w : Word} (h : Legal d w) :
    Good P L w.length (slot s L (run (emit P s L (b:=b)) w)) (state P w) := by
  induction w with
  | nil => exact boot P (bound [] trivial) _
  | cons a w ih =>
    obtain ⟨_,eq,same⟩ := emit_ok p c cap P w.length (run (emit P s L (b:=b)) w) h.2
    exact good_step p (ih h.1) eq same (bound (a::w) h)

theorem constant (bound : Bounded d 0 P) (b : Nat) : Realize d (state P) b := by
  refine ⟨fun _ _ _ => 0,fun _ _ => 0,fun _ _ _ _ => Nat.zero_le _,?_⟩
  intro w h
  have t := bound w h
  rw [Nat.pow_zero] at t
  exact Nat.eq_zero_of_le_zero (by omega : state P w≤0) |>.symm

/-- No recoding assumption on the transition graph; works for any
time-dependent update function bounded on the legal histories. -/
theorem compiler (cap : d≤2^s) (bound : Bounded d L P) (c : width s L≤b) :
    Realize d (state P) b := by
  by_cases e : L=0
  · subst L; exact constant bound _
  have p : 0<L := by omega
  exact ⟨emit P s L,fun t z => answer P L t (slot s L z),
    fun w a _ h => (emit_ok p c cap P w.length (run (emit P s L (b:=b)) w) h).1,
    fun _ h => (valid p c cap bound h).correct⟩

/-- Number of step calls in the straightforward pure replay routine.
No replay of fictitious zero symbols is needed at initialization. -/
def originCalls (L j : Nat) := if j=0 then 0 else L
def decodeCalls (L t : Nat) := originCalls L (base L t) + t%L

theorem replay_budget (p : 0<L) (t : Nat) :
    originCalls L (base L t) ≤ L ∧ decodeCalls L t < 2*L ∧
    originCalls L (base L t) + decodeCalls L (t+1) < 3*L := by
  have m := Nat.mod_lt t p
  have n := Nat.mod_lt (t+1) p
  unfold decodeCalls originCalls
  grind

end Bridge

#print axioms Bridge.emit_ok
#print axioms Bridge.valid
#print axioms Bridge.constant
#print axioms Bridge.compiler
#print axioms Bridge.replay_budget
