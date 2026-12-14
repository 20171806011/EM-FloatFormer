import Cover

/-! Explicit finite-horizon bridge from an online transition tape to
the repeated-word tests, and from the cover to both online endpoints. -/
noncomputable section
namespace Twin
namespace Coins
open _root_.Twin.Ring
variable {M K L : Type} {n b m t : ℕ} {q e : ℝ}

structure Tape (M K L : Type) where
  init : M
  write : ℕ → M → Option Unit → M
  send : ℕ → M → Bool → K
  act : ℕ → K → Cmd
  save : ℕ → K → Bool → L
  read : ℕ → L → Bool → Bool

def Tape.run (T : Tape M K L) : Word → M
  | [] => T.init
  | a :: w => T.write w.length (T.run w) a

def Tape.execute (T : Tape M K L) (t : ℕ) (m : M) : Word → M
  | [] => m
  | a :: w => T.write (w.length+t) (T.execute t m w) a

def Tape.finish (T : Tape M K L) (t : ℕ) (m : M) : Row where
  cmd z := T.act t (T.send t m z)
  out z y a := T.read t (T.save t (T.send t m z) y) a

def Tape.row (T : Tape M K L) (w : Word) := T.finish w.length (T.run w)

theorem causal (T : Tape M K L) (w u : Word) :
    T.run (u ++ w) = T.execute w.length (T.run w) u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,Tape.run,Tape.execute,List.length_append,ih]

theorem length_laps (w : Block n) (k : ℕ) : (cycles w k []).length = k*(n+1) := by
  induction k with
  | zero => simp [cycles]
  | succ k ih =>
    rw [cycles,List.length_append,word_length,ih,Nat.add_mul,one_mul,Nat.add_comm]

def Tape.residual (T : Tape M K L) (n k : ℕ) (m : M) (i : Fin (n+1)) :=
  T.finish ((ext i).length + k*(n+1)) (T.execute (k*(n+1)) m (ext i))

theorem same_residual (T : Tape M K L) (v : Block n) (k : ℕ) (i : Fin (n+1)) :
    T.row (ext i ++ cycles v k []) = T.residual n k (T.run (cycles v k [])) i := by
  rw [Tape.row,causal,List.length_append,length_laps]
  rfl

def finite_tests (n : ℕ) (q e : ℝ) (M K L : Type) : Prop :=
  ∀ t : ℕ, ∃ (r : ℕ) (p : Fin r → ℝ) (D : Fin r → Tape M K L),
    (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧ ∀ (w : Word), w.length ≤ t →
      (∑ s, p s * excess (signal false n q w) ((D s).row w) true) ≤ e

theorem residual_ok (h : finite_tests n q e M K L) :
    laps_ok n q e M := by
  intro k
  obtain ⟨r,p,D,hp,ht,he⟩ := h (n + k*(n+1))
  refine ⟨r,p,fun s v => (D s).run (cycles v k []),fun s => (D s).residual n k,
    hp,ht,?_⟩
  intro v i
  simp only [←same_residual]
  apply he
  rw [List.length_append,length_laps]
  simp [ext]

theorem residual_three [Fintype K] (hk : Fintype.card K < 4)
    (h : finite_tests n q e M K L) : laps_three n q e M := by
  intro k
  obtain ⟨r,p,D,hp,ht,he⟩ := h (n + k*(n+1))
  refine ⟨r,p,fun s v => (D s).run (cycles v k []),fun s => (D s).residual n k,
    hp,ht,?_,?_⟩
  · intro s
    apply missing hk _ (fun i => (D s).act ((ext i).length + k*(n+1)))
    intro i m z
    exact ⟨(D s).send _ ((D s).execute _ m (ext i)) z,rfl⟩
  intro v i
  simp only [←same_residual]
  apply he
  rw [List.length_append,length_laps]
  simp [ext]

theorem two_rates [Fintype M] [Fintype K] (hq : 0 < q) (hu : q ≤ 1)
    (p a : ℝ) (h : finite_tests n q (scale*q*p) M K L) :
    (2:ℝ)^(n+1)*(a-(n+1:ℝ)*p) ≤ (Fintype.card M : ℝ)*vol n a ∧
    (Fintype.card K < 4 →
      (2:ℝ)^(n+1)*(a-(n+1:ℝ)*(2*p-1/2)) ≤ (Fintype.card M : ℝ)*vol n a) :=
  ⟨distortion_form hq hu p (residual_ok h) a,
    fun hk => trio_bound hq hu p (residual_three hk h) a⟩

theorem two_devices (r p : ℝ) (hp : 0 ≤ p) (hr : r ≤ (b+1:ℝ)*p)
    (h : (2:ℝ)^(b+1)*outside b r ^ m < ((2:ℝ)^(b+1))^m)
    (hq : 0 ≤ q) (ht : n < t*(b+1)) (hn : b ≤ n) :
    ∃ C : Code (b+1) (Wheel b) (Fin m),
      (∀ (w : Word) (ask : Bool),
        (∑ s, uniform s * excess (signal false n q w)
          ((device C (by omega) ht s).row w) ask) ≤ scale*q*p) ∧
      (∀ (w : Word) (ask : Bool),
        (∑ s, uniform s * fair (signal false n q w)
          (fun toss => (device3 C (by omega) ht s toss).row w) ask) ≤ scale*q*(1/4+p/2)) := by
  obtain ⟨C,hC⟩ := static r p hr h
  exact ⟨C,online C (by omega) ht (by omega) hq hp uniform hC,
    online3 C (by omega) ht (by omega) hq hp uniform uniform_sum hC⟩

/- If the preview is fed back into the transducer under the same
fixed tape, there is only one word with no preview mismatch. -/
def predict (announce : M → Bool) (feed : M → Bool → M) : ℕ → M → List Bool
  | 0, _ => []
  | k+1, m => announce m :: predict announce feed k (feed m (announce m))

def follows (announce : M → Bool) (feed : M → Bool → M) : List Bool → M → Prop
  | [], _ => True
  | a::w, m => announce m = a ∧ follows announce feed w (feed m a)

theorem predicts_unique (announce : M → Bool) (feed : M → Bool → M)
    (w : List Bool) (state : M) :
    follows announce feed w state ↔ predict announce feed w.length state = w := by
  induction w generalizing state with
  | nil => simp [predict,follows]
  | cons a w ih =>
    rw [follows,List.length_cons,predict,List.cons.injEq,ih]
    by_cases h : announce state = a <;> simp [h]

end Coins
end Twin
