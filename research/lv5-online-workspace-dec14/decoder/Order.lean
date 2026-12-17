import Mixed
/-! Calendar and exact residual checks. All indices here are zero-based. -/
namespace LateMask
set_option maxHeartbeats 3000000

def rotate (n a j : Nat) := if a+j < n then a+j else a+j-n

theorem rotate_lt {n a j : Nat} (ha : a < n) (hj : j < n) : rotate n a j < n := by
  unfold rotate; split <;> omega

theorem rotate_inj {n a i j : Nat} (hi : i < n) (hj : j < n)
    (he : rotate n a i = rotate n a j) : i = j := by
  unfold rotate at he
  split at he <;> split at he <;> omega

theorem rotate_onto {n a i : Nat} (ha : a < n) (hi : i < n) :
    ∃ j < n, rotate n a j = i := by
  by_cases hs : a ≤ i
  · refine ⟨i-a, by omega, ?_⟩; unfold rotate; split <;> omega
  · refine ⟨n+i-a, by omega, ?_⟩; unfold rotate; split <;> omega

theorem release_legal {n w a j : Nat} (ha : a < w) (hw : w ≤ n) (hj : j < n) :
    rotate n a j < min n (w+j) := by
  unfold rotate; split <;> omega

def live (n w a j i : Nat) := i < w+j ∧ ¬∃ k < j, rotate n a k = i

theorem live_peak {n w a j i : Nat} (ha : a < w) (hj : w+j ≤ n) :
    live n w a j i ↔ i < a ∨ (a+j ≤ i ∧ i < w+j) := by
  unfold live
  constructor
  · rintro ⟨hi,hn⟩
    by_cases h : a ≤ i
    · right
      refine ⟨?_,hi⟩
      apply Classical.byContradiction; intro hx
      apply hn
      refine ⟨i-a, by omega, ?_⟩
      unfold rotate; split <;> omega
    · omega
  · intro hi; refine ⟨by omega,?_⟩
    rintro ⟨k,hk,he⟩
    unfold rotate at he; split at he <;> omega

def layers (m b : Nat) := (m/b+1)/2

theorem selected_full {m b j : Nat} (hj : j < layers m b) :
    (2*j+1)*b ≤ m := by
  unfold layers at hj
  have ht : 2*j+1 ≤ m/b := by omega
  exact Nat.le_trans (Nat.mul_le_mul_right b ht) (Nat.div_mul_le_self m b)

/-- In moving coordinates, assign virtual ticks 2i to X[i] and 2(i+b)-1 to Y[i].
    Gaps at the ends carry no data. -/
theorem selected_ticks {b j i : Nat} (hb : 0 < b)
    (hi : (2*j)*b ≤ i) (hu : i < (2*j+1)*b) :
    4*(j*b) ≤ 2*i ∧ 2*i < 2*((2*j+1)*b)-1 ∧
    2*((2*j+1)*b)-1 ≤ 2*(i+b)-1 ∧ 2*(i+b)-1 < 4*((j+1)*b) := by
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at *
  omega

def odd : {n : Nat} → Word n → Bool
  | _, .nil => false
  | _, .cons x xs => x ^^ odd xs

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign] <;> grind

theorem atom_sign (x y q t : Bool) :
    sign (x && (y ^^ q)) * sign (q && t) =
      sign (q && (x ^^ t)) * sign (x && y) := by
  cases x <;> cases y <;> cases q <;> cases t <;> simp [sign] <;> grind

theorem tag_wal {n : Nat} (x y : Word n) (q : Bool) :
    sign (targ ((bits x).zip (bits y)) false q) = sign (q && odd x) * wal x y := by
  induction x with
  | nil => cases y; simp [bits, odd, wal, targ, sign]
  | cons a x ih =>
    cases y with
    | cons b y =>
      simp only [bits, List.zip_cons_cons, targ, sign_xor, ih, odd, wal]
      have := atom_sign a b q (odd x)
      grind

/-- Common future-only signs cancel, so the remaining response is this function. -/
def response {n : Nat} (D P : Bool) (x : Word n) (q : Bool) (y : Word n) :=
  sign (D ^^ (q && P)) * (sign (q && odd x) * wal x y)

theorem sign_inj (a b : Bool) (h : sign a = sign b) : a = b := by
  cases a <;> cases b <;> simp [sign] at * <;> grind

theorem residual_inj {n : Nat} (D P D' P' : Bool) (x z : Word n)
    (h : ∀ q y, response D P x q y = response D' P' z q y) :
    D = D' ∧ P = P' ∧ x = z := by
  have hc (y : Word n) : sign D * wal x y = sign D' * wal z y := by
    simpa [response, show sign false = 1 by rfl] using h false y
  have hx : x = z := by
    apply Classical.byContradiction; intro hne
    have hf (y : Word n) : wal x y * wal z y = sign D * sign D' := by
      have := hc y
      rcases wal_unit x y with u|u <;> rcases wal_unit z y with v|v <;>
        rcases sign_cases D with t|t <;> grind
    have ho := wal_orth x z hne
    rw [funext hf,E_const] at ho
    rcases sign_cases D with t|t <;> rcases sign_cases D' with u|u <;> grind
  subst z
  let e := x
  have hd : D = D' := by
    apply sign_inj
    have := hc e
    rcases wal_unit x e with h1|h1 <;> grind
  subst D'
  have hp : P = P' := by
    have ht := h true e
    unfold response at ht
    have hs : sign (D ^^ (true && P)) = sign (D ^^ (true && P')) := by
      rcases wal_unit x e with h1|h1 <;>
        rcases sign_cases (true && odd x) with h2|h2 <;> grind
    have hpp := sign_inj _ _ hs
    cases D <;> simp at hpp <;> exact hpp
  exact ⟨rfl,hp,rfl⟩

theorem two_closed (D P : Bool) :
    sweep [(true,D),(!P,false)] (false,false) = (D,P) := by
  cases D <;> cases P <;> rfl

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

def pack {n M : Nat} (code : Bool → Bool → Word n → Fin M) : Word (n+2) → Fin M
  | .cons D (.cons P x) => code D P x

theorem exact_width {n M : Nat} (code : Bool → Bool → Word n → Fin M)
    (decode : Fin M → Bool → Word n → Rat)
    (ok : ∀ D P x q y, decode (code D P x) q y = response D P x q y) :
    2^(n+2) ≤ M := by
  have hi : Function.Injective (pack code) := by
    intro u v h
    cases u with
    | cons D u =>
      cases u with
      | cons P x =>
        cases v with
        | cons D' v =>
          cases v with
          | cons P' z =>
            change code D P x = code D' P' z at h
            have hr := residual_inj D P D' P' x z (by
              intro q y
              rw [← ok, ← ok, h])
            rw [hr.1,hr.2.1,hr.2.2]
  have hs : (words (n+2)).map (pack code) ⊆ List.finRange M :=
    fun y _ => List.mem_finRange y
  have hn := unique_map _ (pack code) (words_nodup _) (fun _ _ _ _ h => hi h)
  simpa only [List.length_map,words_length,List.length_finRange] using hn.length_le_of_subset hs

end LateMask
