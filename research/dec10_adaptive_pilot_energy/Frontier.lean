import Std

namespace PilotFrontier

def sig (a : Int) (p : Bool) : Int := if p then a else -a
def Fits {I : Type} (eta B : Int) (a : I → Int) (p : I → Bool) (y : I → Int) : Prop :=
  ∃ b, -B ≤ b ∧ b ≤ B ∧ ∀ i, sig (a i) (p i) + b - eta ≤ y i ∧
                                    y i ≤ sig (a i) (p i) + b + eta

/- The zerobias adversarial path: weak coordinates read zero; strong ones read +a. -/
def weakPath {I : Type} (eta : Int) (a : I → Int) (i : I) : Int :=
  if -eta ≤ a i ∧ a i ≤ eta then 0 else a i

theorem weakPath_fits {I : Type} (eta B : Int) (a : I → Int) (p : I → Bool)
    (he : 0 ≤ eta) (hb : 0 ≤ B)
    (hs : ∀ i, (¬ (-eta ≤ a i ∧ a i ≤ eta)) → p i = true) :
    Fits eta B a p (weakPath eta a) := by
  refine ⟨0, by omega, hb, ?_⟩
  intro i
  by_cases h : -eta ≤ a i ∧ a i ≤ eta
  · cases z : p i <;> simp [sig, weakPath, h, z] <;> omega
  · simp [weakPath, h, sig, hs i h]; omega

/- On any finite action transcript, flipping a coordinate never stronger than eta
   does not change a single report of the all-positive weak path. -/
theorem sameWeakTranscript {I S : Type} [DecidableEq I] (eta B : Int)
    (a : S → I → Int) (i : I) (he : 0 ≤ eta) (hb : 0 ≤ B)
    (hw : ∀ k, -eta ≤ a k i ∧ a k i ≤ eta) :
    ∀ k, Fits eta B (a k) (fun _ => true) (weakPath eta (a k)) ∧
         Fits eta B (a k) (fun j => decide (j ≠ i)) (weakPath eta (a k)) := by
  intro k
  constructor
  · exact weakPath_fits _ _ _ _ he hb (by intros; rfl)
  · apply weakPath_fits _ _ _ _ he hb
    intro j h
    have ne : j ≠ i := by intro e; subst j; exact h (hw k)
    simp [ne]

/- Explicit all-positive and one-flip transcript can instead use biases of
   opposite sign if the design is fixed. Signed amplitudes are allowed. -/
theorem fixed_signed_pair {I : Type} [DecidableEq I] (eta B : Int) (a : I → Int) (i : I)
    (he : 0 ≤ eta) (hb : 0 ≤ B)
    (hw : -(eta + min B eta) ≤ a i ∧ a i ≤ eta + min B eta) :
    let y : I → Int := fun j => if j=i then 0 else a j
    Fits eta B a (fun _ => true) y ∧ Fits eta B a (fun j => decide (j ≠ i)) y := by
  let m := min B eta
  let u := if 0 ≤ a i then m else -m
  have m0 : 0 ≤ m := Int.le_min.mpr ⟨hb, he⟩
  have mb : m ≤ B := Int.min_le_left _ _
  have me : m ≤ eta := Int.min_le_right _ _
  have hu : -m ≤ u ∧ u ≤ m := by dsimp [u]; split <;> omega
  have hd : -eta ≤ a i - u ∧ a i - u ≤ eta := by
    change -(eta + m) ≤ a i ∧ a i ≤ eta + m at hw
    dsimp [u]; split <;> omega
  constructor
  · refine ⟨-u, by omega, by omega, ?_⟩
    intro j; by_cases h : j = i
    · subst j; simp [sig]; omega
    · simp [sig, h]; omega
  · refine ⟨u, by omega, by omega, ?_⟩
    intro j; by_cases h : j = i
    · subst j; simp [sig]; omega
    · simp [sig, h]; omega

/- Order recovery is insensitive to the common bias, with no bound on b. -/
theorem cross_order (a eta b en ep : Int) (ha : eta < a)
    (hn : en ≤ eta) (hp : -eta ≤ ep) :
    -a + b + en < a + b + ep := by omega

theorem tied_order_pure (a eta b en ep : Int) (ha : eta < a)
    (hn : en ≤ eta) (hp : -eta ≤ ep) :
    -a + b + en ≠ a + b + ep := by
  have h := cross_order a eta b en ep ha hn hp
  omega

theorem sorted_labels {n : Nat} (a eta b : Int) (p : Nat → Bool) (e : Nat → Int)
    (ha : eta < a) (he : ∀ i, -eta ≤ e i ∧ e i ≤ eta)
    (hs : ∀ i j, i ≤ j → j < n → sig a (p i) + b + e i ≤ sig a (p j) + b + e j) :
    ∀ i j, i ≤ j → j < n → p i = true → p j = true := by
  intro i j hij hj hi
  cases h : p j with
  | true => rfl
  | false =>
    have o := hs i j hij hj
    simp [sig, hi, h] at o
    have hn := cross_order a eta b (e j) (e i) ha (he j).2 (he i).1
    omega

/- Prefix length k is #negative signs in this sorted order, 0 <= k <= n. -/
theorem cutoff_exists (p : Nat → Bool) (n : Nat)
    (h : ∀ i j, i ≤ j → j < n → p i = true → p j = true) :
    ∃ k ≤ n, ∀ j < n, (p j = true ↔ k ≤ j) := by
  induction n with
  | zero => exact ⟨0, by omega, by intros; omega⟩
  | succ n ih =>
    cases hn : p n with
    | false =>
      refine ⟨n+1, by omega, ?_⟩
      intro j hj
      constructor
      · intro hs
        have con := h j n (by omega) (by omega) hs
        simp [hn] at con
      · intro con; omega
    | true =>
      have hm : ∀ i j, i ≤ j → j < n → p i = true → p j = true :=
        fun i j hij hj ht => h i j hij (by omega) ht
      obtain ⟨k,hk,hq⟩ := ih hm
      refine ⟨k, by omega, ?_⟩
      intro j hj
      by_cases hj' : j=n
      · subst j; simp [hn, hk]
      · exact hq j (by omega)

/- Query asks whether k < m; index m-1 (one-based query m). Padded m>n
   compares true without any acquisition. -/
def locate (probe : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => lo
  | d+1 =>
    let mid := lo + 2^d
    if probe mid then locate probe lo d else locate probe mid d

theorem locate_correct (probe : Nat → Bool) (k : Nat)
    (hp : ∀ m, probe m = true ↔ k < m) (d lo : Nat)
    (hlo : lo ≤ k) (hhi : k < lo+2^d) : locate probe lo d = k := by
  induction d generalizing lo with
  | zero => simp [locate]; simp at hhi; omega
  | succ d ih =>
    simp only [locate]
    split
    next yes =>
      exact ih lo hlo ((hp _).mp yes)
    next no =>
      have nh : ¬ k < lo + 2^d := fun h => no ((hp _).mpr h)
      apply ih (lo+2^d) (by omega)
      rw [Nat.pow_succ] at hhi
      omega

/- One strongly activated sign query, any registered dark reference. -/
theorem dark_pos (a eta b e f : Int) (ha : 2*eta < a)
    (he : -eta ≤ e) (hf : f ≤ eta) : b+f < a+b+e := by omega
theorem dark_neg (a eta b e f : Int) (ha : 2*eta < a)
    (he : e ≤ eta) (hf : -eta ≤ f) : -a+b+e < b+f := by omega
theorem abs_pos (a eta B b e : Int) (ha : eta+B < a)
    (hb : -B ≤ b) (he : -eta ≤ e) : 0 < a+b+e := by omega
theorem abs_neg (a eta B b e : Int) (ha : eta+B < a)
    (hb : b ≤ B) (he : e ≤ eta) : -a+b+e < 0 := by omega

theorem fixed_vs_adaptive_seven :
    (7*21+3*41 : Nat) = 270 ∧ 270 < 7*(2*20) ∧ 7+1 = 2^3 := by decide

#print axioms weakPath_fits
#print axioms sameWeakTranscript
#print axioms fixed_signed_pair
#print axioms cross_order
#print axioms tied_order_pure
#print axioms sorted_labels
#print axioms cutoff_exists
#print axioms locate_correct
#print axioms dark_pos
#print axioms dark_neg
#print axioms abs_pos
#print axioms abs_neg
#print axioms fixed_vs_adaptive_seven

end PilotFrontier
