import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Four input bits, numbered in chronological order, with the leftmost
bit most significant. Distances are in units 1/500. Positive and negative
orientations represent the matrices ±((4,-3),(3,4))/5. -/
namespace RoundFour.Signed
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def digits (w k : ℕ) : ℕ := w / (2^k) % 2

/-- Shifted coordinates are nonnegative; translations do not affect gaps. -/
def atom (neg : Bool) (w : ℕ) (axis : Bool) : ℕ :=
  let a := if neg then 1-digits w 3 else digits w 3
  let b := digits w 2
  let c := if neg then 1-digits w 1 else digits w 1
  let d := digits w 0
  if axis then 117*a + 120*b + 75*c
  else 44*(1-a) + 35*b + 100*c + 125*d

def near (m n r : ℕ) : Bool := decide (m ≤ n+r ∧ n ≤ m+r)

def bad (neg q a : Bool) (i j : ℕ) : Bool :=
  near (atom neg i a) (atom neg j a) 35 &&
    !(near (atom neg i q) (atom neg j q) 16)

theorem every_pair (neg : Bool) : ∀ i j : Fin 16, ∀ q : Bool,
    (bad neg q false i.val j.val && bad neg q true i.val j.val) = false := by
  cases neg <;> decide +kernel

/-- With two labels the x-query alone gives an implication system.
A bad pair for the probe chosen by label c forces a switch to !c. -/
def path (neg : Bool) (p : Bool → Bool) (goal : ℕ) (z : Bool) :
    ℕ → Bool → List ℕ → Bool
  | i, c, [] => decide (i=goal ∧ c=z)
  | i, c, j::tail => decide (i<16 ∧ j<16) && bad neg false (p c) i j &&
      path neg p goal z j (!c) tail

def SafeX {α : Type} (neg : Bool) (L : ℕ → α) (p : α → Bool) : Prop :=
  ∀ i j, i<16 → j<16 → L i = L j → bad neg false (p (L i)) i j = false

theorem path_sound {neg : Bool} {p : Bool → Bool} {L : ℕ → Bool} (h : SafeX neg L p)
    (goal : ℕ) (z : Bool) (tail : List ℕ) (i : ℕ) (c : Bool)
    (ok : path neg p goal z i c tail = true) (start : L i = c) : L goal = z := by
  induction tail generalizing i c with
  | nil =>
    simp [path] at ok
    exact ok.2 ▸ ok.1 ▸ start
  | cons j rest ih =>
    simp only [path, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ih j (!c) ok.2 ?_
    have ne : L j ≠ c := by
      intro eq
      have safe := h i j ok.1.1.1 ok.1.1.2 (start.trans eq.symm)
      rw [start,ok.1.2] at safe
      contradiction
    cases c <;> cases e : L j <;> simp_all

def cycle (neg a b : Bool) : ℕ × List ℕ :=
  let t : ℕ × List ℕ :=
    match a,b with
    | false,false => (1,[2,6,13,14,1])
    | true,true => (4,[5,8,4])
    | false,true => (5,[6,11,5])
    | true,false => (5,[8,12,13,9,5])
  if neg then (t.1 ^^^ 10,t.2.map (fun i => i ^^^ 10)) else t

theorem cycle_checked : ∀ neg a b c : Bool,
    let p := fun x : Bool => if x then b else a
    let w := cycle neg (p c) (p (!c))
    path neg p w.1 (!c) w.1 c w.2 = true := by decide +kernel

theorem starts_agree : ∀ neg a b : Bool,
    (cycle neg a b).1 = (cycle neg b a).1 := by decide

theorem no_two (neg : Bool) (L : ℕ → Bool) (p : Bool → Bool) : ¬ SafeX neg L p := by
  intro h
  let c := L (cycle neg (p false) (p true)).1
  have start : L (cycle neg (p c) (p (!c))).1 = c := by
    cases e : c
    · exact e
    · rw [Bool.not_true, starts_agree]
      exact e
  have cert := cycle_checked neg (p false) (p true) c
  have same : (fun x : Bool => if x then p true else p false) = p := by
    funext x; cases x <;> rfl
  dsimp only at cert
  have ca : (if c then p true else p false) = p c := by cases c <;> rfl
  have cb : (if !c then p true else p false) = p (!c) := by cases c <;> rfl
  rw [same,ca,cb] at cert
  have impossible := path_sound h _ _ _ _ _ cert start
  rw [start] at impossible
  exact (show ∀ t : Bool, t ≠ !t by decide) c impossible

def finalLabel (f : ℕ → ℕ → ℕ) (w : ℕ) : ℕ :=
  f (f (f (f 0 (digits w 3)) (digits w 2)) (digits w 1)) (digits w 0)

def trit (i m a : ℕ) : ℕ := (i / 3^(2*m+a)) % 3

def number (f : ℕ → ℕ → ℕ) : ℕ :=
  f 0 0 + 3*f 0 1 + 9*f 1 0 + 27*f 1 1 + 81*f 2 0 + 243*f 2 1

theorem encoding (f : ℕ → ℕ → ℕ) (h : ∀ m a, m<3 → a<2 → f m a<3) :
    number f < 729 ∧ ∀ m a, m<3 → a<2 → trit (number f) m a = f m a := by
  have h0 := h 0 0 (by decide) (by decide)
  have h1 := h 0 1 (by decide) (by decide)
  have h2 := h 1 0 (by decide) (by decide)
  have h3 := h 1 1 (by decide) (by decide)
  have h4 := h 2 0 (by decide) (by decide)
  have h5 := h 2 1 (by decide) (by decide)
  unfold number
  constructor
  · omega
  · intro m a hm ha
    have mm : m=0 ∨ m=1 ∨ m=2 := by omega
    have aa : a=0 ∨ a=1 := by omega
    rcases mm with rfl|rfl|rfl <;> rcases aa with rfl|rfl <;>
      norm_num [trit] <;> omega

theorem encode_run (f : ℕ → ℕ → ℕ) (h : ∀ m a, m<3 → a<2 → f m a<3) :
    finalLabel (trit (number f)) = finalLabel f := by
  have step := (encoding f h).2
  funext w
  have digit (k) : digits w k < 2 := Nat.mod_lt _ (by decide)
  have a := h 0 _ (by decide) (digit 3)
  have b := h _ _ a (digit 2)
  have c := h _ _ b (digit 1)
  unfold finalLabel
  rw [step _ _ (by decide) (digit 3),step _ _ a (digit 2),step _ _ b (digit 1),
    step _ _ c (digit 0)]

abbrev Fault := ℕ × ℕ × ℕ × ℕ

/-- 17 witness quadruples, each with a bad x-probe pair and a bad
y-probe pair, both for target x. No decoder can rescue a monochromatic one. -/
def faults : List Fault :=
  [(5,1,13,1),(15,12,15,3),(12,8,12,0),(6,2,14,2),(14,0,13,0),
   (7,4,13,1),(7,3,3,2),(6,2,15,2),(12,7,7,6),(8,3,3,2),
   (8,3,12,1),(4,0,1,0),(7,3,15,3),(11,4,12,1),(11,4,14,3),
   (14,0,7,6),(15,1,1,0)]

def valid (p : Fault) : Bool :=
  let (i,j,k,l) := p
  decide (i<16 ∧ j<16 ∧ k<16 ∧ l<16) &&
    bad true false false i j && bad true false true k l

def monochrome (L : ℕ → ℕ) (p : Fault) : Bool :=
  let (i,j,k,l) := p
  decide (L i = L j ∧ L i = L k ∧ L i = L l)

theorem valid_faults : faults.all valid = true := by decide +kernel

theorem all_tables :
    (List.range 729).all (fun i => faults.any (monochrome (finalLabel (trit i)))) = true := by
  decide +kernel

theorem no_three_minus (f : ℕ → ℕ → ℕ) (h : ∀ m a, m<3 → a<2 → f m a<3)
    (p : ℕ → Bool) : ¬ SafeX true (finalLabel f) p := by
  intro good
  have hit := List.all_eq_true.mp all_tables (number f)
    (List.mem_range.mpr (encoding f h).1)
  rw [encode_run f h] at hit
  obtain ⟨⟨i,j,k,l⟩,mem,mono⟩ := List.any_eq_true.mp hit
  have ok := List.all_eq_true.mp valid_faults _ mem
  simp only [monochrome,decide_eq_true_eq] at mono
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases e : p (finalLabel f i)
  · have t := good i j ok.1.1.1 ok.1.1.2.1 mono.1
    rw [e, ok.1.2] at t
    contradiction
  · have t := good k l ok.1.1.2.2.1 ok.1.1.2.2.2
        (mono.2.1.symm.trans mono.2.2)
    rw [← mono.2.1, e, ok.2] at t
    contradiction

def pos (m a : ℕ) : ℕ :=
  if m=0 then 1 else if m=1 then 2*a else 2*(1-a)

def neg (m a : ℕ) : ℕ :=
  if m=0 then 1 else if m=1 then 2*a else if m=2 then 3 else 1-a

def pub (w : ℕ) : ℕ :=
  if digits w 2=0 then digits w 0 else 2*(1-digits w 0)

def probe (m : ℕ) (q : Bool) : Bool := q && decide (m=0)

def accepts (minus : Bool) (L : ℕ → ℕ) : Bool :=
  (List.range 16).all fun i => (List.range 16).all fun j =>
    decide (L i ≠ L j) ||
      (!(bad minus false (probe (L i) false) i j) &&
       !(bad minus true (probe (L i) true) i j))

theorem witnesses : accepts false (finalLabel pos) = true ∧
    accepts true (finalLabel neg) = true ∧
    accepts false pub = true ∧ accepts true pub = true := by decide +kernel

theorem pos_range : ∀ m a, m<3 → a<2 → pos m a < 3 := by
  intro m a _ h; unfold pos; split_ifs <;> omega

theorem neg_range : ∀ m a, m<4 → a<2 → neg m a < 4 := by
  intro m a _ h; unfold neg; split_ifs <;> omega

theorem pub_range (w : ℕ) : pub w < 3 := by
  have h : digits w 0 < 2 := Nat.mod_lt _ (by decide)
  unfold pub
  split <;> omega

#print axioms every_pair
#print axioms path_sound
#print axioms cycle_checked
#print axioms starts_agree
#print axioms no_two
#print axioms encoding
#print axioms encode_run
#print axioms valid_faults
#print axioms all_tables
#print axioms no_three_minus
#print axioms witnesses
#print axioms pos_range
#print axioms neg_range
#print axioms pub_range
end RoundFour.Signed
namespace RoundFour.Signed
set_option maxHeartbeats 1000000

noncomputable def loadBit (neg : Bool) (p : ℝ × ℝ) (u : ℕ) : ℝ × ℝ :=
  let s : ℝ := if neg then -1 else 1
  (s * ((4*p.1 - 3*p.2)/5) + u, s * ((3*p.1 + 4*p.2)/5))

noncomputable def finalZ (neg : Bool) (w : ℕ) (q : Bool) : ℝ :=
  let a := loadBit neg (0,0) (digits w 3)
  let b := loadBit neg a (digits w 2)
  let c := loadBit neg b (digits w 1)
  let d := loadBit neg c (digits w 0)
  (if q then d.2 else d.1) / 4

def offset : Bool → Bool → ℕ
  | false,false => 44
  | false,true => 0
  | true,false => 100
  | true,true => 192

theorem translation (neg : Bool) (w : ℕ) (q : Bool) :
    (atom neg w q : ℝ) = 500 * finalZ neg w q + offset neg q := by
  have one (k) : digits w k ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have inv (k) : 1-digits w k ≤ 1 := Nat.sub_le _ _
  cases neg <;> cases q <;>
    simp [atom,finalZ,loadBit,offset,Nat.cast_sub (one _),Nat.cast_sub (inv _)] <;> ring

theorem near_iff (neg a : Bool) (i j r : ℕ) :
    near (atom neg i a) (atom neg j a) r = true ↔
      |finalZ neg i a - finalZ neg j a| ≤ (r : ℝ)/500 := by
  simp only [near,decide_eq_true_eq,abs_sub_le_iff]
  have aux (x y : ℕ) : x ≤ y + r ↔ (x : ℝ) ≤ (y : ℝ) + r := by exact_mod_cast Iff.rfl
  rw [aux,aux (atom neg j a),translation,translation]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem test_iff (neg q a : Bool) (i j : ℕ) :
    bad neg q a i j = false ↔
      (|finalZ neg i a - finalZ neg j a| ≤ 2*(35/1000 : ℝ) →
        |finalZ neg i q - finalZ neg j q| ≤ 2*(16/1000 : ℝ)) := by
  have pre := near_iff neg a i j 35
  have post := near_iff neg q i j 16
  norm_num at pre post ⊢
  rw [← pre,← post]
  unfold bad
  cases near (atom neg i a) (atom neg j a) 35 <;>
    cases near (atom neg i q) (atom neg j q) 16 <;> decide

def Realizes {α : Type} (neg : Bool) (L : ℕ → α) : Prop :=
  ∃ p : α → Bool → Bool, ∃ D : α → Bool → ℝ → ℝ,
    ∀ i, i<16 → ∀ q r, |r-finalZ neg i (p (L i) q)| ≤ 35/1000 →
      |D (L i) q r - finalZ neg i q| ≤ 16/1000

theorem real_pair_iff {α : Type} (neg : Bool) (L : ℕ → α) :
    Realizes neg L ↔ ∃ p : α → Bool → Bool, ∀ i j, i<16 → j<16 → L i=L j →
      ∀ q, bad neg q (p (L i) q) i j = false := by
  classical
  constructor
  · rintro ⟨p,D,h⟩
    refine ⟨p, ?_⟩
    intro i j hi hj eq q
    rw [test_iff]
    intro close
    let r := (finalZ neg i (p (L i) q)+finalZ neg j (p (L i) q))/2
    have b := abs_le.mp close
    have u := h i hi q r (by rw [abs_le]; dsimp [r]; constructor <;> linarith [b.1,b.2])
    have v := h j hj q r (by rw [← eq, abs_le]; dsimp [r]; constructor <;> linarith [b.1,b.2])
    rw [← eq] at v
    rw [abs_le] at u v ⊢
    constructor <;> linarith [u.1,u.2,v.1,v.2]
  · rintro ⟨p,h⟩
    have ans (m : α) (q : Bool) (r : ℝ) : ∃ z : ℝ, ∀ i, i < 16 → L i = m →
        |r-finalZ neg i (p m q)| ≤ 35/1000 → |z-finalZ neg i q| ≤ 16/1000 := by
      let S := (Finset.range 16).filter (fun i => L i=m ∧ |r-finalZ neg i (p m q)| ≤ 35/1000)
      by_cases hS : S.Nonempty
      · obtain ⟨k,hk,least⟩ := S.exists_min_image (fun i => finalZ neg i q) hS
        obtain ⟨hk',hk0,hk1⟩ := Finset.mem_filter.mp hk
        refine ⟨finalZ neg k q + 16/1000,?_⟩
        intro i hi he hclose
        have low := least i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he,hclose⟩)
        have pair := (test_iff neg q _ k i).mp
          (h k i (Finset.mem_range.mp hk') hi (hk0.trans he.symm) q)
        rw [hk0] at pair
        rw [abs_le] at hk1 hclose
        have high := abs_le.mp (pair (by rw [abs_le]; constructor <;>
          linarith [hk1.1,hk1.2,hclose.1,hclose.2]))
        rw [abs_le]
        constructor <;> linarith [high.1, high.2]
      · refine ⟨0,?_⟩
        intro i hi he hclose
        exact (hS ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he,hclose⟩⟩).elim
    exact ⟨p,fun m q r => Classical.choose (ans m q r),
      fun i hi q r hclose => Classical.choose_spec (ans (L i) q r) i hi rfl hclose⟩

theorem real_no_two (neg : Bool) (L : ℕ → Bool) : ¬ Realizes neg L := by
  intro h
  obtain ⟨p,k⟩ := (real_pair_iff neg L).mp h
  exact no_two neg L (fun m => p m false) (fun i j hi hj eq => k i j hi hj eq false)

theorem real_no_three_minus (f : ℕ → ℕ → ℕ) (hf : ∀ m a, m<3 → a<2 → f m a<3) :
    ¬ Realizes true (finalLabel f) := by
  intro h
  obtain ⟨p,k⟩ := (real_pair_iff true _).mp h
  exact no_three_minus f hf (fun m => p m false) (fun i j hi hj eq => k i j hi hj eq false)

theorem accepts_real {minus : Bool} {L : ℕ → ℕ} (h : accepts minus L = true) :
    Realizes minus L := by
  refine (real_pair_iff minus L).mpr ⟨probe,?_⟩
  intro i j hi hj e q
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simp only [e,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.and_eq_true,
    Bool.not_eq_true'] at ok
  rw [e]
  cases q
  · exact ok.1
  · exact ok.2

theorem realized_witnesses :
    Realizes false (finalLabel pos) ∧ Realizes true (finalLabel neg) ∧
    Realizes false pub ∧ Realizes true pub :=
  ⟨accepts_real witnesses.1, accepts_real witnesses.2.1,
    accepts_real witnesses.2.2.1, accepts_real witnesses.2.2.2⟩

#print axioms translation
#print axioms near_iff
#print axioms test_iff
#print axioms real_pair_iff
#print axioms real_no_two
#print axioms real_no_three_minus
#print axioms accepts_real
#print axioms realized_witnesses
end RoundFour.Signed
