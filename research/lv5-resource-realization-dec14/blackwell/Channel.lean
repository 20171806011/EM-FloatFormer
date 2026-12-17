import Affine
/-! One-bit channels under a finite common tape. Decoder rows absorb seed
    mass. L1 comparisons below are twice total variation. -/
namespace Reset
set_option maxHeartbeats 3000000

abbrev X := Nat → Bool
abbrev Out := Nat → Bool → Rat

def bias (d : Out) : V := fun i => d i true - d i false
def l1 (is : List Nat) (p q : Out) : Rat :=
  sumR is (fun i => (p i true-q i true).abs + (p i false-q i false).abs)
def signed (a : V) (x : X) : V := fun i => if x i then a i else -a i
def ideal (w a : V) (x : X) : Out :=
  fun i b => if b then (w i+signed a x i)/2 else (w i-signed a x i)/2
def pos (v : V) : X := fun i => decide (0 ≤ v i)
def neg (v : V) : X := fun i => !(pos v i)

def residual (is keep : List Nat) (a : V) : Rat :=
  sumR is (fun i => if i ∈ keep then 0 else a i)
def potential (is : List Nat) (a v : V) : Rat :=
  sumR is (fun i => a i * (v i).abs)

structure Port where
  encode : X → Rat
  left : Out
  right : Out

def Port.row (r : Port) : V := fun i => bias r.right i - bias r.left i
def Port.run (r : Port) (x : X) : Out :=
  fun i b => (1-r.encode x)*r.left i b + r.encode x*r.right i b
def sim : List Port → X → Out
  | [], _ => fun _ _ => 0
  | r::rs, x => fun i b => r.run x i b + sim rs x i b

theorem bias_ideal (w a : V) (x : X) : bias (ideal w a x) = signed a x := by
  funext i
  simp only [bias,ideal,ite_true,ite_false,Bool.false_eq_true]
  grind

theorem row_identity (r : Port) (x : X) :
    bias (r.run x) = step (bias r.left) (r.encode x) r.row := by
  funext i
  simp only [bias,Port.run,step,Port.row]
  grind

theorem dot_add (is : List Nat) (u v w : V) :
    dot is (fun i => u i+v i) w = dot is u w + dot is v w := by
  induction is with
  | nil => simp [dot,sumR,Rat.add_zero]
  | cons i is ih =>
    simp only [dot,sumR,List.map_cons,List.sum_cons] at *
    rw [ih]; grind

theorem dot_comm (is : List Nat) (u v : V) : dot is u v = dot is v u := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [dot,sumR,List.map_cons,List.sum_cons] at *
    rw [ih]; grind

theorem slice (is : List Nat) (r : Port) (x : X) (v : V) (hz : dot is r.row v = 0) :
    dot is (bias (r.run x)) v = dot is (bias r.left) v := by
  rw [row_identity, dot_comm, dot_step, dot_comm is v r.row, hz,
      Rat.mul_zero,Rat.add_zero,dot_comm]

theorem sealed (is : List Nat) (rs : List Port) (x y : X) (v : V)
    (hz : nulls is (rs.map Port.row) v) :
    dot is (bias (sim rs x)) v = dot is (bias (sim rs y)) v := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h : ∀ z, bias (sim (r::rs) z) =
        fun i => bias (r.run z) i + bias (sim rs z) i := by
      intro z; funext i
      simp only [bias,sim]; grind
    have hz1 : dot is r.row v = 0 := hz r.row (by simp)
    have hz2 : nulls is (rs.map Port.row) v := fun z a => hz z (by simp [a])
    rw [h,h,dot_add,dot_add,slice is r x v hz1,slice is r y v hz1,ih hz2]

theorem scalar_test (p q v : Rat) (hv : -1 ≤ v ∧ v ≤ 1) :
    (p-q)*v ≤ (p-q).abs := by
  by_cases h : 0 ≤ p-q
  · rw [Rat.abs_of_nonneg h]
    have b := Rat.mul_le_mul_of_nonneg_right hv.2 h; grind
  · have n : p-q ≤ 0 := by grind
    rw [Rat.abs_of_nonpos n]
    have b := Rat.mul_le_mul_of_nonneg_right hv.1 (show 0 ≤ -(p-q) by grind)
    grind

theorem test_bound (is : List Nat) (p q : Out) (v : V) (hb : box is v) :
    dot is (bias p) v - dot is (bias q) v ≤ l1 is p q := by
  induction is with
  | nil => simp [dot,sumR,l1]; grind
  | cons i is ih =>
    have b := hb i (by simp)
    have h := ih (fun j hj => hb j (by simp [hj]))
    have h1 := scalar_test (p i true) (q i true) (v i) b
    have h2 := scalar_test (p i false) (q i false) (-v i) (by grind)
    simp only [dot,sumR,l1,List.map_cons,List.sum_cons,bias] at *
    grind

theorem l1_symm (is : List Nat) (p q : Out) : l1 is p q = l1 is q p := by
  have h : ∀ a b : Rat, (a-b).abs = (b-a).abs := by
    intro a b; rw [show a-b=-(b-a) by grind, Rat.abs_neg]
  unfold l1; congr 1; funext i; rw [h (p i true),h (p i false)]

theorem extremal (is : List Nat) (a v : V) :
    dot is (signed a (pos v)) v = potential is a v ∧
    dot is (signed a (neg v)) v = -potential is a v := by
  induction is with
  | nil => simp [dot,sumR,potential]
  | cons i is ih =>
    simp only [dot,sumR,List.map_cons,List.sum_cons,potential] at *
    rw [ih.1,ih.2]
    by_cases h : 0 ≤ v i
    · simp only [signed,neg,pos,decide_eq_true h,Bool.not_true,
        Bool.false_eq_true,ite_true,ite_false,Rat.abs_of_nonneg h]
      grind
    · have h' : v i ≤ 0 := by grind
      simp only [signed,neg,pos,decide_eq_false h,Bool.not_false,
        Bool.false_eq_true,ite_true,ite_false,Rat.abs_of_nonpos h']
      grind

theorem potential_bound (is : List Nat) (a v : V) (hb : box is v)
    (ha : ∀ i ∈ is, 0 ≤ a i) :
    residual is (is.filter (inner v)) a ≤ potential is a v := by
  have cmp : ∀ (js : List Nat), js ⊆ is →
      residual js (is.filter (inner v)) a ≤ potential js a v := by
    intro js
    induction js with
    | nil => intro _; exact Rat.le_refl
    | cons i js ih =>
      intro sub
      have hi := sub (by simp : i ∈ i::js)
      have rest := ih (fun _ h => sub (by simp [h]))
      have hd : (if i ∈ is.filter (inner v) then (0:Rat) else a i)
          ≤ a i*(v i).abs := by
        split
        · exact Rat.mul_nonneg (ha i hi) Rat.abs_nonneg
        · next h =>
          have h0 : ¬(-1 < v i ∧ v i < 1) := by simpa [hi,inner_iff] using h
          have b := hb i hi
          have val : (v i).abs = 1 := by
            by_cases hp : 0 ≤ v i
            · rw [Rat.abs_of_nonneg hp]; grind
            · rw [Rat.abs_of_nonpos (by grind)]; grind
          rw [val]; grind
      simp only [residual,potential,sumR,List.map_cons,List.sum_cons] at *
      grind
  exact cmp is (fun _ h => h)

theorem universal_lower (is : List Nat) (w a : V) (rs : List Port)
    (hn : is.Nodup) (ha : ∀ i ∈ is, 0 ≤ a i) (D : Rat)
    (bound : ∀ x, l1 is (ideal w a x) (sim rs x) ≤ D) :
    ∃ keep : List Nat, keep.Nodup ∧ keep ⊆ is ∧ keep.length ≤ rs.length ∧
      residual is keep a ≤ D := by
  obtain ⟨v,hz,hb,hl⟩ := saturation is (rs.map Port.row) hn
  have hs := sealed is rs (pos v) (neg v) v hz
  have h1 := Rat.le_trans (test_bound is (ideal w a (pos v)) (sim rs (pos v)) v hb) (bound _)
  have h2 := test_bound is (sim rs (neg v)) (ideal w a (neg v)) v hb
  rw [l1_symm] at h2
  have h3 := Rat.le_trans h2 (bound (neg v))
  rw [bias_ideal,(extremal is a v).1,hs] at h1
  rw [bias_ideal,(extremal is a v).2] at h3
  refine ⟨_,hn.sublist List.filter_sublist, fun _ h => (List.mem_filter.mp h).1,
    by simpa using hl,Rat.le_trans (potential_bound is a v hb ha) ?_⟩
  grind

end Reset
