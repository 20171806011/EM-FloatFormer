import Mass
/-!
 Streaming constructive upper: keep a codebook representative of the observed
 prefix; after admission two parities and one transient bit suffice.
-/
namespace LateMask
set_option maxHeartbeats 3000000

def bits : {n : Nat} → Word n → List Bool
  | _, .nil => []
  | _, .cons b x => b :: bits x

theorem bits_length {n : Nat} (x : Word n) : (bits x).length = n := by
  induction x with
  | nil => rfl
  | cons _ _ ih => simp [bits, ih]

theorem bits_inj {n : Nat} (x z : Word n) (h : bits x = bits z) : x = z := by
  induction x with
  | nil => cases z; rfl
  | cons a x ih =>
    cases z with
    | cons b z =>
      simp only [bits, List.cons.injEq] at h
      rw [h.1, ih z h.2]

def agrees {n : Nat} (l : List Bool) (x : Word n) := decide ((bits x).take l.length = l)

def slot {n : Nat} (d : List (Word n)) (l : List Bool) := d.find? (agrees l)

def updateSlot {n : Nat} (d : List (Word n)) (k : Nat) (r : Option (Word n)) (b : Bool) :=
  r.bind (fun x => slot d ((bits x).take k ++ [b]))

theorem slot_mem {n : Nat} (d : List (Word n)) (l : List Bool) (x : Word n)
    (h : slot d l = some x) : x ∈ d ∧ (bits x).take l.length = l :=
  ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (show agrees l x = true from List.find?_some h)⟩

theorem slot_step {n : Nat} (d : List (Word n)) (l : List Bool) (b : Bool) :
    slot d (l ++ [b]) = updateSlot d l.length (slot d l) b := by
  cases h : slot d l with
  | some x => simp [updateSlot, (slot_mem d l x h).2]
  | none =>
    change slot d (l ++ [b]) = none
    apply List.find?_eq_none.mpr
    intro x hx hk
    have h1 : (bits x).take (l++[b]).length = l++[b] := of_decide_eq_true hk
    have h2 := congrArg (List.take l.length) h1
    rw [List.take_take, List.take_left] at h2
    have hm : min l.length (l++[b]).length = l.length := by simp
    rw [hm] at h2
    exact List.find?_eq_none.mp h x hx (decide_eq_true h2)

theorem slot_final {n : Nat} (d : List (Word n)) (x : Word n) :
    slot d (bits x) = if x ∈ d then some x else none := by
  cases h : slot d (bits x) with
  | none =>
    have hn : x ∉ d := by
      intro hx
      exact List.find?_eq_none.mp h x hx (decide_eq_true List.take_length)
    simp [hn]
  | some z =>
    obtain ⟨hz,he⟩ := slot_mem d _ z h
    have hlen : (bits x).length = (bits z).length := by rw [bits_length,bits_length]
    rw [hlen, List.take_length] at he
    have heq := bits_inj z x he
    subst z
    simp [hz]

/-- The public clock supplies k; the only register below is a representative. -/
def prefixRun {n : Nat} (d : List (Word n)) :
    Nat → Option (Word n) → List Bool → Option (Word n)
  | _, r, [] => r
  | k, r, b::bs => prefixRun d (k+1) (updateSlot d k r b) bs

theorem load_step {n : Nat} (d : List (Word n)) (l rest : List Bool) :
    prefixRun d l.length (slot d l) rest = slot d (l++rest) := by
  induction rest generalizing l with
  | nil => simp [prefixRun]
  | cons b rest ih =>
    rw [prefixRun, ← slot_step]
    simpa using ih (l++[b])

theorem load_done {n : Nat} (d : List (Word n)) (x : Word n) :
    prefixRun d 0 (slot d []) (bits x) = if x ∈ d then some x else none := by
  have h := load_step d [] (bits x)
  simpa only [List.length_nil,List.nil_append,slot_final] using h

def cc (D P x y : Bool) := (D ^^ (x && y), P ^^ x)

def sweep : List (Bool × Bool) → Bool × Bool → Bool × Bool
  | [], r => r
  | (x,y)::l, (D,P) => sweep l (cc D P x y)

def guess (s : Bool × Bool) (u q : Bool) := u ^^ s.1 ^^ (q && s.2)

def targ : List (Bool × Bool) → Bool → Bool → Bool
  | [], u, _ => u
  | (x,y)::l, u, q => (x && (y ^^ q)) ^^ targ l u q

theorem local_cc (D P x y q : Bool) :
    ((cc D P x y).1 ^^ (q && (cc D P x y).2)) =
     ((x && (y ^^ q)) ^^ (D ^^ (q && P))) := by
  cases D <;> cases P <;> cases x <;> cases y <;> cases q <;> decide

theorem sweep_ok (l : List (Bool × Bool)) (u q : Bool) (r : Bool × Bool) :
    guess (sweep l r) u q = (targ l u q ^^ (r.1 ^^ (q && r.2))) := by
  induction l generalizing r with
  | nil => simp [guess,sweep,targ]
  | cons pair l ih =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨D,P⟩ := r
    rw [sweep,ih,local_cc,targ]
    dsimp
    rw [← Bool.xor_assoc,Bool.xor_comm (targ l u q)]

/-- Pairs in the first list are read old bit then new bit; the final
   zip uses only the codebook entry plus the sequential new-bit stream. -/
def pin {n : Nat} (d : List (Word n)) (x : Word n)
    (l : List (Bool × Bool)) (ys : Word n) (u q : Bool) : Bool :=
  match prefixRun d 0 (slot d []) (bits x) with
  | none => false
  | some z => guess (sweep (l ++ ((bits z).zip (bits ys))) (false,false)) u q

theorem pin_true {n : Nat} (d : List (Word n)) (x : Word n) (hx : x ∈ d)
    (l : List (Bool × Bool)) (ys : Word n) (u q : Bool) :
    pin d x l ys u q = targ (l ++ ((bits x).zip (bits ys))) u q := by
  simp [pin, load_done, hx, sweep_ok]

theorem pin_dump {n : Nat} (d : List (Word n)) (x : Word n) (hx : x ∉ d)
    (l : List (Bool × Bool)) (ys : Word n) (u q : Bool) :
    pin d x l ys u q = false := by
  simp [pin, load_done, hx]

theorem anchor_flip (l : List (Bool × Bool)) (q : Bool) :
    targ l true q = !(targ l false q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rw [targ,targ,ih]
    cases (x && (y ^^ q)) <;> cases targ l false q <;> rfl

def aGain {n : Nat} (d : List (Word n)) (x : Word n)
    (l : List (Bool × Bool)) (ys : Word n) (q : Bool) (u : Bool) :=
  sign (pin d x l ys u q ^^ targ (l ++ ((bits x).zip (bits ys))) u q)

theorem pin_gain {n : Nat} (keep : Word n → Bool) (x : Word n)
    (l : List (Bool × Bool)) (ys : Word n) (q : Bool) :
    let d := (words n).filter keep
    (aGain d x l ys q false + aGain d x l ys q true)/2 = flag (keep x) := by
  intro d
  by_cases h : keep x = true
  · have hx : x ∈ d := List.mem_filter.mpr ⟨words_all x,h⟩
    simp only [aGain,pin_true d x hx,Bool.xor_self,sign,flag,h,ite_true,Bool.false_eq_true,ite_false]
    grind
  · have hx : x ∉ d := fun h' => h (List.mem_filter.mp h').2
    unfold aGain
    rw [pin_dump d x hx,pin_dump d x hx,anchor_flip]
    simp only [flag,h,Bool.false_xor]
    cases targ (l ++ ((bits x).zip (bits ys))) false q <;> simp [sign] <;> grind

def pinAverage {n : Nat} (d : List (Word n)) (dist : Source n)
    (l : List (Bool × Bool)) (ys : Word n) (q : Bool) :=
  total (words n) (fun x => ((aGain d x l ys q false + aGain d x l ys q true)/2)*dist.mass x)

theorem pin_success (l : List (Bool × Bool)) (ys : Word 63) (q : Bool) :
    9/10 ≤ pinAverage book (source 63 normal63) l ys q := by
  unfold pinAverage book
  simp only [show ∀ x : Word 63,
      (aGain ((words 63).filter pinKeep) x l ys q false +
       aGain ((words 63).filter pinKeep) x l ys q true)/2 = flag (pinKeep x) from
    fun x => pin_gain pinKeep x l ys q]
  exact pin_mass

/-- Label accounting, including the absorbing failure state. -/
abbrev Wire {n : Nat} (d : List (Word n)) :=
  Option ({x : Word n // x ∈ d} × Bool × Bool × Bool)

def bits3 (a b c : Bool) : Nat :=
  (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)

theorem bits3_lt (a b c : Bool) : bits3 a b c < 8 := by
  cases a <;> cases b <;> cases c <;> decide

theorem bits3_inj (a b c a' b' c' : Bool)
    (h : bits3 a b c = bits3 a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp [bits3] at h ⊢

def index {n : Nat} (d : List (Word n)) : Wire d → Fin (8*d.length+1)
  | none => ⟨0, Nat.zero_lt_succ _⟩
  | some (x,a,b,c) => ⟨8*d.idxOf x.val + bits3 a b c + 1, by
      have := List.idxOf_lt_length_of_mem x.property
      have := bits3_lt a b c
      omega⟩

theorem index_inj {n : Nat} (d : List (Word n)) : Function.Injective (index d) := by
  intro m m' hm
  have hf := congrArg Fin.val hm
  cases m with
  | none =>
    cases m' with
    | none => rfl
    | some t => obtain ⟨x,a,b,c⟩ := t; simp [index] at hf
  | some t =>
    obtain ⟨x,a,b,c⟩ := t
    cases m' with
    | none => simp [index] at hf
    | some t' =>
      obtain ⟨y,u,v,w⟩ := t'
      simp only [index] at hf
      have hx := bits3_lt a b c
      have hy := bits3_lt u v w
      have hi : d.idxOf x.val = d.idxOf y.val := by omega
      have hxy : x = y := by
        apply Subtype.ext
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem x.property)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem y.property)
        rw [← h1, ← h2]
        exact congrArg d.get (Fin.ext hi)
      obtain ⟨rfl,rfl,rfl⟩ := bits3_inj a b c u v w (by omega)
      rw [hxy]

theorem wire_fits {n : Nat} {d : List (Word n)} {k : Nat} (hm : 8*d.length+1 ≤ k) :
    ∃ encode : Wire d → Fin k, Function.Injective encode := by
  refine ⟨fun x => (index d x).castLE hm, ?_⟩
  intro x y h
  apply index_inj d
  exact Fin.ext (congrArg (@Fin.val k) h)

theorem pin30 : ∃ encode : Wire book → Fin (2^30), Function.Injective encode := by
  have hm : 8 * book.length + 1 ≤ 2^30 := by rw [pin_count]; decide
  exact wire_fits hm

end LateMask
