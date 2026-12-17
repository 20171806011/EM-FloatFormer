import OrderedADC

namespace M6.PairCacheUpper
open ThresholdLower

/-- The question bit arrives after encoding the pair. -/
def coordinate {D : Nat} (x : Fin D × Fin D) (question : Bool) : Fin D :=
  if question then x.2 else x.1

/-- The quotient chooses a block. It is used on the encoder side. -/
def block {g k : Nat} (positive : 0 < k) (u : Fin (g*k)) : Fin g :=
  ⟨u.val / k, (Nat.div_lt_iff_lt_mul positive).2 u.isLt⟩

private theorem inside {g b k offset : Nat} (hb : b < g) (hu : offset < k) :
    b * k + offset < g * k := by
  have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at h
  omega

/-- One shared message in an alphabet of g², independent of the later question. -/
def encode {g k : Nat} (positive : 0 < k) (x : Fin (g*k) × Fin (g*k)) :
    Fin (g*g) :=
  let a := block positive x.1
  let b := block positive x.2
  ⟨a.val * g + b.val, inside a.isLt b.isLt⟩

private def selected {g : Nat} (message : Fin (g*g)) (question : Bool) : Nat :=
  if question then message.val % g else message.val / g

theorem selected_encode {g k : Nat} (positive : 0 < k)
    (x : Fin (g*k) × Fin (g*k)) (question : Bool) :
    selected (encode positive x) question = (coordinate x question).val / k := by
  let a := block positive x.1
  let b := block positive x.2
  have hg : 0 < g := Nat.zero_lt_of_lt a.isLt
  cases question with
  | false =>
    change (a.val * g + b.val) / g = a.val
    rw [Nat.mul_comm a.val, Nat.mul_add_div hg, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  | true =>
    change (a.val * g + b.val) % g = b.val
    exact Nat.mul_add_mod_of_lt b.isLt

/-- Comparator circuit. Physical threshold words and emitted words both use
w bits. The public message, query, layer and control state index a fixed ROM. -/
def decoder (g k s T w : Nat) (message : Fin (g*g)) (question : Bool) :
    Reader (2^s) (Fin (2^w)) (Fin (2^w)) :=
  let b := selected message question
  let entry := fun v => M6Upper.state w (b * k + v)
  OrderedADC.certifyReader
    (M6Upper.toReader (M6Upper.converter T s) (M6Upper.state s 0)) k entry entry

def comparator {w D : Nat} (cut : Fin (2^w)) (input : Fin D) : Bool :=
  decide (cut.val ≤ input.val)

/-- Both late questions are answered by the same encoder. The decoder only
receives the held coordinate through w-bit threshold comparisons. -/
theorem shared_exact (g k s T w : Nat) (positive : 0 < k)
    (fits : k ≤ Capacity.capacity s T) (range : g*k ≤ 2^w)
    (x : Fin (g*k) × Fin (g*k)) (question : Bool) :
    (read (decoder g k s T w (encode positive x) question)
      comparator (coordinate x question) T).val = (coordinate x question).val := by
  let u := coordinate x question
  let b := selected (encode positive x) question
  let entry := fun v => M6Upper.state w (b * k + v)
  let digitizer := M6Upper.toReader (M6Upper.converter T s) (M6Upper.state s 0)
  have hb : b = u.val / k := selected_encode positive x question
  have inRange : b < g := hb ▸ (Nat.div_lt_iff_lt_mul positive).2 u.isLt
  have entryVal (v : Nat) (hv : v < k) : (entry v).val = b*k + v :=
    M6Upper.state_val (Nat.lt_of_lt_of_le (inside inRange hv) range)
  have decomp : b*k + u.val % k = u.val := hb ▸ Nat.div_add_mod' u.val k
  have valid : u.val % k < k := Nat.mod_lt _ positive
  have calibration (c : Nat) (_ : 0 < c) (hc : c < k) :
      comparator (entry c) u = M6Upper.atLeast c (u.val % k) := by
    simp only [comparator, M6Upper.atLeast, entryVal c hc]
    by_cases h : c ≤ u.val % k
    · simp [h, show b*k+c ≤ u.val by omega]
    · simp [h, show ¬ b*k+c ≤ u.val by omega]
  change (read (OrderedADC.certifyReader digitizer k entry entry) comparator u T).val = u.val
  rw [OrderedADC.read_physical digitizer entry entry comparator
    (fun z : Fin (g*k) => z.val % k) u valid calibration]
  have digit : read digitizer M6Upper.atLeast (u.val % k) T = u.val % k := by
    rw [show digitizer = M6Upper.toReader (M6Upper.converter T s) (M6Upper.state s 0) by rfl,
      M6Upper.toReader_correct]
    exact M6Upper.converter_correct T s _ (Nat.lt_of_lt_of_le valid fits)
  rw [digit, entryVal _ valid, decomp]

#print axioms selected_encode
#print axioms shared_exact

end M6.PairCacheUpper
