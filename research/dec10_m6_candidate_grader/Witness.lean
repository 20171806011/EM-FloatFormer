import Std
namespace M6Witness
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def bit (x i : Nat) := (x >>> i) % 2
def parity7 (x : Nat) := bit x 0 ^^^ bit x 1 ^^^ bit x 2 ^^^ bit x 3 ^^^ bit x 4 ^^^ bit x 5 ^^^ bit x 6
def qval (q x : Nat) := parity7 (q &&& x)
def ctrl (x : Nat) := bit x 0 + 2 * bit x 1 + 4 * bit x 3
def corr : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 0 | 5 => 3 | 6 => 1 | _ => 2
def word (x : Nat) := x + 128 * (qval 85 x ^^^ bit (corr (ctrl x)) 0)
                        + 256 * (qval 102 x ^^^ bit (corr (ctrl x)) 1) + 512 * qval 120 x
-- Root physical cell 3, then at most two remaining addressed bits.
def read79 (w : Nat) :=
  if bit w 3 = 0 then bit w 4 ^^^ bit w 7 else 1 ^^^ bit w 5 ^^^ bit w 8
def read127 (w : Nat) :=
  if bit w 3 = 0 then bit w 5 ^^^ bit w 7 else 1 ^^^ bit w 4 ^^^ bit w 8

theorem switches79 : (List.range 128).all (fun x => read79 (word x) == qval 79 x) = true := by decide
theorem switches127 : (List.range 128).all (fun x => read127 (word x) == qval 127 x) = true := by decide

def triples := (List.range 10).flatMap fun i => (List.range 10).flatMap fun j =>
  ((List.range 10).filter fun k => decide (i < j ∧ j < k)).map fun k => 2^i + 2^j + 2^k

def rejects (q addr x y : Nat) := x < 128 ∧ y < 128 ∧
  (word x &&& addr) = (word y &&& addr) ∧ qval q x ≠ qval q y

theorem rejects_rule (q addr x y : Nat) (h : rejects q addr x y) :
  ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& addr) = qval q z := by
  rintro ⟨d,hd⟩
  obtain ⟨hx,hy,he,hn⟩ := h
  exact hn ((hd x hx).symm.trans ((congrArg d he).trans (hd y hy)))

def checkPairs (q : Nat) : List Nat → List (Nat × Nat) → Bool
  | [],[] => true
  | a::as,(x,y)::ps => decide (x<128) && decide (y<128) &&
       ((word x &&& a) == (word y &&& a)) && !(qval q x == qval q y) && checkPairs q as ps
  | _,_ => false

theorem check_sound (q : Nat) (aa : List Nat) (ps : List (Nat × Nat)) (h : checkPairs q aa ps = true) :
  ∀ a ∈ aa, ∃ x y, rejects q a x y := by
  induction aa generalizing ps with
  | nil => simp
  | cons a as ih =>
    cases ps with
    | nil => simp [checkPairs] at h
    | cons p ps =>
      rcases p with ⟨x,y⟩
      simp [checkPairs, Bool.and_eq_true] at h
      intro a' ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact ⟨x,y,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2⟩
      · exact ih ps h.2 a' hm

def pairs79 : List (Nat × Nat) := [(0,8),(0,4),(0,4),(0,4),(0,4),(0,8),(0,8),(0,4),(0,2),(0,2),(0,2),(0,2),(0,8),(0,2),(0,2),(0,2),(0,2),(0,2),(4,16),(0,2),(0,2),(0,2),(0,2),(6,8),(0,2),(0,2),(0,2),(6,8),(0,2),(0,2),(6,8),(0,2),(0,2),(0,8),(15,17),(0,2),(0,1),(0,1),(0,1),(0,1),(0,8),(0,8),(0,1),(0,1),(0,1),(0,1),(8,9),(20,32),(0,1),(0,1),(0,1),(5,8),(5,8),(0,1),(0,1),(5,8),(5,8),(0,1),(5,8),(5,8),(0,1),(5,8),(8,9),(13,16),(0,1),(0,1),(0,1),(8,9),(0,2),(0,1),(0,1),(0,1),(3,8),(0,2),(0,1),(0,1),(3,8),(0,2),(0,1),(3,8),(0,2),(0,1),(0,8),(8,9),(0,2),(0,1),(0,1),(8,9),(0,2),(0,1),(0,1),(8,9),(0,2),(0,1),(8,9),(0,2),(0,1),(7,16),(8,9),(0,2),(0,1),(6,8),(0,2),(0,1),(6,8),(0,2),(0,1),(5,8),(8,9),(0,2),(6,8),(0,2),(0,1),(5,8),(8,9),(0,2),(5,8),(8,9),(0,2),(13,16)]
theorem fixedFails79 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = qval 79 z := by
  have checked : checkPairs 79 triples pairs79 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 79 _ _ checked a ha
  exact rejects_rule 79 a x y h

def pairs127 : List (Nat × Nat) := [(0,8),(0,4),(0,4),(0,4),(0,4),(0,8),(0,8),(0,4),(0,2),(0,2),(0,2),(0,2),(0,8),(0,2),(0,2),(0,2),(0,2),(0,2),(20,32),(0,2),(0,2),(0,2),(0,2),(6,8),(0,2),(0,2),(0,2),(6,8),(0,2),(0,2),(6,8),(0,2),(0,2),(0,8),(12,16),(0,2),(0,1),(0,1),(0,1),(0,1),(0,8),(0,8),(0,1),(0,1),(0,1),(0,1),(8,9),(5,16),(0,1),(0,1),(0,1),(5,8),(5,8),(0,1),(0,1),(5,8),(5,8),(0,1),(5,8),(5,8),(0,1),(5,8),(8,9),(14,18),(0,1),(0,1),(0,1),(8,9),(0,2),(0,1),(0,1),(0,1),(3,8),(0,2),(0,1),(0,1),(3,8),(0,2),(0,1),(3,8),(0,2),(0,1),(0,8),(8,9),(0,2),(0,1),(0,1),(8,9),(0,2),(0,1),(0,1),(8,9),(0,2),(0,1),(8,9),(0,2),(0,1),(13,24),(8,9),(0,2),(0,1),(6,8),(0,2),(0,1),(6,8),(0,2),(0,1),(5,8),(8,9),(0,2),(6,8),(0,2),(0,1),(5,8),(8,9),(0,2),(5,8),(8,9),(0,2),(14,18)]
theorem fixedFails127 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = qval 127 z := by
  have checked : checkPairs 127 triples pairs127 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 127 _ _ checked a ha
  exact rejects_rule 127 a x y h

#print axioms switches79
#print axioms switches127
#print axioms fixedFails79
#print axioms fixedFails127
end M6Witness
