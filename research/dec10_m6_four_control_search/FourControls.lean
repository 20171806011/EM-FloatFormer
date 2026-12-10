import Std
namespace M6FourControls
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def bit (x i : Nat) := (x >>> i) % 2
def p7 (x : Nat) := bit x 0 ^^^ bit x 1 ^^^ bit x 2 ^^^ bit x 3 ^^^ bit x 4 ^^^ bit x 5 ^^^ bit x 6
def table : Nat → Nat
  | 0 => 0 | 1 => 5 | 2 => 7 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 4 | 9 => 7 | 10 => 3 | 11 => 1 | 12 => 2 | 13 => 1 | 14 => 1 | _ => 3

def word (x : Nat) := x + 128 * table (x % 16)
def routed (q : Nat) (w : Nat) :=
  let s := bit w 3
  bit w (if s=0 then 7 else 8) ^^^ (s * bit q 3) ^^^ p7 (w &&& q &&& 112)
def adaptiveQs := [15,23,31,39,47,71,79]
theorem route_all : adaptiveQs.all (fun q => (List.range 128).all (fun x => routed q (word x) == p7 (x &&& q))) = true := by decide

-- Filter cheap pair fits before processing the 3rd column.  There is no
-- externally supplied certificate or assumption about which pairs survive.
def xs := List.range 16
def affs := List.range 32
def fitsBit (i a x : Nat) : Bool := bit (table x) i == p7 ((x+16) &&& a)
def firstTwo (a b : Nat) := xs.filter fun x => fitsBit 0 a x && fitsBit 1 b x
def checkFit (a b : Nat) : Bool :=
  let S := firstTwo a b
  if S.length ≤ 7 then true else affs.all (fun c => decide ((S.filter (fitsBit 2 c)).length ≤ 7))
theorem cap_checked : affs.all (fun a => affs.all (checkFit a)) = true := by decide
theorem attained : ((firstTwo 28 31).filter (fitsBit 2 20)).length = 7 := by decide
theorem strict_half_control (a b c : Nat) (ha : a ∈ affs) (hb : b ∈ affs) (hc : c ∈ affs) :
    ((firstTwo a b).filter (fitsBit 2 c)).length ≤ 7 := by
  have hab : checkFit a b = true := List.all_eq_true.mp (List.all_eq_true.mp cap_checked a ha) b hb
  by_cases h : (firstTwo a b).length ≤ 7
  · exact Nat.le_trans (List.length_filter_le _ _) h
  · have pass : affs.all (fun k => decide (((firstTwo a b).filter (fitsBit 2 k)).length ≤ 7)) = true := by
      simpa [checkFit,h] using hab
    exact of_decide_eq_true (List.all_eq_true.mp pass c hc)

def triples := (List.range 10).flatMap fun i => (List.range 10).flatMap fun j =>
  ((List.range 10).filter fun k => decide (i < j ∧ j < k)).map fun k => 2^i + 2^j + 2^k

def rejects (q addr x y : Nat) := x < 128 ∧ y < 128 ∧
  (word x &&& addr) = (word y &&& addr) ∧ p7 (q &&& x) ≠ p7 (q &&& y)
def checkPairs (q : Nat) : List Nat → List (Nat × Nat) → Bool
  | [],[] => true
  | a::as,(x,y)::ps => decide (x<128) && decide (y<128) &&
       ((word x &&& a) == (word y &&& a)) && !(p7 (q &&& x) == p7 (q &&& y)) && checkPairs q as ps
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

theorem rejects_rule (q addr x y : Nat) (h : rejects q addr x y) :
  ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& addr) = p7 (q &&& z) := by
  rintro ⟨d,hd⟩
  obtain ⟨hx,hy,he,hn⟩ := h
  exact hn ((hd x hx).symm.trans ((congrArg d he).trans (hd y hy)))


def pairs23 : List (Nat × Nat) := [(8,16),(0,4),(0,4),(0,4),(0,4),(7,11),(2,6),(4,8),(0,2),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(9,11),(4,6),(1,3),(9,11),(4,6),(1,3),(1,11),(7,11),(5,7),(0,1),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(5,12),(10,11),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(0,16),(10,11),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(1,11),(10,11),(2,3),(6,12)]
theorem fixedFails23 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = p7 (23 &&& z) := by
  have checked : checkPairs 23 triples pairs23 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 23 _ _ checked a ha
  exact rejects_rule 23 a x y h

def pairs31 : List (Nat × Nat) := [(0,8),(0,4),(0,4),(0,4),(0,4),(0,8),(2,6),(1,9),(0,2),(0,2),(0,2),(0,2),(0,8),(4,6),(1,3),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(6,8),(4,6),(1,3),(0,2),(6,8),(4,6),(1,3),(6,8),(4,6),(1,3),(0,8),(1,9),(5,7),(0,1),(0,1),(0,1),(0,1),(0,8),(0,1),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(5,8),(0,1),(2,3),(0,1),(5,8),(0,1),(2,3),(5,8),(0,1),(2,3),(0,8),(4,9),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(3,8),(0,1),(2,3),(0,1),(3,8),(0,1),(2,3),(3,8),(0,1),(2,3),(0,8),(3,8),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(0,16),(10,11),(2,3),(0,1),(6,8),(0,1),(2,3),(6,8),(0,1),(2,3),(0,8),(3,8),(2,3),(6,8),(0,1),(2,3),(0,8),(3,8),(2,3),(0,8),(3,8),(2,3),(4,9)]
theorem fixedFails31 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = p7 (31 &&& z) := by
  have checked : checkPairs 31 triples pairs31 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 31 _ _ checked a ha
  exact rejects_rule 31 a x y h

def pairs39 : List (Nat × Nat) := [(24,32),(0,4),(0,4),(0,4),(0,4),(7,11),(2,6),(4,8),(0,2),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(9,11),(4,6),(1,3),(9,11),(4,6),(1,3),(1,11),(7,11),(5,7),(0,1),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(5,12),(10,11),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(16,32),(10,11),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(1,11),(10,11),(2,3),(6,12)]
theorem fixedFails39 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = p7 (39 &&& z) := by
  have checked : checkPairs 39 triples pairs39 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 39 _ _ checked a ha
  exact rejects_rule 39 a x y h

def pairs47 : List (Nat × Nat) := [(0,8),(0,4),(0,4),(0,4),(0,4),(0,8),(2,6),(1,9),(0,2),(0,2),(0,2),(0,2),(0,8),(4,6),(1,3),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(6,8),(4,6),(1,3),(0,2),(6,8),(4,6),(1,3),(6,8),(4,6),(1,3),(0,8),(1,9),(5,7),(0,1),(0,1),(0,1),(0,1),(0,8),(0,1),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(5,8),(0,1),(2,3),(0,1),(5,8),(0,1),(2,3),(5,8),(0,1),(2,3),(0,8),(4,9),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(3,8),(0,1),(2,3),(0,1),(3,8),(0,1),(2,3),(3,8),(0,1),(2,3),(0,8),(3,8),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(16,32),(10,11),(2,3),(0,1),(6,8),(0,1),(2,3),(6,8),(0,1),(2,3),(0,8),(3,8),(2,3),(6,8),(0,1),(2,3),(0,8),(3,8),(2,3),(0,8),(3,8),(2,3),(4,9)]
theorem fixedFails47 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = p7 (47 &&& z) := by
  have checked : checkPairs 47 triples pairs47 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 47 _ _ checked a ha
  exact rejects_rule 47 a x y h

def pairs71 : List (Nat × Nat) := [(56,64),(0,4),(0,4),(0,4),(0,4),(7,11),(2,6),(4,8),(0,2),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(9,11),(4,6),(1,3),(9,11),(4,6),(1,3),(1,11),(7,11),(5,7),(0,1),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(5,12),(10,11),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(48,64),(10,11),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(10,11),(0,1),(2,3),(1,11),(10,11),(2,3),(1,11),(10,11),(2,3),(6,12)]
theorem fixedFails71 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = p7 (71 &&& z) := by
  have checked : checkPairs 71 triples pairs71 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 71 _ _ checked a ha
  exact rejects_rule 71 a x y h

def pairs79 : List (Nat × Nat) := [(0,8),(0,4),(0,4),(0,4),(0,4),(0,8),(2,6),(1,9),(0,2),(0,2),(0,2),(0,2),(0,8),(4,6),(1,3),(0,2),(0,2),(0,2),(9,11),(4,6),(1,3),(0,2),(0,2),(6,8),(4,6),(1,3),(0,2),(6,8),(4,6),(1,3),(6,8),(4,6),(1,3),(0,8),(1,9),(5,7),(0,1),(0,1),(0,1),(0,1),(0,8),(0,1),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(5,8),(0,1),(2,3),(0,1),(5,8),(0,1),(2,3),(5,8),(0,1),(2,3),(0,8),(4,9),(2,3),(0,1),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(0,1),(3,8),(0,1),(2,3),(0,1),(3,8),(0,1),(2,3),(3,8),(0,1),(2,3),(0,8),(3,8),(2,3),(0,1),(0,1),(10,11),(0,1),(2,3),(0,1),(10,11),(0,1),(2,3),(10,11),(0,1),(2,3),(48,64),(10,11),(2,3),(0,1),(6,8),(0,1),(2,3),(6,8),(0,1),(2,3),(0,8),(3,8),(2,3),(6,8),(0,1),(2,3),(0,8),(3,8),(2,3),(0,8),(3,8),(2,3),(4,9)]
theorem fixedFails79 : ∀ a ∈ triples, ¬∃ d : Nat → Nat, ∀ z, z < 128 → d (word z &&& a) = p7 (79 &&& z) := by
  have checked : checkPairs 79 triples pairs79 = true := by decide
  intro a ha
  obtain ⟨x,y,h⟩ := check_sound 79 _ _ checked a ha
  exact rejects_rule 79 a x y h

#print axioms route_all
#print axioms strict_half_control
#print axioms attained
#print axioms fixedFails23
#print axioms fixedFails31
#print axioms fixedFails39
#print axioms fixedFails47
#print axioms fixedFails71
#print axioms fixedFails79
end M6FourControls
