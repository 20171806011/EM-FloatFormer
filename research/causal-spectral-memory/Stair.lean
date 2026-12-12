import Counters
import Trace
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
noncomputable section
open Finset
namespace Spectral

/-- A fixed deadline and a count diameter constraint at that deadline.
    Every prefix age is visible to some future test. -/
structure Deadline (M : Type) (T D : ℕ) where
  atAge : ℕ → M → ℕ → Prop
  step : M → ℕ → M
  zeros : ∀ t, t ≤ T → ∃ m, atAge t m 0
  ones : ∀ t, t ≤ T → ∃ m, atAge t m t
  carry : ∀ {t m x}, t < T → atAge t m x → ∀ b, b ≤ 1 → atAge (t+1) (step m b) (x+b)
  age : ∀ {t u m x y}, atAge t m x → atAge u m y → t = u
  span : ∀ {m x y}, atAge T m x → atAge T m y → x ≤ y + D
  tail : M
  beyond : ∀ {t m x}, atAge t m x → m ≠ tail

variable {M : Type} {T D : ℕ} (C : Deadline M T D)

def low (m : M) : ℕ := sInf {x | ∃ t, C.atAge t m x}

theorem low_min {t m x} (h : C.atAge t m x) : low C m ≤ x :=
  Nat.sInf_le (show x ∈ {y | ∃ s, C.atAge s m y} from ⟨t,h⟩)

theorem low_reached {t m x} (h : C.atAge t m x) : C.atAge t m (low C m) := by
  have he : {y | ∃ s, C.atAge s m y}.Nonempty := ⟨x,t,h⟩
  obtain ⟨s,hs⟩ := Nat.sInf_mem he
  rwa [C.age hs h] at hs

/-- Start p ones. Count a mark instead of spending one whenever the
    minimum equals p. The set contains only strictly earlier dates. -/
theorem stair_walk (p n : ℕ) (hn : p+n ≤ T) :
    ∃ (m : M) (x : ℕ) (S : Finset M), C.atAge (p+n) m x ∧ low C m ≤ p ∧
      (∀ a ∈ S, low C a = p ∧ ∃ t < p+n, C.atAge t a p) ∧
      S.card + x = p + n := by
  classical
  induction n with
  | zero =>
    obtain ⟨m,h⟩ := C.ones p (by omega)
    exact ⟨m,p,∅,h,low_min C h,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨m,x,S,h,hl,hS,hx⟩ := ih (by omega)
    have ht : p+n < T := by omega
    have carry (b : ℕ) (hb : b ≤ 1) : low C (C.step m b) ≤ low C m + b :=
      low_min C (C.carry ht (low_reached C h) b hb)
    have hm : m ∉ S := by
      intro he
      obtain ⟨_,t,hu,hh⟩ := hS m he
      exact (ne_of_lt hu) (C.age hh h)
    by_cases he : low C m = p
    · refine ⟨_,x+0,insert m S,C.carry ht h 0 (by omega),?_,?_,?_⟩
      · simpa [he] using carry 0 (by omega)
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨he,p+n,by omega,by simpa only [he] using low_reached C h⟩
        obtain ⟨he',t,hu,hh⟩ := hS a ha
        exact ⟨he',t,by omega,hh⟩
      · rw [card_insert_of_notMem hm]
        omega
    · refine ⟨_,x+1,S,C.carry ht h 1 (by omega),?_,?_,by omega⟩
      · have := carry 1 (by omega)
        omega
      · intro a ha
        obtain ⟨he',t,hu,hh⟩ := hS a ha
        exact ⟨he',t,by omega,hh⟩

theorem stair_marks (p : ℕ) (hp : p ≤ T) :
    ∃ S : Finset M, (∀ a ∈ S, low C a = p ∧ a ≠ C.tail) ∧ T+1-(p+D) ≤ S.card := by
  classical
  obtain ⟨m,x,S,h,hl,hS,hx⟩ := stair_walk C p (T-p) (by omega)
  have ht : p + (T-p) = T := by omega
  rw [ht] at h hS hx
  have hf := C.span h (low_reached C h)
  have hS' (a : M) (ha : a ∈ S) : low C a = p ∧ a ≠ C.tail := by
    obtain ⟨he,_,_,hh⟩ := hS a ha
    exact ⟨he,C.beyond hh⟩
  by_cases he : low C m = p
  · have hm : m ∉ S := by
      intro ha
      obtain ⟨_,t,hu,hh⟩ := hS m ha
      exact (ne_of_lt hu) (C.age hh h)
    refine ⟨insert m S,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨he,C.beyond h⟩
      exact hS' a ha
    · rw [card_insert_of_notMem hm]
      omega
  exact ⟨S,hS',by omega⟩


theorem zero_marks : ∃ S : Finset M, (∀ a ∈ S, low C a = 0 ∧ a ≠ C.tail) ∧
    S.card = T+1 := by
  classical
  choose f hf using fun t : Fin (T+1) => C.zeros t.val (Nat.le_of_lt_succ t.isLt)
  have hi : Function.Injective f := by
    intro i j he
    apply Fin.ext
    have hl := hf i
    rw [he] at hl
    exact C.age hl (hf j)
  refine ⟨univ.image f,?_,by rw [card_image_of_injective _ hi]; simp⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨Nat.eq_zero_of_le_zero (low_min C (hf i)),C.beyond (hf i)⟩

/- Full age ladder, including both the all-zero path and one name
    reserved for histories past the deadline. -/
include C in
theorem deadline_lower [Fintype M] :
    T+2+(T-D+1)*(T-D)/2 ≤ Fintype.card M := by
  classical
  obtain ⟨Z,hZ,cZ⟩ := zero_marks C
  let n := T-D
  have pick (i : ℕ) :
      ∃ S : Finset M, (∀ a ∈ S, low C a = n-i ∧ a ≠ C.tail) ∧
        (i < n → i+1 ≤ S.card) := by
    by_cases h : i < n
    · obtain ⟨S,hS,hs⟩ := stair_marks C (n-i) (by unfold n; omega)
      exact ⟨S,hS,fun _ => by unfold n at *; omega⟩
    exact ⟨∅,by simp,by omega⟩
  choose S hs hc using pick
  have hd : (↑(range n) : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj hne
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    apply Finset.disjoint_left.mpr
    intro m hm hn
    have := (hs i m hm).1.symm.trans (hs j m hn).1
    omega
  have dp : Disjoint (insert C.tail Z) ((range n).biUnion S) := by
    apply Finset.disjoint_left.mpr
    intro m hm hn
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hn
    obtain ⟨he,ht⟩ := hs i m hi'
    rcases mem_insert.mp hm with h|h
    · exact ht h
    have hz := (hZ m h).1
    have := mem_range.mp hi
    omega
  have hnt : C.tail ∉ Z := fun h => (hZ _ h).2 rfl
  have hz := card_le_univ ((insert C.tail Z) ∪ (range n).biUnion S)
  rw [card_union_of_disjoint dp, card_insert_of_notMem hnt, cZ, card_biUnion hd] at hz
  have hsum := sum_le_sum (s:=range n) (fun i hi => hc i (mem_range.mp hi))
  have he : (∑ i ∈ range n, (i+1)) = (n+1)*n/2 := by
    have he' := sum_range_id (n+1)
    rw [sum_range_succ', add_zero, Nat.add_sub_cancel] at he'
    exact he'
  rw [he] at hsum
  exact (Nat.add_le_add_left hsum (T+2)).trans hz


variable {A : Type}

section
variable (P : Machine Bool M A)
    (ageTest : ∀ v w, List.length v = T → T < List.length w →
      List.length w ≤ 2*T+1 → state P v ≠ state P w)
    (countTest : ∀ v w, List.length v = T → List.length w = T →
      state P v = state P w → v.count true ≤ w.count true + D)

include ageTest in
theorem deadline_order {v w : List Bool} (ht : v.length ≤ T+1) (hu : w.length ≤ T)
    (he : state P v = state P w) : v.length ≤ w.length := by
  by_contra! h
  let z := List.replicate (T-w.length) false
  have hz : z.length = T-w.length := by simp [z]
  exact ageTest (w++z) (v++z) (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
    (equal_future P he.symm z)

include ageTest countTest in
theorem exact_ladder_lower [Fintype M] :
    T+2+(T-D+1)*(T-D)/2 ≤ Fintype.card M := by
  apply deadline_lower (M:=M)
  refine {
    atAge := fun t m x => t ≤ T ∧ ∃ v, v.length = t ∧ state P v = m ∧ v.count true = x
    step := fun m b => P.step m (decide (b = 1))
    zeros := ?_
    ones := ?_
    carry := ?_
    age := ?_
    span := ?_
    tail := state P (List.replicate (T+1) false)
    beyond := ?_ }
  · intro t ht
    exact ⟨_,ht,List.replicate t false,by simp,rfl,List.count_eq_zero_of_not_mem (by simp)⟩
  · intro t ht
    exact ⟨_,ht,List.replicate t true,by simp,rfl,by simp⟩
  · rintro t m x ht ⟨_,v,hv,rfl,rfl⟩ b hb
    refine ⟨ht,v++[decide (b=1)],by simp [hv],?_,?_⟩
    · unfold state
      rw [advance_append]
      rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl|rfl <;> simp
  · rintro t u m x y ⟨ht,v,hv,h,_⟩ ⟨hu,w,hw,h',_⟩
    have h₁ := deadline_order P ageTest (by omega) (by omega) (h.trans h'.symm)
    have h₂ := deadline_order P ageTest (by omega) (by omega) (h'.trans h.symm)
    omega
  · rintro m x y ⟨_,v,hv,h,rfl⟩ ⟨_,w,hw,h',rfl⟩
    exact countTest v w hv hw (h.trans h'.symm)
  · rintro t m x ⟨ht,v,hv,h,_⟩ he
    have hn := deadline_order P ageTest (by simp) (by omega) (h.trans he).symm
    simp at hn
    omega

end


/-- Exact suffix-count implementation. The two natural coordinates are typed
    by the date and its unused error allowance. Nothing survives overflow. -/
def Ladder (T D : ℕ) := Option ((t : Fin (T+1)) × Fin (t.val-D+1))

instance (T D : ℕ) : Fintype (Ladder T D) := by
  unfold Ladder
  infer_instance

theorem stairs_sum (T D : ℕ) :
    (∑ t ∈ range (T+1), (t-D+1)) = T+1+(T-D+1)*(T-D)/2 := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih]
    by_cases h : t < D
    · have h1 : t-D = 0 := by omega
      have h2 : t+1-D = 0 := by omega
      rw [h1,h2]
    · have h1 : t+1-D = t-D+1 := by omega
      rw [h1]
      have he : (t-D+1+1)*(t-D+1) = (t-D+1)*(t-D) + 2*(t-D+1) := by ring
      rw [he]
      omega

theorem ladder_card (T D : ℕ) :
    Fintype.card (Ladder T D) = T+2+(T-D+1)*(T-D)/2 := by
  change Fintype.card (Option ((t : Fin (T+1)) × Fin (t.val-D+1))) = _
  rw [Fintype.card_option,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun t => t-D+1),stairs_sum]
  omega

def packLadder (T D t c : ℕ) : Ladder T D :=
  if ht : t ≤ T then
    if hc : c ≤ t-D then
      some ⟨⟨t,by omega⟩,⟨c,by simpa using Nat.lt_succ_of_le hc⟩⟩
    else none
  else none

def ladderNext (T D : ℕ) (m : Ladder T D) (b : Bool) : Ladder T D :=
  match m with
  | none => none
  | some ⟨t,c⟩ =>
    packLadder T D (t.val+1) (c.val + if t.val < D then 0 else b.toNat)

theorem ladder_update (T D t c x : ℕ) (b : Bool) (ht : t < T) (hc : c ≤ t-D)
    (hx : c ≤ x) (hxt : x ≤ t) (hxd : x ≤ c+D) :
    ∃ u ≤ t+1-D, u ≤ x+b.toNat ∧ x+b.toNat ≤ u+D ∧
      ladderNext T D (packLadder T D t c) b = packLadder T D (t+1) u := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  refine ⟨c + if t < D then 0 else b.toNat,?_,?_,?_,?_⟩
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · simp [packLadder,ht.le,hc,ladderNext]


def afterData (T D : ℕ) (v : List Bool) : Ladder T D :=
  v.foldl (ladderNext T D) (packLadder T D 0 0)

theorem exact_ladder_upper (T D : ℕ) (v : List Bool) (h : v.length ≤ T) :
    ∃ u ≤ v.length-D, u ≤ v.count true ∧ v.count true ≤ u+D ∧
      afterData T D v = packLadder T D v.length u := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨0,by simp,by simp,by simp,rfl⟩
  | append_singleton v b ih =>
    rw [List.length_append,List.length_singleton] at h
    obtain ⟨c,hc,hx,hxd,he⟩ := ih (by omega)
    have hxt : v.count true ≤ v.length := List.count_le_length
    have hu := ladder_update T D v.length c (v.count true) b h hc hx hxt hxd
    have hcount : (v++[b]).count true = v.count true + b.toNat := by cases b <;> simp
    unfold afterData at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,he,hcount,List.length_append,
      List.length_singleton]
    exact hu

theorem ladder_overflow (T D : ℕ) (v : List Bool) (h : T < v.length) :
    afterData T D v = none := by
  induction v using List.reverseRecOn with
  | nil => simp at h
  | append_singleton v b ih =>
    rw [List.length_append,List.length_singleton] at h
    have he : afterData T D (v++[b]) = ladderNext T D (afterData T D v) b := by
      simp [afterData]
    rw [he]
    by_cases ht : T < v.length
    · rw [ih ht]
      rfl
    obtain ⟨c,hc,_,_,hh⟩ := exact_ladder_upper T D v (by omega)
    rw [hh]
    have hv : v.length ≤ T := by omega
    have hnot : ¬ v.length+1 ≤ T := by omega
    simp [packLadder,hv,hc,ladderNext,hnot]
    rfl

end Spectral

#print axioms Spectral.low_min
#print axioms Spectral.low_reached
#print axioms Spectral.stair_walk
#print axioms Spectral.stair_marks
#print axioms Spectral.zero_marks
#print axioms Spectral.deadline_lower
#print axioms Spectral.deadline_order
#print axioms Spectral.exact_ladder_lower
#print axioms Spectral.stairs_sum
#print axioms Spectral.ladder_card
#print axioms Spectral.ladder_update
#print axioms Spectral.exact_ladder_upper
#print axioms Spectral.ladder_overflow
