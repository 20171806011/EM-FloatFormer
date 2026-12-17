import Branch
namespace ScratchComposition
set_option maxHeartbeats 3000000

theorem unique_map {A B : Type} (l : List A) (f : A → B) (hl : l.Nodup)
    (hi : ∀ x ∈ l, ∀ z ∈ l, f x = f z → x = z) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      have hxa := hi x (by simp [hx]) a (by simp) he
      exact hl.1 (hxa ▸ hx)
    · apply ih hl.2
      exact fun x hx z hz => hi x (by simp [hx]) z (by simp [hz])

theorem fin_inj_count {m M : Nat} (c : Fin m → Fin M) (h : Function.Injective c) :
    m ≤ M := by
  have hs : (List.finRange m).map c ⊆ List.finRange M := fun y _ => List.mem_finRange y
  have hn := unique_map (List.finRange m) c (List.nodup_finRange m) (fun _ _ _ _ hh => h hh)
  simpa only [List.length_map,List.length_finRange] using hn.length_le_of_subset hs

/-- Same immutable old label, same discharged prefix, same precommit;
    choose a separate pad realization per candidate to freeze the reply. -/
theorem masked_fiber {Pad Y Query Answer : Type} {x M : Nat}
    (reply : Fin x → Pad → Y) (scratch : Fin x → Pad → Fin M)
    (asked : Fin x → Query → Answer) (endRun : Fin M → Y → Query → Answer)
    (allQueries : ∀ i j, (∀ q, asked i q = asked j q) → i=j)
    (valid : ∀ i z q, endRun (scratch i z) (reply i z) q = asked i q)
    (y0 : Y) (couple : ∀ i, ∃ z, reply i z = y0) :
    x ≤ M := by
  classical
  let code i := scratch i (Classical.choose (couple i))
  apply fin_inj_count code
  intro i j hij
  apply allQueries
  intro q
  have hi := valid i (Classical.choose (couple i)) q
  have hj := valid j (Classical.choose (couple j)) q
  rw [Classical.choose_spec (couple i)] at hi
  rw [Classical.choose_spec (couple j)] at hj
  change endRun (code i) y0 q = _ at hi
  change endRun (code j) y0 q = _ at hj
  rw [←hi,←hj,hij]

/-- Fix pads instead. An all-coordinate-correct decoder makes the values
    of the distinct precommitted reads an injection on the fiber. -/
theorem read_fiber {Query Answer : Type} {x Q k : Nat}
    (read : Fin x → Fin (Q^k))
    (asked : Fin x → Query → Answer) (endRun : Fin (Q^k) → Query → Answer)
    (allQueries : ∀ i j, (∀ q, asked i q = asked j q) → i=j)
    (valid : ∀ i q, endRun (read i) q = asked i q) :
    x ≤ Q^k := by
  apply fin_inj_count read
  intro i j hij
  apply allQueries
  intro q
  rw [←valid,←valid,hij]

def bits2 (x : Fin 4) (i : Bool) :=
  if i then x.val % 2 == 1 else x.val / 2 == 1

def maskedPair (x z : Fin 4) (i : Bool) := bits2 x i ^^ bits2 z i

theorem bits2_complete : ∀ (i j : Fin 4), (∀ z, bits2 i z = bits2 j z) → i=j := by
  decide +kernel

theorem paired_burst_floor {S : Nat} (take : Fin 4 → Fin 4 → Fin S)
    (finish : Fin S → (Bool → Bool) → Bool → Bool)
    (valid : ∀ x z i, finish (take x z) (maskedPair x z) i = bits2 x i) :
    4 ≤ S := by
  apply masked_fiber maskedPair take bits2 finish bits2_complete valid (fun _ => false)
  intro x
  refine ⟨x,?_⟩
  funext i
  unfold maskedPair
  cases bits2 x i <;> rfl

def tiny_decode (z r : Fin 4) (i : Bool) := bits2 z i ^^ bits2 r i

theorem paired_burst_realizes : ∀ (x z : Fin 4) (i : Bool),
    (bits2 z i ^^ maskedPair x z i) = bits2 x i := by decide +kernel

theorem masked_single (x z : Bool) : z ^^ (x ^^ z) = x := by cases x <;> cases z <;> decide

/-- If a later return is permitted to echo a plan tag chosen *after* the
    prior pad, that tag is the hidden second scratch bit. -/
theorem echoed_plan_is_second_scratch (a b firstPad secondPad : Bool) :
    ((a ^^ firstPad) ^^ firstPad, (b ^^ secondPad) ^^ secondPad) = (a,b) := by
  cases a <;> cases b <;> cases firstPad <;> cases secondPad <;> decide

end ScratchComposition
