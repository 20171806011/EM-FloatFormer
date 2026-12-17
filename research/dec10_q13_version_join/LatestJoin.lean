import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LatestJoin

abbrev Bits := Bool × Bool
abbrev Wire := Bool × Bool
abbrev ReplaySlot := Option Wire
abbrev OnceSlot := Option Bool

structure Snapshot where
  version : ℕ
  values : Bits
  deriving DecidableEq, Repr

/-- A legal probe returns whether the candidate epoch just completed; an
outer none means the probe is outside the admissible comparison. -/
abbrev Verdict := Option (Option Bits)

def replayVerdict (a : ReplaySlot) (r : Wire) : Verdict :=
  match a with
  | none => some none
  | some prev =>
    if prev.1 = r.1 then
      if prev.2 = r.2 then some none else none
    else if r.1 then some (some (prev.2,r.2)) else some (some (r.2,prev.2))

/-- Canonical one-shot lower-bound prefix: all occupied slots have L.
The compressed upper-bound buffer can also represent pending R with the
same code; the opposite side of the next legal packet is then implicit. -/
def onceVerdict (a : OnceSlot) (r : Wire) : Verdict :=
  if r.1 then some (a.map (fun v => (v,r.2))) else none

def Distinguishes {C : Type} (f : C → Wire → Verdict) : Prop :=
  ∀ a b, a ≠ b →
    ∃ p l r, f a p = some l ∧ f b p = some r ∧ l ≠ r

theorem replay_slots_separate : Distinguishes replayVerdict := by
  intro a b h
  rcases a with _ | ⟨sa,ba⟩ <;> rcases b with _ | ⟨sb,bb⟩
  · exact False.elim (h rfl)
  · cases sb <;> cases bb <;> decide
  · cases sa <;> cases ba <;> decide
  · cases sa <;> cases ba <;> cases sb <;> cases bb <;>
      first | exact False.elim (h rfl) | decide

theorem once_slots_separate : Distinguishes onceVerdict := by unfold Distinguishes; decide

/-- Positions are ordered highest-version first. Right summand commits
that very position; left retains its pending symbol and the older state. -/
def Shape (C : Type) : ℕ → Type _
  | 0 => Unit
  | n+1 => (C × Shape C n) ⊕ Bits

instance shapeFintype (C : Type) [Fintype C] (n : ℕ) : Fintype (Shape C n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := shapeFintype C n
    inferInstanceAs (Fintype ((C × Shape C n) ⊕ Bits))

def current {C : Type} : {n : ℕ} → Shape C n → Snapshot
  | 0, _ => ⟨0,(false,false)⟩
  | n+1, .inl p => current (n:=n) p.2
  | n+1, .inr v => ⟨n+1,v⟩

theorem current_bounded {C : Type} {n : ℕ} (s : Shape C n) :
    (current s).version ≤ n := by
  induction n with
  | zero => simp [current]
  | succ n ih =>
    change (C × Shape C n) ⊕ Bits at s
    cases s with
    | inl p => exact (ih p.2).trans (by omega)
    | inr v => simp [current]

def completes (e : ℕ) (old : Snapshot) (v : Option Bits) : Snapshot :=
  match v with
  | none => old
  | some xy => ⟨e,xy⟩

theorem completes_inj (e : ℕ) (s : Snapshot) (h : s.version < e) :
    Function.Injective (completes e s) := by
  intro a b he
  cases a <;> cases b
  · rfl
  · have hv := congrArg Snapshot.version he
    simp [completes] at hv
    omega
  · have hv := congrArg Snapshot.version he
    simp [completes] at hv
    omega
  · simp [completes] at he
    simpa using he

abbrev Probe := Option (ℕ × Wire)

/-- This tester only needs a one-packet legal suffix at a pending version.
It intentionally omits the safe stale-no-op branches, not used for counting. -/
def arrivalProbe {C : Type} (f : C → Wire → Verdict)
    : {n : ℕ} → Shape C n → ℕ → Wire → Option Snapshot
  | 0, _, _, _ => none
  | _n+1, .inr _, _, _ => none
  | n+1, .inl (slot, rest), e, p =>
    if e = n+1 then (f slot p).map (completes e (current rest))
    else arrivalProbe f rest e p

def observes {C : Type} (f : C → Wire → Verdict)
    {n : ℕ} (s : Shape C n) (p : Probe) : Option Snapshot :=
  match p with
  | none => some (current s)
  | some (e,r) => arrivalProbe f s e r

theorem probe_within {C : Type} (f : C → Wire → Verdict) {n : ℕ}
    (s : Shape C n) (e : ℕ) (r : Wire) (v : Snapshot)
    (h : arrivalProbe f s e r = some v) : e ≤ n := by
  induction n with
  | zero => simp [arrivalProbe] at h
  | succ n ih =>
    change (C × Shape C n) ⊕ Bits at s
    cases s with
    | inl p =>
      by_cases he : e=n+1
      · omega
      · have hl : arrivalProbe f p.2 e r = some v := by
          simpa [arrivalProbe,he] using h
        exact (ih p.2 hl).trans (by omega)
    | inr u => simp [arrivalProbe] at h

theorem profile_pair_distinguishable {C : Type} (f : C → Wire → Verdict)
    (hsep : Distinguishes f) {n : ℕ} (a b : Shape C n) (hne : a ≠ b) :
    ∃ probe l r, observes f a probe = some l ∧ observes f b probe = some r ∧ l ≠ r := by
  induction n with
  | zero => cases a; cases b; exact False.elim (hne rfl)
  | succ n ih =>
    change (C × Shape C n) ⊕ Bits at a b
    by_cases hc : current (n:=n+1) a = current (n:=n+1) b
    · cases a with
      | inr x =>
        cases b with
        | inr y =>
          have hxy : x = y := congrArg Snapshot.values hc
          exact False.elim (hne (by rw [hxy]))
        | inl y =>
          have hv := congrArg Snapshot.version hc
          simp only [current] at hv
          exact False.elim (by have := current_bounded y.2; omega)
      | inl x =>
        cases b with
        | inr y =>
          have hv := congrArg Snapshot.version hc
          simp only [current] at hv
          exact False.elim (by have := current_bounded x.2; omega)
        | inl y =>
          rcases x with ⟨c,l⟩
          rcases y with ⟨d,r⟩
          change current l = current r at hc
          by_cases hslot : c=d
          · subst d
            have hrl : l≠r := by intro e; exact hne (by rw [e])
            obtain ⟨p,u,v,hu,hv,hn⟩ := ih l r hrl
            cases p with
            | none =>
              simp only [observes, Option.some.injEq] at hu hv
              exact False.elim (hn (hu.symm.trans (hc.trans hv)))
            | some pr =>
              rcases pr with ⟨e,msg⟩
              have hb := probe_within f l e msg u hu
              have hh : e ≠ n+1 := by omega
              exact ⟨some (e,msg),u,v,by simpa [observes,arrivalProbe,hh] using hu,
                by simpa [observes,arrivalProbe,hh] using hv,hn⟩
          · obtain ⟨msg,u,v,hu,hv,hd⟩ := hsep c d hslot
            refine ⟨some (n+1,msg), completes (n+1) (current l) u,
              completes (n+1) (current l) v, ?_,?_,?_⟩
            · simp [observes,arrivalProbe,hu]
            · simp [observes,arrivalProbe,hv,hc]
            · exact fun he => hd (completes_inj _ _ (by have := current_bounded l; omega) he)
    · exact ⟨none,current (n:=n+1) a,current (n:=n+1) b,rfl,rfl,hc⟩

theorem durable_injective {C : Type} {M : Type*} {n : ℕ} (f : C → Wire → Verdict)
    (hsep : Distinguishes f) (encode : Shape C n → M) (answer : M → Probe → Snapshot)
    (ok : ∀ s p v, observes f s p = some v → answer (encode s) p = v) :
    Function.Injective encode := by
  intro a b he
  by_contra! hne
  obtain ⟨p,l,r,hl,hr,hneq⟩ := profile_pair_distinguishable f hsep a b hne
  exact hneq ((ok a p l hl).symm.trans ((congrArg (fun m => answer m p) he).trans (ok b p r hr)))

theorem min_states {C : Type} {M : Type*} [Fintype C] [Fintype M] {n : ℕ}
    (f : C → Wire → Verdict) (hsep : Distinguishes f)
    (encode : Shape C n → M) (answer : M → Probe → Snapshot)
    (ok : ∀ s p v, observes f s p = some v → answer (encode s) p = v) :
    Fintype.card (Shape C n) ≤ Fintype.card M :=
  Fintype.card_le_of_injective _ (durable_injective f hsep encode answer ok)

theorem shape_step {C : Type} [Fintype C] (n : ℕ) :
    Fintype.card (Shape C (n+1)) = Fintype.card C * Fintype.card (Shape C n) + 4 := by
  change Fintype.card ((C × Shape C n) ⊕ Bits) = _
  simp

theorem shape_replay (n : ℕ) : Fintype.card (Shape ReplaySlot n) + 1 = 2*5^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [shape_step, pow_succ]
    have hq : Fintype.card ReplaySlot = 5 := by decide
    rw [hq]
    omega

theorem shape_once (n : ℕ) : Fintype.card (Shape OnceSlot n) + 2 = 3^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [shape_step, pow_succ 3 (n+1)]
    have hq : Fintype.card OnceSlot = 3 := by decide
    rw [hq]
    omega

theorem min_replay_states {M : Type*} [Fintype M] {n : ℕ}
    (encode : Shape ReplaySlot n → M) (answer : M → Probe → Snapshot)
    (ok : ∀ s p v, observes replayVerdict s p = some v → answer (encode s) p = v) :
    2*5^n ≤ Fintype.card M + 1 := by
  rw [← shape_replay n]
  exact Nat.add_le_add_right (min_states _ replay_slots_separate encode answer ok) 1

theorem min_once_states {M : Type*} [Fintype M] {n : ℕ}
    (encode : Shape OnceSlot n → M) (answer : M → Probe → Snapshot)
    (ok : ∀ s p v, observes onceVerdict s p = some v → answer (encode s) p = v) :
    3^(n+1) ≤ Fintype.card M + 2 := by
  rw [← shape_once n]
  exact Nat.add_le_add_right (min_states _ once_slots_separate encode answer ok) 2

abbrev Seen := ℕ → Bool → Prop

def addSeen (seen : Seen) (t : ℕ) (side : Bool) : Seen :=
  fun v s => seen v s ∨ (v=t ∧ s=side)

def complete (seen : Seen) (v : ℕ) : Prop := seen v false ∧ seen v true

def latest (seen : Seen) (m : ℕ) : Prop :=
  (m = 0 ∨ complete seen m) ∧ ∀ v, complete seen v → v≤m

theorem complete_after (seen : Seen) (t v : ℕ) (side : Bool) :
    complete (addSeen seen t side) v ↔ complete seen v ∨ (v=t ∧ seen t (!side)) := by
  by_cases e : v=t
  · subst v
    cases side
    · simp [complete, addSeen]
    · simp [complete, addSeen]; tauto
  · simp [complete, addSeen, e]

theorem latest_unique (seen : Seen) (m n : ℕ) (hm : latest seen m) (hn : latest seen n) :
    m=n := by
  apply Nat.le_antisymm
  · rcases hm.1 with e | h
    · omega
    · exact hn.2 m h
  · rcases hn.1 with e | h
    · omega
    · exact hm.2 n h

theorem unchanged_latest (seen : Seen) (t m : ℕ) (side : Bool) (hm : latest seen m)
    (h : t≤m ∨ ¬seen t (!side)) :
    latest (addSeen seen t side) m := by
  constructor
  · exact hm.1.imp_right (fun h' => (complete_after ..).2 (Or.inl h'))
  · intro v hv
    rcases (complete_after seen t v side).1 hv with hc | ⟨e,hs⟩
    · exact hm.2 v hc
    · rcases h with ht | hnot
      · exact e ▸ ht
      · exact False.elim (hnot hs)

theorem commit_latest (seen : Seen) (t m : ℕ) (side : Bool) (hm : latest seen m)
    (h : m≤t) (hother : seen t (!side)) :
    latest (addSeen seen t side) t := by
  constructor
  · exact Or.inr ((complete_after seen t t side).2 (Or.inr ⟨rfl,hother⟩))
  · intro v hv
    rcases (complete_after seen t v side).1 hv with hc | ⟨e,_⟩
    · exact (hm.2 v hc).trans h
    · omega

theorem old_receipt_no_advance (seen : Seen) (t m : ℕ) (side : Bool)
    (h : t ≤ m) (hm : latest seen m) : latest (addSeen seen t side) m :=
  unchanged_latest seen t m side hm (Or.inl h)

theorem insertion_order_irrel (seen : Seen) (a b : ℕ) (s r : Bool) :
    addSeen (addSeen seen a s) b r = addSeen (addSeen seen b r) a s := by
  funext v d
  apply propext
  simp only [addSeen]
  tauto

theorem parity_change_exact : ∀ x y a b : Bool,
    (! (Bool.xor x y == Bool.xor a b)) = Bool.xor (! (x == a)) (! (y == b)) := by decide

abbrev Typed := ℕ × Wire

def versionPairA : List Typed := [(1,false,false),(1,true,false),(2,false,true),(2,true,false)]
def versionPairB : List Typed := [(2,false,false),(2,true,false),(1,false,true),(1,true,false)]

def pairAt (h : List Typed) (v : ℕ) : Option Bits := do
  let l ← h.find? (fun r => r.1 == v && !r.2.1)
  let r ← h.find? (fun r => r.1 == v && r.2.1)
  pure (l.2.2,r.2.2)

theorem invisible_version_exact :
    versionPairA.map Prod.snd = versionPairB.map Prod.snd ∧
    pairAt versionPairA 2 = some (true,false) ∧
    pairAt versionPairB 2 = some (false,false) := by decide

def stamp (tag : ℕ → K) (h : List Typed) : List (K × Wire) :=
  h.map (fun r => (tag r.1,r.2))

theorem colliding_tags_hide_binding {K : Type*} (tag : ℕ → K) (a b : ℕ) (h : tag a=tag b) :
    stamp tag [(a,false,false),(a,true,false),(b,false,true),(b,true,false)] =
    stamp tag [(b,false,false),(b,true,false),(a,false,true),(a,true,false)] := by
  simp [stamp,h]

def oneShotJoin (a : OnceSlot) (r : Wire) : Option Bits :=
  a.map (fun b => if r.1 then (b,r.2) else (r.2,b))

/-- Once-only certification makes the missing orientation recoverable
from any legal next packet, regardless of which side arrived first. -/
theorem one_shot_forget_side (a : ReplaySlot) (r : Wire)
    (hf : ∀ p, a = some p → p.1 ≠ r.1) :
    replayVerdict a r = some (oneShotJoin (a.map Prod.snd) r) := by
  cases a with
  | none => rfl
  | some p =>
    have hm : ¬p.1 = r.1 := hf p rfl
    simp only [replayVerdict, hm, ite_false]
    by_cases hr : r.1 <;> simp [oneShotJoin,hr]

theorem replay_min_bits {w b : ℕ} (write : Shape ReplaySlot w → (Fin b → Bool))
    (read : (Fin b → Bool) → Probe → Snapshot)
    (ok : ∀ s p v, observes replayVerdict s p = some v → read (write s) p = v) :
    2*5^w ≤ 2^b+1 := by
  simpa using min_replay_states write read ok

theorem once_min_bits {w b : ℕ} (write : Shape OnceSlot w → (Fin b → Bool))
    (read : (Fin b → Bool) → Probe → Snapshot)
    (ok : ∀ s p v, observes onceVerdict s p = some v → read (write s) p = v) :
    3^(w+1) ≤ 2^b+2 := by
  simpa using min_once_states write read ok

theorem equal_book_equal_version (seen seen' : Seen)
    (h : ∀ v d, seen v d ↔ seen' v d) (a b : ℕ)
    (ha : latest seen a) (hb : latest seen' b) : a=b := by
  have e : seen = seen' := by funext v d; exact propext (h v d)
  rw [← e] at hb
  exact latest_unique seen a b ha hb

/-- A missing-side oracle for an active epoch tells whether the incoming
side may be forwarded to a once-only joiner. -/
def missingSide (a : ReplaySlot) (s : Bool) : Bool :=
  match a with
  | none => true
  | some p => p.1 != s

def auditedOnceVerdict (a : ReplaySlot) (r : Wire) : Verdict :=
  if missingSide a r.1 then replayVerdict a r else some none

theorem audit_eliminates_valid_copy (a : ReplaySlot) (r : Wire)
    (v : Option Bits) (h : replayVerdict a r = some v) :
    auditedOnceVerdict a r = some v := by
  cases a with
  | none => exact h
  | some p =>
    by_cases e : p.1 = r.1
    · have hv : v = none := by
        by_cases hd : p.2 = r.2
        · simpa [replayVerdict,e,hd] using h.symm
        · simp [replayVerdict,e,hd] at h
      simp [auditedOnceVerdict,missingSide,e,hv]
    · simpa [auditedOnceVerdict,missingSide,e] using h

#print axioms replay_slots_separate
#print axioms once_slots_separate
#print axioms current_bounded
#print axioms completes_inj
#print axioms probe_within
#print axioms profile_pair_distinguishable
#print axioms durable_injective
#print axioms min_states
#print axioms shape_step
#print axioms shape_replay
#print axioms shape_once
#print axioms min_replay_states
#print axioms min_once_states
#print axioms complete_after
#print axioms latest_unique
#print axioms unchanged_latest
#print axioms commit_latest
#print axioms old_receipt_no_advance
#print axioms insertion_order_irrel
#print axioms parity_change_exact
#print axioms invisible_version_exact
#print axioms colliding_tags_hide_binding
#print axioms one_shot_forget_side
#print axioms replay_min_bits
#print axioms once_min_bits
#print axioms equal_book_equal_version

#print axioms audit_eliminates_valid_copy

end LatestJoin
