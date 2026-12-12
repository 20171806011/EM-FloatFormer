import CoinBlock

noncomputable section
namespace Needle

variable {D : Device Tag} {t m j : ℕ} {d : Bool}

open Tag

def highTag : Tag → Bool
  | high => true
  | _ => false

def fixedTag (h : Bool) := if h then high else low

def probe (d : Bool) (m j : ℕ) (s : Tag) (b : Bool) :=
  let prior := if j = 0 then fixedTag (highTag s) else s
  if prior = fixedTag d then fixedTag d else
  if (j = 0 ∨ s = mid) ∧ b = d then
    (if j+1 = m then fixedTag d else mid)
  else fixedTag (!d)

def listen (d : Bool) (s : Tag) := endpoint (if s = mid then !d else highTag s)

/-- A public position in a block, measured before the next input bit. -/
structure Gate : Type where
  write : Tag → Bool → Tag
  read : Tag → ℝ
  valid : ∀ s, 0 ≤ read s ∧ read s ≤ 1

def gate (d : Bool) (m j : ℕ) : Gate where
  write := probe d m j
  read := listen d
  valid s := by cases s <;> cases d <;> norm_num [listen,endpoint,highTag]

def Ready (D : Device Tag) (t : ℕ) :=
  ∀ x : Word, x.length = t → out D x = endpoint (highTag (state D x))

def Wired (D : Device Tag) (t m : ℕ) (d : Bool) :=
  ∀ j < m, D.write (t+j) = probe d m j ∧ D.read (t+j+1) = listen d

def interim (d h : Bool) (m j : ℕ) (a : Bool) :=
  if h = d then fixedTag d else
  if a then (if j = m then fixedTag d else mid) else fixedTag (!d)

theorem first_gate (d : Bool) (m : ℕ) (s : Tag) (b : Bool) :
    probe d m 0 s b = interim d (highTag s) m 1 (b == d) := by
  cases d <;> cases s <;> cases b <;> simp [probe,interim,highTag,fixedTag]

theorem next_gate (d h a b : Bool) (u : 0 < j) (v : j < m) :
    probe d m j (interim d h m j a) b = interim d h m (j+1) (a && (b == d)) := by
  cases d <;> cases h <;> cases a <;> cases b <;>
    simp [probe,interim,fixedTag,ne_of_gt u,ne_of_lt v]

theorem run_gate (w : Wired D t m d) (x y : Word)
    (l : x.length = t) (u : 0 < y.length) (v : y.length ≤ m) :
    state D (x++y) = interim d (highTag (state D x)) m y.length (streak d y) := by
  induction y using List.reverseRecOn with
  | nil => simp at u
  | append_singleton y b ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at u v ⊢
    rw [← List.append_assoc,one_write,List.length_append,l,(w y.length (by omega)).1]
    by_cases p : y = []
    · subst y
      simpa [streak] using first_gate d m (state D x) b
    have e : 0 < y.length := List.length_pos_of_ne_nil p
    have s : streak d (y++[b]) = (streak d y && (b == d)) := by simp [streak]
    rw [ih e (by omega),s,next_gate d _ _ b e (by omega)]

theorem gate_out (w : Wired D t m d) (x y : Word)
    (l : x.length = t) (u : 0 < y.length) (v : y.length ≤ m) :
    out D (x++y) = listen d (interim d (highTag (state D x)) m y.length (streak d y)) := by
  rw [out,run_gate w x y l u v,List.length_append,l,
    show t+y.length = t+(y.length-1)+1 by omega,(w _ (by omega)).2]

theorem gate_interior (d h a : Bool) (v : j < m) :
    listen d (interim d h m j a) = endpoint h := by
  cases d <;> cases h <;> cases a <;>
    simp [listen,interim,fixedTag,highTag,ne_of_lt v]

theorem gate_end (d h a : Bool) (m : ℕ) :
    listen d (interim d h m m a) = (if a then endpoint d else endpoint h) ∧
    listen d (interim d h m m a) = endpoint (highTag (interim d h m m a)) := by
  cases d <;> cases h <;> cases a <;> simp [listen,interim,fixedTag,highTag]

theorem as_trial (w : Wired D t m d) (u : 0 < m) (r : Ready D t) :
    Trial D t m d ∧ Ready D (t+m) := by
  refine ⟨⟨fun x l => ⟨_,r x l⟩,?_,?_⟩,?_⟩
  · intro x y l k
    by_cases e : y = []
    · simp [e]
    rw [gate_out w _ _ l (List.length_pos_of_ne_nil e) k.le,gate_interior _ _ _ k,r x l]
  · intro x y l k
    rw [gate_out w _ _ l (by omega) k.le,k,(gate_end _ _ _ _).1,r x l]
  intro z l
  have h : (z.take t).length = t := by simp [l]
  have k : (z.drop t).length = m := by simp [l]
  have v := gate_out w _ _ h (by omega) k.le
  have q := run_gate w _ _ h (by omega) k.le
  rw [List.take_append_drop,k] at v q
  rw [v,q,(gate_end _ _ _ _).2]

end Needle

#print axioms Needle.first_gate
#print axioms Needle.next_gate
#print axioms Needle.run_gate
#print axioms Needle.gate_out
#print axioms Needle.gate_interior
#print axioms Needle.gate_end
#print axioms Needle.as_trial
