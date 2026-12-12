import Overlay
namespace Weave
open TapeGap
noncomputable section
variable {U : Type} {d m g n : ℕ} {F : Word → Bool}

/-- No later path reaches the flag within the chosen guard block. -/
def Guard (e : Core U m F) (g : ℕ) :=
  ∀ x y : Word, x.length=m → y.length=g → walk e.D e.s x≠e.A →
    walk e.D e.s (x++y)≠e.A

variable (e : Core U m F)

def run (e : Core U m F) (v : Store U d) := trace (alarm e.D e.A) v

theorem concatenate (v : Store U d) (a b : List Bool) (x y : Word) (eq : x.length=a.length) :
    run e v (a++b) (x++y)=run e (run e v a x) b y := trace_cat _ _ _ _ _ _ eq

theorem sink (t : List Bool) (x : Word) : run e (none : Store U d) t x=none := by
  induction t generalizing x with
  | nil => rfl
  | cons a t ih => cases x with
    | nil => rfl
    | cons b x => exact ih x

variable {v : Queue U d} {t : List Bool} {x : Word}

theorem latched (a : Letter) (z : Queue U d) :
    awake e.A z → awake e.A (rotateOne e.D z a) := stays e.D e.A e.stable z a

theorem persists (z : Queue U d) (x : Word) (p : awake e.A z) :
    awake e.A (walk (rotateOne e.D) z x) := by
  induction x generalizing z with
  | nil => exact p
  | cons a x ih => exact ih _ (latched e a z p)

theorem possible (v : Queue U d) (eq : x.length=t.length) :
    run e (some v) t x=none ∨ run e (some v) t x=some (walk (rotateOne e.D) v x) := by
  induction t generalizing v x with
  | nil => simp at eq;subst x;exact Or.inr rfl
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons a x =>
      change run e (alarm e.D e.A b (some v) a) t x=none ∨ _
      have f := ih (rotateOne e.D v a) (Nat.succ.inj eq : x.length=t.length)
      by_cases q : b=true ∧ awake e.A v
      · left;rw [show alarm e.D e.A b (some v) a=none by simp [alarm,q],sink]
      · change _ ∨ run e (alarm e.D e.A b (some v) a) t x=_
        rw [show alarm e.D e.A b (some v) a=some (rotateOne e.D v a) by simp [alarm,q]]
        exact f

theorem clean (eq : x.length=t.length)
    (off : true∉t ∨ ¬awake e.A (walk (rotateOne e.D) v x)) :
    run e (some v) t x=some (walk (rotateOne e.D) v x) := by
  induction t generalizing v x with
  | nil => simp at eq;subst x;rfl
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons a x =>
      have stay : ¬(b=true ∧ awake e.A v) := by
        rintro ⟨rfl,h⟩
        rcases off with no|no
        · exact no List.mem_cons_self
        · exact no (persists e _ _ h)
      change run e (alarm e.D e.A b (some v) a) t x=_
      rw [show alarm e.D e.A b (some v) a=some (rotateOne e.D v a) by simp [alarm,stay]]
      apply ih (Nat.succ.inj eq)
      exact off.imp_left (fun f h => f (List.mem_cons_of_mem _ h))

theorem killed (eq : x.length=t.length) (hit : true∈t) (on : awake e.A v) :
    run e (some v) t x=none := by
  induction t generalizing v x with
  | nil => cases hit
  | cons b t ih =>
    cases x with
    | nil => simp at eq
    | cons a x =>
      change run e (alarm e.D e.A b (some v) a) t x=_
      cases b with
      | true =>
        rw [show alarm e.D e.A true (some v) a=none by simp [alarm,on],sink]
      | false =>
        rw [show alarm e.D e.A false (some v) a=some (rotateOne e.D v a) by simp [alarm]]
        exact ih (Nat.succ.inj eq) (by simpa using hit) (latched e a v on)

theorem still_quiet (safe : Guard e g) (xs ys : Rows d) (lx : xs.length=m) (ly : ys.length=g)
    (no : ¬ awake e.A (pop (d:=d) e (serial xs))) :
    ¬ awake e.A (pop (d:=d) e (serial (xs++ys))) := by
  rintro ⟨i,h⟩
  rw [profile,col_cat] at h
  exact safe _ _ (by rw [col_len,lx]) (by rw [col_len,ly])
    (fun p => no ⟨i,(profile e xs i).trans p⟩) h

theorem resets (safe : Guard e g) (xs ys : Rows d) (lx : xs.length=m) (ly : ys.length=g)
    (a b : List Bool) (la : a.length=m*d) (lb : b.length=g*d) (hit : true∈b) :
    run e (some (seed (d:=d) e)) (a++b) (serial (xs++ys))=
      walk (cold e) (filterIn (d:=d) e (serial xs)) (serial ys) := by
  classical
  have e1 : (serial xs).length=a.length := by rw [serial_len,lx,la]
  have e2 : (serial ys).length=b.length := by rw [serial_len,ly,lb]
  unfold filterIn
  split
  · rename_i yes
    rw [serial_cat,concatenate _ _ _ _ _ _ e1,hold (D:=cold e) (a:=none) (fun _ => rfl)]
    rcases possible e (seed (d:=d) e) e1 with s|s
    · rw [s,sink]
    · rw [s]; exact killed e e2 hit yes
  · rename_i no
    have eq : (serial (xs++ys)).length=(a++b).length := by simp [serial_cat,e1,e2]
    rw [clean e eq (Or.inr (still_quiet e safe xs ys lx ly no)),serial_cat,walk_join,cold,stable,pop]

theorem shared_win (safe : Guard e g)
    (a b c : List Bool) (la : a.length=m*d) (lb : b.length=g*d) (lc : c.length=n*d)
    (hit : true∈b) (off : true∉c) :
    Solves d (m+g+n) F (fun w => test e.out (run e (some (seed (d:=d) e)) ((a++b)++c) w)) := by
  intro ws l
  obtain ⟨x,v,lx,rfl⟩ := factor (by omega : m≤ws.length)
  rw [List.length_append] at l
  obtain ⟨y,z,ly,rfl⟩ := factor (by omega : g≤v.length)
  rw [List.length_append] at l
  have lz : z.length=n := by omega
  have ez : (serial z).length=c.length := by rw [serial_len,lz,lc]
  have run_off (q : Store U d) : run e q c (serial z)=walk (cold e) q (serial z) := by
    cases q with
    | none => rw [sink,hold (D:=cold e) (a:=none) (fun _ => rfl)]
    | some v => rw [clean e ez (Or.inl off),cold,stable]
  dsimp only
  rw [←List.append_assoc,serial_cat,concatenate _ _ _ _ _ _ (by
      rw [serial_cat,List.length_append,serial_len,serial_len,lx,ly,List.length_append,la,lb]),
    resets e safe x y lx ly a b la lb hit,run_off,←walk_join,←serial_cat,List.append_assoc]
  exact at_checkpoint e _ _ lx

#print axioms concatenate
#print axioms sink
#print axioms latched
#print axioms persists
#print axioms possible
#print axioms clean
#print axioms killed
#print axioms still_quiet
#print axioms resets
#print axioms shared_win
end
end Weave
