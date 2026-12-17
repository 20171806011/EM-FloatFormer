import Cut
/- Affine positive filtering with genuinely disjoint response images.
   Different histories cannot be repaired by an injective common read. -/
namespace CausalAtlas
set_option maxHeartbeats 1800000

def pulse (L U a : Rat) (e : Bool) (p : Rat) : Rat :=
  a*p+(1-a)*(if e then U else L)

theorem pulse_injective (L U a : Rat) (e : Bool) (ha : a≠0) (p q : Rat)
    (h : pulse L U a e p=pulse L U a e q) : p=q := by
  unfold pulse at h
  grind

theorem pulse_trap (L U a p : Rat) (hp : L≤p ∧ p≤U)
    (ha : 0≤a ∧ a≤1) (e : Bool) :
    L≤pulse L U a e p ∧ pulse L U a e p≤U := by
  cases e
  all_goals
    simp only [pulse,Bool.false_eq_true,ite_false,ite_true]
    have k1 := Rat.mul_le_mul_of_nonneg_left hp.1 ha.1
    have k2 := Rat.mul_le_mul_of_nonneg_left hp.2 ha.1
    have k3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hp.1 hp.2)
      (show 0≤1-a by grind)
    grind

theorem pulse_gap (L U a p q : Rat) (hp : p≤U) (hq : L≤q)
    (ha : 0≤a) :
    (1-2*a)*(U-L)≤pulse L U a true q-pulse L U a false p := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hp ha
  have h2 := Rat.mul_le_mul_of_nonneg_left hq ha
  simp only [pulse,ite_true,ite_false,Bool.false_eq_true]
  grind

def historyState (L U a init : Rat) : List Bool → Rat
  | [] => init
  | e::trail => pulse L U a e (historyState L U a init trail)

theorem history_trap (L U a init : Rat) (hp : L≤init ∧ init≤U)
    (ha : 0≤a ∧ a≤1) (w : List Bool) :
    L≤historyState L U a init w ∧ historyState L U a init w≤U := by
  induction w with
  | nil => exact hp
  | cons e w ih => exact pulse_trap _ _ _ _ ih ha e

theorem same_length_state (L U a init : Rat) (hp : L≤init ∧ init≤U)
    (hLU : L<U) (ha : 0<a ∧ 2*a<1) (s t : List Bool)
    (hn : s.length=t.length) (he : historyState L U a init s=historyState L U a init t) :
    s=t := by
  have ha1 : 0≤a ∧ a≤1 := by grind
  induction s generalizing t with
  | nil => simpa using hn.symm
  | cons e s ih =>
    cases t with
    | nil => simp at hn
    | cons f t =>
      have hh : e=f := by
        by_cases hs : e=f
        · exact hs
        cases e <;> cases f <;> try contradiction
        · have hgap := pulse_gap L U a _ _ (history_trap L U a init hp ha1 s).2
            (history_trap L U a init hp ha1 t).1 ha1.1
          simp only [historyState] at he
          have hm := Rat.mul_pos (show 0<1-2*a by grind) (show 0<U-L by grind)
          grind
        · have hgap := pulse_gap L U a _ _ (history_trap L U a init hp ha1 t).2
            (history_trap L U a init hp ha1 s).1 ha1.1
          simp only [historyState] at he
          have hm := Rat.mul_pos (show 0<1-2*a by grind) (show 0<U-L by grind)
          grind
      have h' := pulse_injective L U a e (by grind) _ _
        (by simpa [historyState,hh] using he)
      have e' : s=t := ih t (by simpa using hn) h'
      rw [hh,e']

theorem suffix_scale (L U a p q : Rat) (w : List Bool) :
    historyState L U a p w-historyState L U a q w = a^w.length*(p-q) := by
  induction w with
  | nil => simp [historyState]
  | cons e w ih =>
    simp only [historyState,List.length_cons,Rat.pow_succ]
    unfold pulse
    grind

theorem no_shared_prediction (x y c eps : Rat)
    (hx : c-eps≤x) (hy : y≤c+eps) (h : 2*eps<y-x) : False := by grind

variable {L A E : Type}

def walk (choose : L → A) (next : L → E → L) (F : A → E → Rat → Rat) :
    L → Rat → List E → L × Rat
  | z,p,[] => (z,p)
  | z,p,e::w => walk choose next F (next z e) (F (choose z) e p) w

theorem paired_walk (choose : L → A) (next : L → E → L) (F : A → E → Rat → Rat)
    (normal : ∀ a e p q, F a e p=F a e q → p=q)
    (w : List E) (z : L) (p q : Rat) (h : p≠q) :
    (walk choose next F z p w).1=(walk choose next F z q w).1 ∧
    (walk choose next F z p w).2≠(walk choose next F z q w).2 := by
  induction w generalizing z p q with
  | nil => exact ⟨rfl,h⟩
  | cons e w ih => exact ih _ _ _ (fun he => h (normal _ _ _ _ he))

theorem paid_separation (choose : L → A) (next : L → E → L) (F : A → E → Rat → Rat)
    (normal : ∀ a e p q, F a e p=F a e q → p=q)
    (w : List E) (z : L) (p q : Rat) (s : L → Rat) (h : p≠q)
    (goal : Rat → Rat) (hg : ∀ a b, goal a=goal b→a=b)
    (h₁ : s (walk choose next F z p w).1=goal (walk choose next F z p w).2)
    (h₂ : s (walk choose next F z q w).1=goal (walk choose next F z q w).2) :
    False := by
  have hx := paired_walk choose next F normal w z p q h
  apply hx.2
  apply hg
  exact h₁.symm.trans ((congrArg s hx.1).trans h₂)

end CausalAtlas
