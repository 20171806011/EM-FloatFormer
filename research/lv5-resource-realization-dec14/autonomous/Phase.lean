import Shift
namespace AutonomousHorizon
set_option maxHeartbeats 3000000

inductive Reach {S : Type} (E : S → S → Prop) : Nat → S → S → Prop
  | base (x : S) : Reach E 0 x x
  | extend {n x y z} : Reach E n x y → E y z → Reach E (n+1) x z

theorem reach_cat {S : Type} {E : S → S → Prop} {i j : Nat} {x y z : S}
    (h : Reach E i x y) (q : Reach E j y z) : Reach E (i+j) x z := by
  induction q with
  | base _ => exact h
  | extend _ e ih => exact Reach.extend (ih h) e

theorem reach_nonempty {S : Type} {E : S → S → Prop}
    (serial : ∀ s, ∃ a, E s a) (i : Nat) (x : S) :
    ∃ y, Reach E i x y := by
  induction i with
  | zero => exact ⟨x,Reach.base x⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := serial y
    exact ⟨z,Reach.extend hy hz⟩

def pulse (b : Bool) (m t : Nat) := b ^^ (t % m == 0)

def polarity (u : Fin 10) := (u.val/5 == 1)
def phase (u : Fin 10) := u.val%5

def futurePulse (u : Fin 10) (k : Nat) := pulse (polarity u) 5 (phase u+k)

theorem phase_signature : ∀ (x y : Fin 10),
    (∀ k : Fin 5, futurePulse x k = futurePulse y k) → x=y := by
  decide +kernel

/-- Distinct future predictions at differently aged prefixes are incompatible
    in one homogeneous state, even with stochastic edges of positive mass. -/
theorem phase10_floor {M : Nat} (E : Fin M → Fin M → Prop)
    (I : Bool → Fin M → Prop) (serial : ∀ s, ∃ a, E s a)
    (initial : ∀ b, ∃ s, I b s) (out : Fin M → Bool)
    (ok : ∀ b t x y, I b x → Reach E t x y → out y = pulse b 5 t) :
    10 ≤ M := by
  classical
  have hroot (u : Fin 10) : ∃ s, ∃ x, I (polarity u) x ∧ Reach E (phase u) x s := by
    obtain ⟨x,hx⟩ := initial (polarity u)
    obtain ⟨s,hs⟩ := reach_nonempty serial (phase u) x
    exact ⟨s,x,hx,hs⟩
  let c (u : Fin 10) := Classical.choose (hroot u)
  apply fin_inj_bound c
  intro u v huv
  apply phase_signature
  intro k
  obtain ⟨x,hx,hp⟩ := Classical.choose_spec (hroot u)
  obtain ⟨y,hy,hq⟩ := Classical.choose_spec (hroot v)
  obtain ⟨z,hz⟩ := reach_nonempty serial k.val (c u)
  change Reach E (phase u) x (c u) at hp
  change Reach E (phase v) y (c v) at hq
  rw [huv] at hz hp
  have hu := ok (polarity u) _ x z hx (reach_cat hp hz)
  have hv := ok (polarity v) _ y z hy (reach_cat hq hz)
  unfold futurePulse
  exact hu.symm.trans hv

def tick (s : Fin 10) : Fin 10 :=
  ⟨s.val/5*5+(s.val+1)%5, by omega⟩

def tickIn (b : Bool) : Fin 10 := if b then 5 else 0
def tickOut (s : Fin 10) := pulse (polarity s) 5 (phase s)

theorem tick_phase (s : Fin 10) : phase (tick s) = (phase s+1)%5 ∧ polarity (tick s) = polarity s := by
  change (s.val/5*5+(s.val+1)%5)%5 = (s.val%5+1)%5 ∧
    ((s.val/5*5+(s.val+1)%5)/5 == 1) = (s.val/5 == 1)
  constructor
  · omega
  · have hh : (s.val / 5 * 5 + (s.val + 1) % 5) / 5 = s.val / 5 := by omega
    rw [hh]

theorem tick_loop (t : Nat) (b : Bool) : phase (walk tick t (tickIn b)) = t%5 ∧
    polarity (walk tick t (tickIn b)) = b := by
  induction t with
  | zero => cases b <;> decide
  | succ t ht =>
    rw [walk]
    obtain ⟨hp,hb⟩ := tick_phase (walk tick t (tickIn b))
    constructor
    · rw [hp,ht.1]; omega
    · exact hb.trans ht.2

theorem phase10_achieves (b : Bool) (t : Nat) :
    tickOut (walk tick t (tickIn b)) = pulse b 5 t := by
  unfold tickOut pulse
  rw [(tick_loop t b).1,(tick_loop t b).2,Nat.mod_mod]

theorem pulse_single_horizon (t : Nat) : ∃ encode : Bool → Bool,
    ∀ b, walk id t (encode b) = pulse b 5 t := by
  refine ⟨fun b => pulse b 5 t,?_⟩
  have h (k : Nat) (u : Bool) : walk id k u = u := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [walk,id] using ih
  intro b; exact h t _

end AutonomousHorizon
