import Weighted
namespace Bridge
open Rolling Beacon

variable {n k m b q : Nat} {e : Rat} {A : Rule}

def target (A : Rule) (e : Rat) : Goal Rat :=
  fun w z => z≤forecast (track A w)+e ∧ forecast (track A w)≤z+e

theorem tag_bridge {d : Nat} :
    Logical d (target A e) b ↔ Names d A e (2^b) := by
  constructor
  · rintro ⟨P,out,h,u⟩
    exact ⟨state P,P.step,out,h,fun _ _ _ _ => rfl,u⟩
  · rintro ⟨f,step,out,h,u,a⟩
    let P : Machine := ⟨f [],step⟩
    have same (w : Word) (l : Legal d w) : state P w=f w := by
      induction w with
      | nil => rfl
      | cons i w ih => rw [state,ih l.1,u _ _ l.1 l.2]
    refine ⟨P,out,?_,?_⟩
    · intro w l;rw [same _ l];exact h _ l
    · intro w l;rw [same _ l];exact a _ l

theorem reg_bridge {d : Nat} : Writable d (target A e) b ↔ Works d A e b := Iff.rfl

abbrev hard (k : Nat) := shift (3*k) (three k)
abbrev easy (k : Nat) := shift (3*k) (seven (3*k))

theorem same_memory (r : k=5*m+4) (lo : 0≤e) (hi : e<1/8) (q : Nat) :
    (Names 8 (hard k) e q ↔ 2^(3*k)≤q) ∧ (Names 8 (easy k) e q ↔ 2^(3*k)≤q) := by
  have p : 0<k := by omega
  have u : 0<3*k := by omega
  exact ⟨logical_names (by decide) (shift_scan _ _ _) (fun _ l =>
       legal_shift u (three_spaced p).bound l) (three_late p) lo hi q,
    logical_names (by decide) (shift_scan _ _ _) (fun _ l =>
       legal_shift u (seven_bound u) l) (y_late u (m:=m) (by rw [r])) lo hi q⟩

theorem split_width (r : k=5*m+4) (lo : 0≤e) (hi : e<1/8) (b : Nat) :
    (Works 8 (easy k) e b ↔ 3*k≤b) ∧
    (Works 8 (hard k) e b → 41*k<12*b) ∧
    (7*k≤b → Works 8 (hard k) e b) := by
  have p : 0<k := by omega
  have u : 0<3*k := by omega
  have a := (three_spaced p).bound
  have f := seven_bound u
  unfold hard easy
  rw [logical (by decide : 0<8) (shift_scan 8 (3*k) (seven (3*k)))
    (fun _ l => legal_shift u f l) lo hi b,
    logical (by decide : 0<8) (shift_scan 8 (3*k) (three k))
    (fun _ l => legal_shift u a l) lo hi b]
  exact ⟨⟨floor_width (y_late u (m:=m) (by rw [r])),
    fun t => frame u f (cover_pad (seven_cover u) t)⟩,
    extra p,fun t => frame u a (cover_pad (rows_cover p) t)⟩

theorem fixed_eight (m : Nat) :
    ∃ k, k=5*m+4 ∧ Twin 8 (3*k) (hard k) (easy k) ∧
    (∀ x y a b, a<8 → b<8 →
       (forecast (hard k x a)=forecast (hard k x b) ↔ a%2=b%2) ∧
       (forecast (easy k y a)=forecast (easy k y b) ↔ a%2=b%2)) ∧
    ∀ e : Rat, 0≤e → e<1/8 →
      (∀ q, (Names 8 (hard k) e q ↔ 2^(3*k)≤q) ∧ (Names 8 (easy k) e q ↔ 2^(3*k)≤q)) ∧
      (∀ b, Works 8 (easy k) e b ↔ 3*k≤b) ∧ Works 8 (hard k) e (7*k) ∧
      ∀ b, Works 8 (hard k) e b → 41*k<12*b := by
  let k := 5*m+4
  have p : 0<k := by unfold k;omega
  have l : 8≤3*k := by unfold k;omega
  refine ⟨k,rfl,metric (by decide) (by omega) (three_zero k) rfl,?_,?_⟩
  · intro x y a b h j
    exact ⟨parts (fun i _ => low_three p i) x h j,parts (fun _ t => seven_parity l t) y h j⟩
  · intro e lo hi
    exact ⟨same_memory (m:=m) rfl lo hi,fun b => (split_width (m:=m) rfl lo hi b).1,
      (split_width (m:=m) rfl lo hi _).2.2 (Nat.le_refl _),
      fun b => (split_width (m:=m) rfl lo hi b).2.1⟩

end Bridge

#print axioms Bridge.tag_bridge
#print axioms Bridge.reg_bridge
#print axioms Bridge.same_memory
#print axioms Bridge.split_width
#print axioms Bridge.fixed_eight
