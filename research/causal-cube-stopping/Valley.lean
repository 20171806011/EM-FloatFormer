import Interior
noncomputable section
namespace Transcript

theorem two_offsets (k v : ℕ) (l : layerSum (2*k+1+1) (k+1) ≤ v)
    (r : v ≤ layerSum (2*k+1+1) (k+1+1)) :
    let d := 2*k+1+1
    let a := layerSum d (k+1)
    let b := layerSum d (k+1+1)
    ibill (d+1) (a+b) ≤ ibill (d+1) (a+v) ∧
    ibill (d+1) (a+b) ≤ ibill (d+1) (b+v) := by
  have p := middle_floor (k+1) v
  rw [show 2*(k+1)=2*k+1+1 by omega] at p
  obtain ⟨e,h⟩ := p l r
  have q := layer_order (2*k+1+1) k
  have t := layer_order (2*k+1+1) (k+1+1)
  dsimp only
  constructor
  · rw [offset_bill (2*k+1) k _ (q.trans (l.trans r)) le_rfl,
      offset_bill (2*k+1) k _ (q.trans l) r]
    omega
  rw [Nat.add_comm (layerSum _ (k+1)) (layerSum _ (k+1+1)),
    offset_bill (2*k+1) (k+1) _ le_rfl ((l.trans r).trans t),
    offset_bill (2*k+1) (k+1) _ l (r.trans t)]
  omega

theorem odd_valley (m x : ℕ) (l : 2^(2*m) < x+(2*m).choose m)
    (r : x < 2^(2*m)+(2*m).choose m) :
    (2*m).choose m ≤ ibill (2*m+1) x := by
  have o := odd_bill m
  cases m with
  | zero =>
    rw [Nat.choose_zero_right] at l r
    rw [show x=2^(2*0) by omega,o]
  | succ k =>
    have a := layer_half (k+1)
    have b := layer_step (2*(k+1)) (k+1)
    rw [show 2*(k+1)=2*k+1+1 by omega] at *
    rcases le_total x (2^(2*k+1+1)) with u|u
    · let v := x-layerSum (2*k+1+1) (k+1)
      have g := (two_offsets k v (by unfold v; omega) (by unfold v; omega)).1
      rw [Nat.add_comm (layerSum _ (k+1)) (layerSum _ (k+1+1)),a,o,
        show layerSum (2*k+1+1) (k+1)+v=x by unfold v; omega] at g
      exact g
    let v := x-layerSum (2*k+1+1) (k+1+1)
    have g := (two_offsets k v (by unfold v; omega) (by unfold v; omega)).2
    rw [Nat.add_comm (layerSum _ (k+1)) (layerSum _ (k+1+1)),a,o,
      show layerSum (2*k+1+1) (k+1+1)+v=x by unfold v; omega] at g
    exact g

theorem even_valley (m x : ℕ) (l : 2^(2*m+1) < x+(2*m).choose m)
    (r : x < 2^(2*m+1)+(2*m).choose m) :
    2*(2*m).choose m ≤ ibill (2*m+1+1) x := by
  let y := x-2^(2*m)
  have a := layer_pascal (2*m) m
  rw [layer_half] at a
  have g := layer_step (2*m+1) m
  have h := layer_step (2*m+1) (m+1)
  have w := Nat.choose_le_succ (2*m) m
  rw [Nat.succ_eq_add_one] at w
  have e := Nat.choose_symm (show m ≤ 2*m+1 by omega)
  rw [show 2*m+1-m=m+1 by omega] at e
  rw [pow_succ] at l r
  have b := layer_order (2*m+1) m
  have u := odd_valley m y (by unfold y; omega) (by unfold y; omega)
  have p := offset_bill (2*m) m y (by unfold y; omega) (by unfold y; omega)
  rw [a,show 2^(2*m)+y=x by unfold y; omega] at p
  omega

end Transcript
end

#print axioms Transcript.two_offsets
#print axioms Transcript.odd_valley
#print axioms Transcript.even_valley
