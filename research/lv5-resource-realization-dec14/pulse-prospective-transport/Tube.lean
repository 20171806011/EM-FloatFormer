import PulseMoments
/-! Suffix radius and separation with one optional perturbation; these
    lemmas do not assume that statistical coverage implies plant closure. -/
namespace PulseTransport
set_option maxHeartbeats 3000000

def within (x y d : Int) : Prop := x-y≤d ∧ y-x≤d

theorem within_symm {x y d : Int} (h : within x y d) : within y x d := ⟨h.2,h.1⟩

theorem within_add {x y z a b : Int} (h : within x y a) (j : within y z b) :
    within x z (a+b) := by
  rcases h with ⟨h1,h2⟩
  rcases j with ⟨j1,j2⟩
  exact ⟨by omega, by omega⟩

theorem tube_suffices (x actual center report rad slip drift ep : Int)
    (h1 : within x center rad) (h2 : within center report drift)
    (h3 : within actual x slip) (gate : rad+slip+drift≤ep) :
    within actual report ep := by
  rcases within_add (within_add h3 h1) h2 with ⟨h4,h5⟩
  exact ⟨by omega, by omega⟩

theorem gap_impossible (x y shiftedX shiftedY q gap slip ep : Int)
    (h : gap≤y-x) (hx : within shiftedX x slip) (hy : within shiftedY y slip)
    (hc : within shiftedX q ep) (hd : within shiftedY q ep)
    (gate : 2*ep<gap-2*slip) : False := by
  rcases hx with ⟨hx1,hx2⟩
  rcases hy with ⟨hy1,hy2⟩
  rcases hc with ⟨hc1,hc2⟩
  rcases hd with ⟨hd1,hd2⟩
  omega

theorem translate_good (frozen nom drift r gamma ep : Int)
    (h : within nom frozen r) (hd : 0≤drift) (hgate : r+drift≤ep-gamma) :
    within (nom+drift) frozen (ep-gamma) := by
  rcases h with ⟨h1,h2⟩
  exact ⟨by omega, by omega⟩

theorem translate_bad_endpoint (frozen nom drift r tail gamma ep : Int)
    (h : r-tail≤nom-frozen) (ht : tail≤gamma) (hg : ep-r+2*gamma≤drift) :
    ep+gamma≤nom+drift-frozen := by omega

theorem cut_common (m c k : Nat)
    (pre : m+c≤k) (post : 2*m-2*c≤k) :
    4*m≤3*k := by omega

theorem numeric_nominal_gaps :
    1*8192 < 1*32768 ∧ 2*1 < 3 ∧ (4*8+2)/3=11 := by decide

theorem rough_contraction (D u r nominal extra : Nat)
    (hu : u≤D) (gap : (D-u)*nominal+extra≤(D-u)*r) :
    u*r+(D-u)*nominal+extra≤D*r := by
  have hs : u+(D-u)=D := by omega
  have h := calc
    u*r+(D-u)*nominal+extra = u*r+((D-u)*nominal+extra) := Nat.add_assoc _ _ _
    _ ≤ u*r+(D-u)*r := Nat.add_le_add_left gap _
    _ = D*r := by rw [← Nat.add_mul,hs]
  exact h

end PulseTransport
