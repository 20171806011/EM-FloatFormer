import Gate

/- Missing middle facet of the envelope, and deterministic conversion
   of sparse-layer counts into a critical-window lower bound. -/
namespace Cut
set_option maxHeartbeats 3000000

theorem thirdLine (xs ys : List Word) (w : Nat) (hn : xs.Nodup) (hn' : ys.Nodup)
    (hw : homogeneous xs w) (hw' : homogeneous ys w)
    (hb : shades xs false) (hc : shades ys true) :
    let n := (xs++ys).length
    let v := sumD (xs++ys) (xs++ys)
    3*(n*n) ≤ 2*v + 4*n := by
  have h1 := sameBound xs w false hn hw hb
  have h2 := sameBound ys w true hn' hw' hc
  have h5 : xs.length*ys.length ≤ sumD xs ys := by
    have aux := mono xs (fun _ => ys.length) (fun x => total ys (dist x)) (by
      intro x hx
      have h := mono ys (fun _ => 1) (dist x) (by
        intro y hy
        have hp := parityD x y ((hw _ hx).trans (hw' _ hy).symm)
        simp [hb x hx,hc y hy] at hp; omega)
      rw [constant,Nat.mul_one] at h; exact h)
    rw [constant] at aux; exact aux
  have h6 : 2*(xs.length*ys.length) ≤ xs.length*xs.length + ys.length*ys.length := by
    have h7 := sqNonneg ((xs.length:Rat)-(ys.length:Rat))
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_add,Rat.natCast_mul]; grind
  simp only [wholeD,List.length_append,Nat.add_mul,Nat.mul_add,Nat.mul_comm ys.length xs.length]
  omega

variable {w : Nat} {c : Rat}

theorem middle (r : Cell w c) : 3*c*c*(r.n:Rat) ≤ r.loss+4*c*c := by
  have hd : 3*(r.n*r.n) ≤ 2*sumD r.rows r.rows + 4*r.n :=
    thirdLine r.even r.odd w r.ne r.no r.he r.ho r.pe r.po
  have he : 4*c*c*(sumD r.rows r.rows:Rat) ≤ 2*(r.n:Rat)*r.loss :=
    energy r.rows r.fs c r.sep
  have h1 := Rat.natCast_le_natCast.mpr hd
  simp only [Rat.natCast_add,Rat.natCast_mul] at h1
  have hc := sqNonneg c
  rcases Nat.eq_zero_or_pos r.n with hz|hz
  · have hh : r.rows = [] := List.length_eq_zero_iff.mp hz
    unfold Cell.loss; rw [hh,hz,rs]; grind
  · have ha := Rat.mul_le_mul_of_nonneg_left h1 hc
    have hn : 0 < (r.n:Rat) := Rat.natCast_pos.mpr hz
    apply Rat.le_of_mul_le_mul_left _ hn; grind

theorem middleSum (cells : List (Cell w c)) :
    3*c*c*(rowsN cells:Rat) ≤ losses cells + 4*c*c*(cells.length:Rat) := by
  induction cells with
  | nil => simp [rowsN,losses,total,rs] <;> grind
  | cons r cells ih =>
    have hh := middle r
    unfold rowsN losses at *
    simp only [total,rs,List.length_cons,Rat.natCast_add]
    grind

theorem middleOracle {L : Nat} (P : Oracle w L) (a : Rat) (hc : 0 ≤ c) (ha : 2*c ≤ a) (t : Bool) :
    3*c*c*((4^w:Nat):Rat) ≤ P.risk a c t+4*c*c*((L*2^w:Nat):Rat) := by
  have h := middleSum (P.cut a c hc ha t)
  have he : (P.cut a c hc ha t).length=L*2^w := by rw [Oracle.cut,List.length_map,keyN]
  rw [he,P.count,P.loss] at h; exact h

/- All quantities are normalized by c² and total sample count. Dense
   loss is a separate conditional slice lower bound for exactly r rare
   changes. Saturated cells are put in the 'more' term at charge 4(r+1).
   The non-asymptotic slack is 4(r+1)(small+delta). -/
theorem interfaceBound (r small exactMass more delta q dense charge : Rat)
    (hr : 0 ≤ r) (hs : 0 ≤ small) (he : 0 ≤ exactMass) (hm : 0 ≤ more)
    (ht : small+exactMass+more=1) (hd : 0 ≤ delta)
    (h0 : 0 ≤ dense) (h1 : 2*exactMass ≤ dense + 2*q)
    (h2 : 3*exactMass ≤ dense + 4*q) (h3 : 4*exactMass ≤ dense + 8*q)
    (hp : 4*(1-delta)*(r*exactMass+(r+1)*more)+dense ≤ charge) :
    let discounted := charge + 4*(r+1)*(small+delta)
    4*r ≤ discounted ∧
    4*r+2-2*q ≤ discounted ∧
    4*r+3-4*q ≤ discounted ∧
    4*r+4-8*q ≤ discounted := by
  have H := Rat.mul_nonneg hd (by
    have hh := Rat.mul_nonneg hr hs
    have h := congrArg (fun x => r*x) ht
    grind : 0 ≤ (r+1)-(r*exactMass+(r+1)*more))
  have h := congrArg (fun x => r*x) ht
  grind

end Cut
