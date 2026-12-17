import Std

namespace OnsetRelation

theorem next_complete_coarse_block_before_deadline
    (base m u L : Int) (hu0 : 0 ≤ u)
    (hum : u < m) (hL : m+m ≤ L) :
    let tau := base+u+1
    let left := base+m+1
    let right := base+m+m
    tau ≤ left ∧ left ≤ right ∧ right ≤ tau+L-1 ∧ right-tau < m+m := by
  dsimp
  omega

theorem shifted_interval_removes_and_adds_d (a d L : Int)
    (h : 0 ≤ d ∧ d ≤ L) :
    a ≤ a+d ∧ a+d ≤ a+L ∧ a+L ≤ a+d+L ∧
    ((a+d)-a = d) ∧ ((a+d+L)-(a+L)=d) := by omega

theorem switched_boundary_sign_gap (shared d : Int) :
    (shared+d)-(shared-d) = d+d := by omega

theorem bounded_shift_and_sketch_budget
    (lost gained shared q a h : Int)
    (hl : -h≤lost ∧ lost≤h) (hg : -h≤gained ∧ gained≤h)
    (hq : -(a+a+a) ≤ q ∧ q≤a+a+a) :
    -(h+h+a+a+a) ≤ ((shared+gained)+q)-(shared+lost) ∧
    ((shared+gained)+q)-(shared+lost) ≤ h+h+a+a+a := by omega

theorem rounded_prefix_increment
    (s t rs rt a : Int) (ht : -a≤t-s ∧ t-s≤a)
    (hs : -a≤(rs-s)+(rs-s) ∧ (rs-s)+(rs-s)≤a)
    (hr : -a≤(rt-t)+(rt-t) ∧ (rt-t)+(rt-t)≤a) :
    -(a+a)≤rt-rs ∧ rt-rs≤a+a := by omega

theorem two_rounded_prefix_errors (s t rs rt a : Int)
    (hs : -(a+a+a)≤(rs-s)+(rs-s) ∧ (rs-s)+(rs-s)≤a+a+a)
    (ht : -(a+a+a)≤(rt-t)+(rt-t) ∧ (rt-t)+(rt-t)≤a+a+a) :
    -(a+a+a) ≤ (rt-rs)-(t-s) ∧ (rt-rs)-(t-s) ≤ a+a+a := by omega

theorem probing_window_ends_in_fixed_pad (L start : Int) (h : 0≤start ∧ start<L) :
    0≤start ∧ start<L ∧ L≤L+start ∧ L+start<L+L := by omega

def bump (h : Int) (b : Bool) : Int × Int :=
    if b then (h,-h) else (-h,h)

theorem bump_cancels (h : Int) (b : Bool) :
    (bump h b).1+(bump h b).2=0 := by
  cases b <;> simp [bump] <;> omega

theorem query_exposes_bump_sign (h pad : Int) :
    (pad+(bump h false).2)-(pad+(bump h true).2)=h+h := by
  simp [bump]
  omega

theorem radius_less_than_half_gap_separates_bit (h pad r : Int) (sep : r<h) :
    ¬ ∃ y : Int, pad-h-r≤y ∧ y≤pad-h+r ∧ pad+h-r≤y ∧ y≤pad+h+r := by
  intro nh
  obtain ⟨y,h1,h2,h3,h4⟩ := nh
  omega

def sumVotes : List Int → Int
  | [] => 0
  | x::xs => x+sumVotes xs

theorem sum_votes_append (pre suffix : List Int) :
    sumVotes (pre++suffix)=sumVotes pre+sumVotes suffix := by
  induction pre with
  | nil => simp [sumVotes]
  | cons x xs ih => simp [sumVotes,ih,Int.add_assoc]

theorem negative_pre_cannot_be_chosen (before suffix : List Int)
    (h : sumVotes before<0) : sumVotes (before++suffix) < sumVotes suffix := by
  rw [sum_votes_append]
  omega

theorem positive_signal_cannot_be_skipped (post suffix : List Int)
    (h : 0<sumVotes post) : sumVotes suffix < sumVotes (post++suffix) := by
  rw [sum_votes_append]
  omega

end OnsetRelation

#print axioms OnsetRelation.next_complete_coarse_block_before_deadline
#print axioms OnsetRelation.shifted_interval_removes_and_adds_d
#print axioms OnsetRelation.switched_boundary_sign_gap
#print axioms OnsetRelation.bounded_shift_and_sketch_budget
#print axioms OnsetRelation.rounded_prefix_increment
#print axioms OnsetRelation.two_rounded_prefix_errors
#print axioms OnsetRelation.probing_window_ends_in_fixed_pad
#print axioms OnsetRelation.bump_cancels
#print axioms OnsetRelation.query_exposes_bump_sign
#print axioms OnsetRelation.radius_less_than_half_gap_separates_bit
#print axioms OnsetRelation.sum_votes_append
#print axioms OnsetRelation.negative_pre_cannot_be_chosen
#print axioms OnsetRelation.positive_signal_cannot_be_skipped
