import Envelope
noncomputable section
namespace Transcript

structure Controller where
  first : Bool → Bool → Bool
  next : Bool → Bool → Bool → Bool → Move

-- next question is a function of the public first action and first sign.
abbrev Watch := Bool → Bool → Bool

def upFront (q : Bool) : Watch := fun _ _ => q

def beginScore (P : Controller) (q : Bool) (h : World) :=
  av fun b => matchPay (P.first q b) (h q)

def endScore (r c : ℝ) (P : Controller) (q : Bool) (h : World) (w : Watch) :=
  four fun b z =>
    let j := w (P.first q b) z
    cash r c (P.next q b z j) (h j)

def score (r c : ℝ) (P : Controller) (q : Bool) (h : World) (w : Watch) :=
  beginScore P q h + endScore r c P q h w

def oblivious (r c x : ℝ) : Prop :=
  ∃ P : Controller, ∀ (q j : Bool) (h : World), x ≤ score r c P q h (upFront j)

def adaptive (r c x : ℝ) : Prop :=
  ∃ P : Controller, ∀ (q : Bool) (h : World) (w : Watch), x ≤ score r c P q h w

def recycle : Controller where
  first := fun _ b => b
  next := fun _ b _ _ => .skip b

def spread (u : Bool) : Controller where
  first := fun _ b => b
  next := fun _ b z j => standard u (pair b z j)

variable (r c : ℝ) (P : Controller)

theorem begins_fair (q : Bool) (a : P.first q false≠P.first q true) (h : World) :
    beginScore P q h=1/2 := by
  simp only [beginScore,av]
  generalize P.first q false=i at a ⊢
  generalize P.first q true=j at a ⊢
  cases i <;> cases j <;> try contradiction
  all_goals cases h q <;> norm_num [matchPay]

theorem paired (k : 0 ≤ c) (x : Bool) :
    endScore r c P false (pair x false) (upFront true) +
    endScore r c P false (pair x true) (upFront true) ≤ 1 := by
  simp only [endScore,upFront,pair,ite_true,four,av]
  linarith only [even_price r c k (P.next false false false true),
    even_price r c k (P.next false false true true),
    even_price r c k (P.next false true false true),
    even_price r c k (P.next false true true true)]

theorem opens (x : Bool) : beginScore P false (pair x false)+
    beginScore P false (pair (!x) false)=1 := by
  have t (i : Bool) : matchPay i x+matchPay i (!x)=1 := by
    cases x <;> cases i <;> norm_num [matchPay]
  simp only [beginScore,av,pair,Bool.false_eq_true,ite_false]
  linarith only [t (P.first false false),t (P.first false true)]

theorem committed_run (q j : Bool) (h : World) :
    score r c recycle q h (upFront j)=1 := by
  have u := match_fair (h j)
  simp only [score,beginScore,recycle,endScore,upFront,four,av,cash] at *
  linarith only [u,show (matchPay false (h q)+matchPay true (h q))/2=1/2 from
    match_fair (h q)]

theorem four_scores (k : 0 ≤ c) :
    (four fun x y => score r c P false (pair x y) (upFront true)) ≤ 1 := by
  have u (x : Bool) : beginScore P false (pair x true)=beginScore P false (pair x false) := rfl
  have a := opens P false
  simp only [Bool.not_false] at a
  unfold four av
  simp only [score,u]
  linarith only [a,paired r c P k false,paired r c P k true]

theorem oblivious_iff (k : 0 ≤ c) (x : ℝ) : oblivious r c x ↔ x ≤ 1 := by
  constructor
  · rintro ⟨Q,y⟩
    have d := four_mono fun i j => y false true (pair i j)
    rw [four_const] at d
    exact d.trans (four_scores r c Q k)
  intro v
  refine ⟨recycle,?_⟩
  intro q j h
  rw [committed_run]
  exact v

end Transcript
end

#print axioms Transcript.begins_fair
#print axioms Transcript.paired
#print axioms Transcript.opens
#print axioms Transcript.committed_run
#print axioms Transcript.four_scores
#print axioms Transcript.oblivious_iff
