import Moves
noncomputable section
namespace Transcript

-- A truth y is fair; equal noise laws for the two truth values. On a hit,
-- observing z predicts y with advantage d, otherwise with advantage zero.
def channel (d : ℝ) (x i y z : Bool) :=
  if y=z then 1/2+d*matchPay x i else 1/2-d*matchPay x i

def correct (d : ℝ) (x i : Bool) (report : Bool → Bool) :=
  av fun y => channel d x i y false*matchPay (report false) y+
    channel d x i y true*matchPay (report true) y

variable (d : ℝ) (x i : Bool)

theorem sign_total (y : Bool) : channel d x i y false+channel d x i y true=1 := by
  cases y <;> simp [channel] <;> ring

theorem positive_sign (p : 0 ≤ d) (q : d < 1/2) (y z : Bool) :
    0 < channel d x i y z := by
  unfold channel matchPay
  split <;> split <;> linarith

theorem public_fair (z : Bool) : av (fun y => channel d x i y z)=1/2 := by
  cases z <;> simp [av,channel]

theorem sign_report : correct d x i id = 1/2+d*matchPay x i := by
  simp [correct,av,channel,matchPay]

theorem no_better (p : 0 ≤ d) (report : Bool → Bool) :
    correct d x i report ≤ 1/2+d*matchPay x i := by
  simp only [correct,av,channel,Bool.false_eq_true,Bool.true_eq_false,
    ite_false,ite_true]
  cases h : report false <;> cases g : report true <;>
    simp [matchPay] <;> split <;> linarith

theorem neutral_law (r : ℝ) (b : Bool) :
    av (fun y => if y=b then 1-r else r)=1/2 := by
  cases b <;> simp [av]

end Transcript
end

#print axioms Transcript.sign_total
#print axioms Transcript.positive_sign
#print axioms Transcript.public_fair
#print axioms Transcript.sign_report
#print axioms Transcript.no_better
#print axioms Transcript.neutral_law
