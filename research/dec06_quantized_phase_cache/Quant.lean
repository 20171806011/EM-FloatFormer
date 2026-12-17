import Std
namespace QuantCache

theorem halfStep (x center rem step : Int)
    (lo : 0 ≤ rem) (hi : rem < step)
    (h : x + step/2 = center+rem) :
    -(step) ≤ 2*(x-center) ∧ 2*(x-center) ≤ step := by omega

theorem subtractTwoScoreIntervals (a b aq bq ea eb : Int)
    (al : -ea ≤ aq-a) (ah : aq-a ≤ ea)
    (bl : -eb ≤ bq-b) (bh : bq-b ≤ eb) :
    -(ea+eb) ≤ (aq-bq)-(a-b) ∧ (aq-bq)-(a-b) ≤ ea+eb := by omega

theorem signMargin (m mq radius : Int)
    (lo : -radius ≤ mq-m) (hi : mq-m ≤ radius) :
    (radius < mq → 0 < m) ∧ (mq < -radius → m < 0) := by omega

theorem packedPayloadArithmetic (b : Nat) :
    (4*64*32*b)/8 + 4*64*4 + 4*64*4 = 1024*b+2048 := by omega

theorem tagged6IsEighth : (1024*6+2048 : Nat)*8 = 4*64*16*16 := by decide

#print axioms halfStep
#print axioms subtractTwoScoreIntervals
#print axioms signMargin
#print axioms packedPayloadArithmetic
#print axioms tagged6IsEighth
end QuantCache
