import Two
noncomputable section
namespace Transcript

variable (r c : ℝ) (P : Controller)

-- A policy-dependent selector, compiled before play. Its only run-time
-- arguments are the publicly observed action and raw sign.
def inverse (x : Bool) := if x=P.first false false then false else true

def chooseSmall (x y : ℝ) := decide (y < x)

def response (i j : Bool) : Watch := fun x z =>
  chooseSmall (cash r c (P.next false (inverse P x) z false) i)
    (cash r c (P.next false (inverse P x) z true) j)

def splitCost (b z i j : Bool) :=
  min (cash r c (P.next false b z false) i) (cash r c (P.next false b z true) j)

theorem public_inverse (a : P.first false false ≠ P.first false true) (b : Bool) :
    inverse P (P.first false b)=b := by
  cases b <;> simp [inverse,Ne.symm a]

theorem pay_lower (q : Bool) (u v : Move) (h : World) :
    min (cash r c u (h false)) (cash r c v (h true)) ≤
      cash r c (if q then v else u) (h q) := by
  cases q
  · exact min_le_left _ _
  exact min_le_right _ _

theorem paid_response (a : P.first false false ≠ P.first false true)
    (i j : Bool) :
    endScore r c P false (pair i j) (response r c P i j) =
      four (fun b z => splitCost r c P b z i j) := by
  unfold endScore
  congr 1
  funext b z
  simp only [response,public_inverse P a,splitCost]
  by_cases t : cash r c (P.next false b z true) j < cash r c (P.next false b z false) i
  · simp [chooseSmall,t,pair,min_eq_right t.le]
  simp [chooseSmall,t,pair,min_eq_left (le_of_not_gt t)]

theorem adaptive_split (q : r ≤ 1/2) (k : 0 ≤ c)
    (a : P.first false false ≠ P.first false true) {x : ℝ}
    (e : ∀ (h : World) (w : Watch), x ≤ score r c P false h w) : x ≤ totalValue r c := by
  have t (i j : Bool) : x-1/2 ≤ four (fun b z => splitCost r c P b z i j) := by
    have v := e (pair i j) (response r c P i j)
    rw [score,begins_fair P false a,paid_response r c P a] at v
    linarith
  have y := four_mono t
  rw [four_const,exchange] at y
  have m := four_mono fun b z => fixed_pair_upper r c q k
    (P.next false b z false) (P.next false b z true)
  rw [four_const] at m
  have u := y.trans m
  unfold totalValue;linarith only [u]

theorem adaptive_constant (k : 0 ≤ c) (a : P.first false false=P.first false true)
    {x : ℝ} (e : ∀ (h : World) (w : Watch), x ≤ score r c P false h w) : x ≤ 1/2 := by
  let i := !(P.first false true)
  have t (j : Bool) : x ≤ endScore r c P false (pair i j) (upFront true) := by
    have v := e (pair i j) (upFront true)
    have y : beginScore P false (pair i j)=0 := by
      simp [beginScore,i,av,pair,a,matchPay]
    rwa [score,y,zero_add] at v
  linarith only [t false,t true,paired r c P k i]

theorem spread_wins (q : r ≤ 1/2) (j : Bool) (h : World) (w : Watch) :
    totalValue r c ≤ score r c (spread (switchOn r c)) j h w := by
  let u := switchOn r c
  have t (b z : Bool) :
      min (cash r c (standard u b) (h false)) (cash r c (standard u z) (h true)) ≤
      cash r c ((spread u).next j b z (w b z)) (h (w b z)) := by
    cases w b z
    · exact min_le_left _ _
    exact min_le_right _ _
  have y := four_mono t
  rw [reversed_labels] at y
  change box r c (switchOn r c) (switchOn r c) ≤ endScore r c (spread u) j h w at y
  rw [best_diagonal r c q] at y
  rw [score,begins_fair _ _ (by simp [spread]),totalValue]
  unfold u at y
  linarith only [y]

theorem adaptive_iff (q : r ≤ 1/2) (k : 0 ≤ c) (x : ℝ) :
    adaptive r c x ↔ x ≤ totalValue r c := by
  constructor
  · rintro ⟨Q,e⟩
    by_cases a : Q.first false false=Q.first false true
    · have y := adaptive_constant r c Q k a (e false)
      have t : 0 ≤ bonus r c := le_max_left _ _
      unfold totalValue
      linarith
    exact adaptive_split r c Q q k a (e false)
  intro y
  exact ⟨spread (switchOn r c),fun j h w => y.trans (spread_wins r c q j h w)⟩

end Transcript
end

#print axioms Transcript.public_inverse
#print axioms Transcript.pay_lower
#print axioms Transcript.paid_response
#print axioms Transcript.adaptive_split
#print axioms Transcript.adaptive_constant
#print axioms Transcript.spread_wins
#print axioms Transcript.adaptive_iff
