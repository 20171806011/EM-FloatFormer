import Tree
noncomputable section
namespace Transcript

def av (f : Bool → ℝ) := (f false+f true)/2
def four (f : Bool → Bool → ℝ) := av fun x => av (f x)
def pair (x y : Bool) : World := fun q => if q then y else x

def matchPay (x y : Bool) : ℝ := if x=y then 1 else 0

-- If bought, the first response is for B₂=B₁, the second for B₂≠B₁.
inductive Move
  | skip (x : Bool)
  | buy (x y : Bool)

def cash (r c : ℝ) (m : Move) (i : Bool) : ℝ :=
  match m with
  | .skip x => matchPay x i
  | .buy x y => (1-r)*matchPay x i+r*matchPay y i-c

def guess : Move → Bool
  | .skip x => x
  | .buy x _ => x

def useful : Move → Bool
  | .skip _ => false
  | .buy x y => x != y

def standard (u x : Bool) := if u then Move.buy x (!x) else Move.skip x

def high (r c : ℝ) (u : Bool) := if u then 1-r-c else 1
def low (r c : ℝ) (u : Bool) := if u then r-c else 0

def modeled (r c : ℝ) (u x i : Bool) :=
  if x=i then high r c u else low r c u

def bonus (r c : ℝ) := max 0 (r/2-c)
def guard (r c : ℝ) := max 0 (r-c)
def totalValue (r c : ℝ) := 3/4+bonus r c

theorem av_mono {f g : Bool → ℝ} (b : ∀ i,f i≤g i) : av f ≤ av g := by
  unfold av
  linarith [b false,b true]

theorem four_mono {f g : Bool → Bool → ℝ} (b : ∀ i j,f i j≤g i j) : four f ≤ four g :=
  av_mono fun i => av_mono (b i)

theorem four_const (x : ℝ) : four (fun _ _ => x)=x := by
  unfold four av
  ring

theorem exchange (f : Bool → Bool → Bool → Bool → ℝ) :
    (four fun i j => four fun b z => f i j b z) =
    (four fun b z => four fun i j => f i j b z) := by
  unfold four av
  ring

theorem match_fair (i : Bool) : av (fun b => matchPay b i)=1/2 := by
  cases i <;> norm_num [matchPay,av]

variable (r c : ℝ)

theorem even_price (k : 0 ≤ c) (m : Move) : cash r c m false+cash r c m true ≤ 1 := by
  cases m with
  | skip x => cases x <;> norm_num [cash,matchPay]
  | buy x y =>
    cases x <;> cases y <;> simp [cash,matchPay] <;> linarith

theorem exact_move (u x i : Bool) : cash r c (standard u x) i=modeled r c u x i := by
  cases u <;> cases x <;> cases i <;> simp [standard,cash,modeled,high,low,matchPay]

theorem prune (k : 0 ≤ c) (m : Move) (i : Bool) :
    cash r c m i ≤ modeled r c (useful m) (guess m) i := by
  cases m with
  | skip x => cases x <;> cases i <;> simp [cash,guess,useful,modeled,high,low,matchPay]
  | buy x y =>
    cases x <;> cases y <;> cases i <;>
      simp [cash,guess,useful,modeled,high,low,matchPay] <;> linarith

theorem ordered_move (q : r ≤ 1/2) (u : Bool) : low r c u ≤ high r c u := by
  cases u <;> simp [low,high]; linarith

theorem missed (k : 0 ≤ c) (m : Move) :
    cash r c m (!(guess m)) ≤ guard r c := by
  apply (prune r c k m _).trans
  have b : guess m ≠ !(guess m) := by cases guess m <;> decide
  rw [modeled,ite_eq_right b,guard]
  cases useful m
  · exact le_max_left _ _
  exact le_max_right _ _

end Transcript
end

#print axioms Transcript.av_mono
#print axioms Transcript.four_mono
#print axioms Transcript.four_const
#print axioms Transcript.exchange
#print axioms Transcript.match_fair
#print axioms Transcript.even_price
#print axioms Transcript.exact_move
#print axioms Transcript.prune
#print axioms Transcript.ordered_move
#print axioms Transcript.missed
