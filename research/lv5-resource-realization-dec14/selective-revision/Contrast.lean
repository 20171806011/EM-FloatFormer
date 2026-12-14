import Throttle
/- Elementary signed-product algebra for noisy binary receipts. -/
namespace Revision
set_option maxHeartbeats 1600000
variable {X I : Type}

def plusLike (η : I → Rat) (x : I → Rat) (i : I) : Rat := (1+η i*x i)/2
def minusLike (η : I → Rat) (x : I → Rat) (i : I) : Rat := (1-η i*x i)/2

def signWord (x : I → Rat) : List I → Rat
  | [] => 1
  | i::is => x i * signWord x is
def signedScan (η : I → Rat) (x : I → Rat) : List I → Rat
  | [] => 1
  | i::is => plusLike η x i * signedScan η x is -
             minusLike η x i * signedScan η x is

theorem sign_append (x : I → Rat) (a b : List I) :
    signWord x (a++b)=signWord x a*signWord x b := by
  induction a with
  | nil => simp [signWord]
  | cons i is ih => simp only [List.cons_append,signWord,ih];grind

theorem signed_product (η x : I → Rat) (w : List I) :
    signedScan η x w=signWord η w*signWord x w := by
  induction w with
  | nil => simp [signedScan,signWord]
  | cons i is ih =>
    simp only [signedScan,signWord,ih,plusLike,minusLike]
    grind

theorem repeated_sign (x : I → Rat) (i : I) (w : List I) (hx : x i*x i=1) :
    signWord x (i::i::w)=signWord x w := by
  simp only [signWord]
  grind

theorem lift_one (xs : List X) (p u sign : Vec X) (eta : Rat) :
    dot xs p (fun x => u x*((1+eta*sign x)/2)) -
      dot xs p (fun x => u x*((1-eta*sign x)/2)) =
    eta * dot xs p (fun x => u x*sign x) := by
  rw [←dot_sub,←dot_scale]
  apply dot_congr
  intro x
  have hh := twoReport_gap eta (sign x)
  grind

theorem lift_many (xs : List X) (p u : Vec X) (eta : I → Rat)
    (sign : X → I → Rat) (w : List I) :
    dot xs p (fun x => u x*signedScan eta (sign x) w) =
       signWord eta w * dot xs p (fun x => u x*signWord (sign x) w) := by
  rw [←dot_scale]
  apply dot_congr
  intro x
  rw [signed_product]
  grind

/-- Common forecasts can only hide a signed moment whose attenuated
    difference lies below the compound report/query budget. -/
theorem separation_budget (A B C ε : Rat)
    (hAB : A ≤ B+ε) (hBC : B ≤ C+ε) :
    A-C ≤ 2*ε := by grind

end Revision
