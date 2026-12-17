import QuadratureNodes
import Mathlib.Tactic.NormNum

namespace M2Quadrature

def scale : Nat := 10^18

-- For step a/b the corrected height is heightNum a b h / (4*b²*scale).
def heightNum (a b h : Nat) : Nat := 4*b^2*h - a^2*scale

def inverseCeil (h : Nat) : Nat :=
  let k := heightNum 171 12800 h
  (4*12800^2*scale^2 + k - 1) / k

def cells (f : Nat → Nat → Nat → Nat) (i : Nat) : List Nat → Nat
  | a :: b :: rest => f i a b + cells f (i+1) (b :: rest)
  | _ => 0

def meshSum (f : Nat → Nat → Nat → Nat) (chunks : List (List Nat)) : Nat :=
  (chunks.zipIdx.map (fun (hs, k) => cells f (16*k) hs)).sum

def shellCell (_ a b : Nat) : Nat := inverseCeil a + inverseCeil b

-- 60 times the integral on the unit cell of each linear hat times
-- (j+u)^2 * (1023-j + 1-u), for 0 ≤ u ≤ 1.
def tentCell (j a b : Nat) : Nat :=
  let left := (1023-j)*(30*j^2 + 20*j + 5) + 20*j^2 + 10*j + 2
  let right := (1023-j)*(30*j^2 + 40*j + 15) + 10*j^2 + 10*j + 3
  left * heightNum 11 2048 a + right * heightNum 11 2048 b

def shellCost : Rat := ((171 * meshSum shellCell shellNodes : Nat) : Rat) /
  ((2*12800*scale : Nat) : Rat)

def tentMoment : Rat := ((11^4 * meshSum tentCell tentNodes : Nat) : Rat) /
  ((2048^4 * 60 * (4*2048^2*scale) : Nat) : Rat)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem shell_nodes_valid :
    shellNodes.all (fun row => row.length == 17 && row.all (fun h =>
      let k := heightNum 171 12800 h
      decide (0 < k) && decide (4*12800^2*scale^2 ≤ k*inverseCeil h))) = true := by decide

theorem tent_nodes_valid :
    tentNodes.all (fun row => row.length == 17 && row.all (fun h =>
      decide (0 < heightNum 11 2048 h))) = true := by decide

private theorem shell_numerator : meshSum shellCell shellNodes = 2623592199680250923578 := by decide +kernel

private theorem tent_numerator :
    meshSum tentCell tentNodes = 9794762761881415378067819433354592256 := by decide +kernel

theorem shell_sum :
    shellCost = (224317133072661453965919 / 12800000000000000000000 : Rat) := by
  norm_num [shellCost, shell_numerator, scale]

theorem tent_sum :
    tentMoment = (4273805665871673898407547006718653 /
      527765581332480000000000000000000 : Rat) := by
  norm_num [tentMoment, tent_numerator, scale]

theorem shell_margin :
    6 * shellCost < (16213/10000 : Rat)^2 * (171/50 : Rat)^3 := by
  rw [shell_sum]
  norm_num

theorem tent_margin :
    (11/2 : Rat)^2 < (1933/1000 : Rat)^2 * tentMoment := by
  rw [tent_sum]
  norm_num

#print axioms shell_nodes_valid
#print axioms tent_nodes_valid
#print axioms shell_sum
#print axioms tent_sum
#print axioms shell_margin
#print axioms tent_margin

end M2Quadrature
