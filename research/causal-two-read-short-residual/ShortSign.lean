import Init
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace ShortSign
def g (j : Int) : Int :=
  630*j*1000^8-840*j^3*1000^6+756*j^5*1000^4-360*j^7*1000^2+70*j^9

def mat (n s : Nat) : List (List Int) :=
 (List.range (2*n+2)).map fun j =>
  let t : Int := (s+j : Nat)
  let w := (List.range (n+1)).map fun i => t^i
  w ++ w.map (fun x => x * g t)

def reduce (p : Int) (r b : List Int) : List Int :=
  List.zipWith (fun y x => (r.headD 0 * y - b.headD 0 * x) / p) b.tail r.tail

def signed : Nat → Int → List (List Int) → Int
 | 0,_,_ => 0
 | _+1,_,[] => 0
 | _+1,_,[r] => r.headD 0
 | n+1,p,r::b::bs =>
   if r.headD 0 == 0 || p == 0 then 0
   else signed n (r.headD 0) ((b::bs).map (reduce p r))

def witness (n s : Nat) : Int := signed (2*n+2) 1 (mat n s)

/- Upper and lower finite-dimensional orientation certificates.
   For n even the B_0 column is moved to the front after deleting A_0.
   Lists use row indices 0,...,n+9; columns in the notation of PROOF.md. -/
def coeffA : List Int := [256,1674,4176,4704,2016]
def coeffB : List Int := [1,9,36,84,126,126,84,36,9,1]

def shifted (w : List Int) (i j : Nat) : Int := if i ≤ j then w.getD (j-i) 0 else 0
def cols (n : Nat) : Nat := 2*n+1+n%2
def tower (n : Nat) : List (List Int) :=
 (List.range (n+10)).map fun j =>
   let a := (List.range (n+1)).map fun i => shifted coeffA i j
   let b := (List.range (n+1)).map fun i => shifted coeffB i j
   if n%2==0 then (b.headD 0)::(a.tail ++ b.tail) else a ++ b

abbrev Grid := List (List Nat)
abbrev Step := Nat × Nat × Nat × Nat

def tr (k : Nat) (Z : Grid) : Grid :=
 (List.range k).map fun j => Z.map fun r => r.getD j 0

def diag (h k p : Nat) : Grid :=
 (List.range h).map fun i =>
  (List.range k).map fun j =>
    if h == 5 && i == 4 then (if k == 9 && j == 8 then 1 else 0)
    else if i==j then (if i==0 then p else 1) else 0

/-- Reconstruct a positive row scaling followed by addition of the preceding
    row. Require exact integer division. -/
def build : List Step → Grid → Option Grid
 | [], Z => some Z
 | (i,a,b,v)::rest, Z =>
   let s := Z.getD i []
   let r := Z.getD (i-1) []
   let z := List.zipWith (fun x y => v*x+a*y) s r
   if i>0 && i<Z.length && b>0 && v>0 && s.length==r.length &&
       z.all (fun u => u%b==0) then
     build rest (Z.set i (z.map (fun u => u/b)))
   else none

def dot (a : List Nat) (b : List Int) : Int :=
  (List.zipWith (fun (x : Nat) (y : Int) => (x:Int)*y) a b).sum
def checkChart (n d : Nat) (rr cc : List Step) : Bool :=
 let k := cols n
 let h := n+10-k
 let Z := diag h k (d*h)
 match build cc (tr k Z) with
 | none => false
 | some Y =>
   match build rr (tr h Y) with
   | none => false
   | some W =>
    let M := tower n
    let V := (M.take k).reverse
    let A := (List.range k).map (fun i =>
      (List.range k).map (fun j => (if j%2==0 then 1 else -1) *
       ((V.getD j []).getD i (0:Int))))
    d > 0 && W.length == h && W.all (fun row => row.length == k) &&
     (W.getD 0 []).getD (k-1) 0 > 0 &&
     (W.map fun row => A.map fun c => dot row c) ==
       ((M.drop k).map (fun r => r.map fun z => (d:Int)*z))

theorem sign2 : witness 2 100 < 0 ∧ 0 < witness 2 400 := by decide +kernel
theorem sign4 : 0 < witness 4 100 ∧ witness 4 400 < 0 ∧ 0 < witness 4 800 := by decide +kernel
theorem sign6 : witness 6 100 < 0 ∧ 0 < witness 6 400 := by decide +kernel
def rs1 : List Step := [
  (3, 32, 41, 4077),
  (2, 151, 125, 938),
  (3, 2048, 151, 10675),
  (4, 1, 1, 1),
  (5, 1, 1, 1),
  (6, 1, 1, 1),
  (1, 201, 70, 2520),
  (2, 305, 201, 4536),
  (3, 370, 427, 336),
  (4, 93, 185, 36),
  (5, 311, 1116, 36),
  (6, 187, 1555, 4)]
def cs1 : List Step := [
  (3, 14375, 1, 74),
  (2, 4662, 1, 451),
  (3, 95, 37, 2),
  (1, 88, 21, 21000),
  (2, 36, 11, 4),
  (3, 45, 16, 4)]
theorem head1 : signed 4 1 ((tower 1).take 4) = 529200 := by decide +kernel
theorem chart1 : checkChart 1 1260 rs1 cs1 = true := by decide +kernel

def rs2 : List Step := [
  (5, 1, 1, 1),
  (6, 1, 1, 1),
  (3, 64, 41, 1359),
  (2, 453, 125, 67),
  (3, 8192, 453, 1525),
  (4, 1, 4, 50875),
  (5, 1, 1, 11935),
  (6, 1, 1, 10885),
  (1, 201, 70, 2520),
  (2, 305, 201, 1512),
  (3, 370, 427, 84),
  (4, 93, 185, 36),
  (5, 311, 1116, 36),
  (6, 187, 1555, 4)]
def cs2 : List Step := [
  (4, 37433, 1, 115),
  (3, 14375, 1, 444),
  (4, 1584, 23, 19),
  (2, 111, 1, 451),
  (3, 95, 111, 2),
  (4, 15785, 19, 3),
  (1, 88, 21, 21000),
  (2, 36, 11, 168),
  (3, 45, 16, 504),
  (4, 341, 135, 9)]
theorem head2 : signed 5 1 ((tower 2).take 5) = 529200 := by decide +kernel
theorem chart2 : checkChart 2 1260 rs2 cs2 = true := by decide +kernel

def rs3 : List Step := [
  (4, 1, 1, 1),
  (3, 142151215, 10503149, 2800598),
  (4, 1165251, 28430243, 261214),
  (2, 1400299, 42854, 81125),
  (3, 130607, 7001495, 5291),
  (4, 297685, 130607, 3913),
  (1, 1475, 801, 10413),
  (2, 1221, 1475, 267),
  (3, 301, 814, 1335),
  (4, 647, 4515, 267)]
def cs3 : List Step := [
  (4, 1, 1, 1),
  (5, 1, 1, 1),
  (6, 1, 1, 1),
  (7, 1, 1, 1),
  (3, 34666756349043, 1, 866135394222080),
  (4, 267749, 124453893, 309912205716391854080),
  (5, 187123, 267749, 630204629183850240),
  (6, 2038, 187123, 6545607126692697),
  (7, 1084, 1019, 52212634623009),
  (2, 516256925, 1, 5346102841),
  (3, 45023497, 20650277, 4319),
  (4, 5208463, 45023497, 337267),
  (5, 3297377, 26042315, 25312),
  (6, 867977, 3297377, 59143),
  (7, 104210, 78907, 1421),
  (1, 1527, 455, 292478550),
  (2, 4319, 1527, 3),
  (3, 55064, 21595, 32),
  (4, 16272, 6883, 144),
  (5, 6035, 2712, 720),
  (6, 2552, 1207, 1920),
  (7, 7503, 3712, 6912)]
theorem head3 : signed 8 1 ((tower 3).take 8) = 61718267520 := by decide +kernel
theorem chart3 : checkChart 3 728910 rs3 cs3 = true := by decide +kernel

def rs4 : List Step := [
  (4, 1, 11, 995058505),
  (3, 142151215, 115534639, 2800598),
  (4, 1165251, 28430243, 261214),
  (2, 1400299, 42854, 7375),
  (3, 130607, 7001495, 5291),
  (4, 297685, 130607, 3913),
  (1, 1475, 801, 10413),
  (2, 1221, 1475, 267),
  (3, 301, 814, 1335),
  (4, 647, 4515, 267)]
def cs4 : List Step := [
  (4, 1, 1, 1),
  (5, 1, 1, 1),
  (6, 1, 1, 1),
  (7, 1, 1, 1),
  (8, 16675608094873, 1, 542),
  (3, 34666756349043, 1, 866135394222080),
  (4, 267749, 124453893, 309912205716391854080),
  (5, 187123, 267749, 630204629183850240),
  (6, 2038, 187123, 6545607126692697),
  (7, 1084, 1019, 52212634623009),
  (8, 2685085, 542, 10421),
  (2, 516256925, 1, 58807131251),
  (3, 45023497, 20650277, 47509),
  (4, 5208463, 45023497, 3709937),
  (5, 3297377, 26042315, 278432),
  (6, 78907, 3297377, 59143),
  (7, 104210, 78907, 1421),
  (8, 4040789753, 10421, 12505),
  (1, 1527, 455, 292478550),
  (2, 4319, 1527, 3),
  (3, 55064, 21595, 32),
  (4, 16272, 6883, 144),
  (5, 6035, 2712, 720),
  (6, 2552, 1207, 21120),
  (7, 7503, 3712, 76032),
  (8, 218413, 112545, 9)]
theorem head4 : signed 9 1 ((tower 4).take 9) = 61718267520 := by decide +kernel
theorem chart4 : checkChart 4 728910 rs4 cs4 = true := by decide +kernel

def rs5 : List Step := [
  (2, 304337983, 1692520820, 652615459),
  (1, 9067, 10558, 10558),
  (2, 6085, 27201, 10558)]
def cs5 : List Step := [
  (3, 1, 1, 1),
  (4, 1, 1, 1),
  (5, 1, 1, 1),
  (6, 1, 1, 1),
  (7, 1, 1, 1),
  (8, 1, 1, 1),
  (9, 1, 1, 1),
  (10, 1, 1, 1),
  (11, 1, 1, 1),
  (2, 12766827884555, 1, 1062827870034),
  (3, 8063596273, 177373715, 881940593775014438213),
  (4, 1364325914777, 3475409993663, 4191262608759701546654110),
  (5, 306382418142527, 194903702111, 697212943011999649074535800),
  (6, 5386353849, 710864079217, 29602106865716045079076696),
  (7, 2396339365, 5386353849, 138621999130261335947936),
  (8, 83622451, 342334195, 2819388856843028090556),
  (9, 167481, 83622451, 1739431054126768465),
  (10, 18186103, 167481, 463664176668728525),
  (11, 343306529, 18186103, 1134398881113203252106),
  (1, 166544, 71977, 5116547984567880),
  (2, 264655, 124908, 840),
  (3, 854311, 423448, 84),
  (4, 8320949, 4271555, 3017),
  (5, 330953912, 174739929, 112),
  (6, 76478868, 41369239, 5040),
  (7, 7684395, 4248826, 1680),
  (8, 8168864, 4610637, 10752),
  (9, 403113, 232070, 387072),
  (10, 5036811, 2956162, 64512),
  (11, 82911857, 49593216, 80640)]
theorem head5 : signed 12 1 ((tower 5).take 12) = 919215157593600 := by decide +kernel
theorem chart5 : checkChart 5 31917192972 rs5 cs5 = true := by decide +kernel

def rs6 : List Step := [
  (2, 304337983, 1692520820, 652615459),
  (1, 9067, 10558, 10558),
  (2, 6085, 27201, 10558)]
def cs6 : List Step := [
  (3, 1, 1, 1),
  (4, 1, 1, 1),
  (5, 1, 1, 1),
  (6, 1, 1, 1),
  (7, 1, 1, 1),
  (8, 1, 1, 1),
  (9, 1, 1, 1),
  (10, 1, 1, 1),
  (11, 1, 1, 1),
  (12, 1, 1, 1),
  (2, 12766827884555, 1, 1062827870034),
  (3, 8063596273, 177373715, 881940593775014438213),
  (4, 1364325914777, 3475409993663, 4191262608759701546654110),
  (5, 306382418142527, 194903702111, 697212943011999649074535800),
  (6, 5386353849, 710864079217, 29602106865716045079076696),
  (7, 2396339365, 5386353849, 138621999130261335947936),
  (8, 83622451, 342334195, 2819388856843028090556),
  (9, 167481, 83622451, 1739431054126768465),
  (10, 18186103, 167481, 463664176668728525),
  (11, 343306529, 18186103, 1134398881113203252106),
  (12, 55793867049385, 2403145703, 4042570353133209660108129752),
  (1, 166544, 71977, 5116547984567880),
  (2, 264655, 124908, 840),
  (3, 854311, 423448, 84),
  (4, 8320949, 4271555, 3017),
  (5, 330953912, 174739929, 112),
  (6, 76478868, 41369239, 5040),
  (7, 7684395, 4248826, 1680),
  (8, 8168864, 4610637, 10752),
  (9, 403113, 232070, 387072),
  (10, 5036811, 2956162, 64512),
  (11, 82911857, 49593216, 80640),
  (12, 5306081465, 3233562423, 315)]
theorem head6 : signed 13 1 ((tower 6).take 13) = 919215157593600 := by decide +kernel
theorem chart6 : checkChart 6 31917192972 rs6 cs6 = true := by decide +kernel

def rs7 : List Step := [
  ]
def cs7 : List Step := [
  (1, 2213077, 1474017, 1),
  (2, 3691197, 2213077, 1),
  (3, 2073829, 1230399, 1),
  (4, 10430167, 6221487, 1),
  (5, 17359467, 10430167, 1),
  (6, 9557809, 5786489, 1),
  (7, 140959816, 86020281, 1),
  (8, 28633392, 17619977, 1),
  (9, 2562379, 1590744, 1),
  (10, 12268112, 7687137, 1),
  (11, 1211817, 766757, 1),
  (12, 631929, 403939, 1),
  (13, 978184, 631929, 1),
  (14, 2995413, 1956368, 1),
  (15, 193505763, 127804288, 1)]
theorem head7 : signed 16 1 ((tower 7).take 16) = 42469377804000000 := by decide +kernel
theorem chart7 : checkChart 7 4422051 rs7 cs7 = true := by decide +kernel


end ShortSign
#print axioms ShortSign.sign2
#print axioms ShortSign.sign4
#print axioms ShortSign.sign6
#print axioms ShortSign.head1
#print axioms ShortSign.chart1
#print axioms ShortSign.head2
#print axioms ShortSign.chart2
#print axioms ShortSign.head3
#print axioms ShortSign.chart3
#print axioms ShortSign.head4
#print axioms ShortSign.chart4
#print axioms ShortSign.head5
#print axioms ShortSign.chart5
#print axioms ShortSign.head6
#print axioms ShortSign.chart6
#print axioms ShortSign.head7
#print axioms ShortSign.chart7
