import Lean
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Routing
def bits : List Bool := [false, true]
structure Row where
  s : Bool
  a : Bool
  b : Bool
  u : Bool
def rows : List Row :=
  bits.flatMap (fun s => bits.flatMap (fun a => bits.flatMap (fun b => bits.map (fun u => ⟨s,a,b,u⟩))))
inductive Probe where | s | a | b
  deriving DecidableEq
def probes : List Probe := [.s,.a,.b]
def read (x : Row) : Probe → Bool
  | .s => x.s
  | .a => x.a
  | .b => x.b
inductive World where | route | reverse | blind | coin
  deriving DecidableEq
def target (x : Row) : World → Bool
  | .route => if x.s then x.b else x.a
  | .reverse => if x.s then x.a else x.b
  | .blind => if x.u then x.b else x.a
  | .coin => x.u
structure Policy where
  first : Probe
  if0 : Probe
  if1 : Probe
  o00 : Bool
  o01 : Bool
  o10 : Bool
  o11 : Bool
def guess (p : Policy) (x : Row) : Bool :=
  if read x p.first then
    if read x p.if1 then p.o11 else p.o10
  else
    if read x p.if0 then p.o01 else p.o00
def policies : List Policy :=
  probes.flatMap (fun i => probes.flatMap (fun j => probes.flatMap (fun k => bits.flatMap (fun a => bits.flatMap (fun b => bits.flatMap (fun c => bits.map (fun d => ⟨i,j,k,a,b,c,d⟩)))))))
def fixed (p : Policy) : Bool := decide (p.if0 = p.if1)
def hits (p : Policy) (m : World) : Nat :=
  (rows.filter fun x => guess p x == target x m).length
def forward : Policy := ⟨.s,.a,.b,false,true,false,true⟩
def backward : Policy := ⟨.s,.b,.a,false,true,false,true⟩
def alwaysA : Policy := ⟨.a,.a,.a,false,false,true,true⟩
def worldChecks (p : Policy) : Bool :=
  decide (hits p .blind ≤ 12) &&
  decide (hits p .coin ≤ 8) &&
  decide (hits p .route ≤ 16) &&
  decide (hits p .reverse ≤ 16) &&
  (!fixed p || (decide (hits p .route ≤ 12) &&
                decide (hits p .reverse ≤ 12))) &&
  decide (hits p .route + hits p .reverse ≤ 24)
theorem checked_policy_table : policies.length = 432 ∧
    policies.all worldChecks = true := by decide
theorem exhaustive (p : Policy) : p ∈ policies := by
  have hp (x : Probe) : x ∈ probes := by cases x <;> decide
  have hb (x : Bool) : x ∈ bits := by cases x <;> decide
  cases p with
  | mk i j k a b c d =>
    unfold policies
    exact List.mem_flatMap.mpr ⟨i,hp i,
      List.mem_flatMap.mpr ⟨j,hp j,
      List.mem_flatMap.mpr ⟨k,hp k,
      List.mem_flatMap.mpr ⟨a,hb a,
      List.mem_flatMap.mpr ⟨b,hb b,
      List.mem_flatMap.mpr ⟨c,hb c,
      List.mem_map.mpr ⟨d,hb d,rfl⟩⟩⟩⟩⟩⟩⟩

theorem arbitrary_policy (p : Policy) : worldChecks p = true :=
  List.all_eq_true.mp checked_policy_table.2 p (exhaustive p)

theorem witness_counts :
    fixed alwaysA = true ∧
    hits alwaysA .route = 12 ∧ hits alwaysA .reverse = 12 ∧
    hits alwaysA .blind = 12 ∧ hits alwaysA .coin = 8 ∧
    hits forward .route = 16 ∧ hits forward .reverse = 8 ∧
    hits backward .reverse = 16 ∧ hits backward .route = 8 ∧
    hits forward .blind = 12 ∧ hits forward .coin = 8 ∧
    hits backward .blind = 12 ∧ hits backward .coin = 8 := by decide
def single (m : World) (p : Probe) (x y : Bool) : Nat :=
  (rows.filter fun r => (read r p == x) && (target r m == y)).length
def bothPayload (m : World) (a b y : Bool) : Nat :=
  (rows.filter fun r => (r.a == a) && (r.b == b) && (target r m == y)).length
theorem calibration_tables :
    (probes.all fun p => bits.all fun x => bits.all fun y =>
      (single .route p x y == single .blind p x y) &&
      (single .reverse p x y == single .blind p x y)) = true ∧
    (bits.all fun a => bits.all fun b => bits.all fun y =>
      (bothPayload .route a b y == bothPayload .blind a b y) &&
      (bothPayload .reverse a b y == bothPayload .blind a b y)) = true := by decide
def matchA (m : World) (s : Bool) : Nat :=
  (rows.filter fun r => (r.s == s) && (r.a == target r m)).length
theorem conditional_counts :
    matchA .route false = 8 ∧ matchA .route true = 4 ∧
    matchA .reverse false = 4 ∧ matchA .reverse true = 8 ∧
    matchA .blind false = 6 ∧ matchA .blind true = 6 ∧
    matchA .coin false = 4 ∧ matchA .coin true = 4 := by decide
theorem weighted_bound (R B C u v w r : Nat)
    (hr : R ≤ r) (hb : B ≤ 12) (hc : C ≤ 8) :
    u*R + v*B + w*C ≤ u*r + v*12 + w*8 :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left u hr)
    (Nat.mul_le_mul_left v hb)) (Nat.mul_le_mul_left w hc)
theorem weighted_gap (u v w : Nat) :
    u*16 + v*12 + w*8 = (u*12 + v*12 + w*8) + u*4 := by omega
theorem paired_gap (u v w : Nat) :
    u*8 + v*6 + w*4 = (u*4 + v*6 + w*4) + u*4 := by omega
#print axioms checked_policy_table
#print axioms exhaustive
#print axioms arbitrary_policy
#print axioms witness_counts
#print axioms calibration_tables
#print axioms conditional_counts
#print axioms weighted_bound
#print axioms weighted_gap
#print axioms paired_gap
end Routing
