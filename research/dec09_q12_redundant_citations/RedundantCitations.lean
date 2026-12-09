import Std
set_option autoImplicit false
namespace RedundantWaveformEvidence

inductive Cell where
  | base | dropFirst | dropSecond | dropBoth
  deriving DecidableEq

def pilotBits : Cell → Bool × Bool
  | .base => (true,true)
  | .dropFirst => (false,true)
  | .dropSecond => (true,false)
  | .dropBoth => (false,false)

def orReader (c : Cell) : Bool := (pilotBits c).1 || (pilotBits c).2
def constantReader (_ : Cell) : Bool := true

def redundant (r : Cell → Bool) : Prop :=
  r .base = r .dropFirst ∧ r .base = r .dropSecond ∧ r .base ≠ r .dropBoth

theorem oracleShowsRedundancy : redundant orReader := by
  unfold redundant
  decide
theorem singlesDoNotSeparate (c : Cell) (h : c ≠ .dropBoth) :
    orReader c = constantReader c := by
  cases c <;> first | decide | contradiction

theorem jointSeparates : orReader .dropBoth ≠ constantReader .dropBoth := by decide

def flipAt (c : Cell) (r : Cell → Bool) (p : Cell) : Bool :=
  if c=p then !(r p) else r p

/-- Any unobserved cell permits an opposed completion of the redundancy claim. -/
theorem flipAnyCellDisproves (m : Cell) :
    (∀ p : Cell, m ≠ p → flipAt m orReader p = orReader p) ∧
      ¬ redundant (flipAt m orReader) := by
  constructor
  · intro p h
    simp [flipAt,h]
  · unfold redundant
    cases m <;> decide

inductive Witness where
  | first | second
  deriving DecidableEq

def firstBeforeSecond (a b : Bool) : Option Witness :=
  if a then some .first else if b then some .second else none

def secondBeforeFirst (a b : Bool) : Option Witness :=
  if b then some .second else if a then some .first else none

theorem answerCannotReadPriority (a b : Bool) :
    (firstBeforeSecond a b).isSome = (secondBeforeFirst a b).isSome := by
  cases a <;> cases b <;> decide

theorem differentWitnessAtIdenticalBase :
    firstBeforeSecond true true = some .first ∧
    secondBeforeFirst true true = some .second := by decide

abbrev IQ := Int × Int
abbrev Wave := Fin 4 → IQ

def add (a b : IQ) : IQ := (a.1+b.1,a.2+b.2)
def sub (a b : IQ) : IQ := (a.1-b.1,a.2-b.2)
def normSq (a : IQ) : Int := a.1*a.1+a.2*a.2

def word (p0 p1 p2 p3 : IQ) (i : Fin 4) : IQ :=
  if i.val=0 then p0 else if i.val=1 then p1 else if i.val=2 then p2 else p3

def p : Wave := word (1,0) (1,0) (-1,0) (-1,0)
def notP : Wave := word (1,0) (-1,0) (1,0) (-1,0)
def phaseOnly : Wave := word (0,1) (0,1) (0,-1) (0,-1)

def energy (x : Wave) : Int :=
  normSq (x 0)+normSq (x 1)+normSq (x 2)+normSq (x 3)

def distanceSq (x y : Wave) : Int := energy (fun j => sub (x j) (y j))

def projection (x : Wave) : IQ := sub (add (x 0) (x 1)) (add (x 2) (x 3))

def pilotPresent (x : Wave) : Bool := decide (4 < normSq (projection x))

theorem exactMatchedControls :
    energy p=4 ∧ energy notP=4 ∧ energy phaseOnly=4 ∧
    distanceSq p notP=8 ∧ distanceSq p phaseOnly=8 ∧
    normSq (projection p)=16 ∧ normSq (projection notP)=0 ∧
    normSq (projection phaseOnly)=16 := by decide

def chooseWave (u : Bool) : Wave := if u then p else notP

theorem waveformTruthTable (c : Cell) :
    (pilotPresent (chooseWave (pilotBits c).1) ||
     pilotPresent (chooseWave (pilotBits c).2)) = orReader c := by
  cases c <;> decide

theorem shamTargetsSame : (pilotPresent phaseOnly || pilotPresent phaseOnly) = orReader .base := by decide

#print axioms oracleShowsRedundancy
#print axioms singlesDoNotSeparate
#print axioms jointSeparates
#print axioms flipAnyCellDisproves
#print axioms answerCannotReadPriority
#print axioms differentWitnessAtIdenticalBase
#print axioms exactMatchedControls
#print axioms waveformTruthTable
#print axioms shamTargetsSame
end RedundantWaveformEvidence
