import Std
set_option autoImplicit false
namespace JointTimeJoin

def inside (l u x : Int) : Prop := l ≤ x ∧ x ≤ u

theorem exactKnotReachability (a b c d z : Int) (hab : a≤b) (hcd : c≤d) :
    inside (a+c) (b+d) z ↔
    ∃ x, inside a b x ∧ inside c d (z-x) := by
  unfold inside
  constructor
  · intro h
    by_cases hx : a≤z-d
    · exact ⟨z-d,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
    · exact ⟨a,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
  · rintro ⟨x,h⟩
    omega

def originAt (s t : Int) (mark : Int×Int) := mark.2+s*(t-mark.1)

theorem originShift (s t u : Int) (p : Int×Int) :
    originAt s t p + s*(u-t) = originAt s u p := by
  simp [originAt,Int.mul_sub]
  omega

theorem clipLowerPreservesOrigins (m t u c old : Int) (P : List (Int×Int))
    (ho : ∃ p ∈ P, old=originAt m t p) :
    ∃ p ∈ (u,c)::P, max (old+m*(u-t)) c = originAt m u p := by
  rcases ho with ⟨p,hp,he⟩
  by_cases hc : old+m*(u-t)≤c
  · refine ⟨(u,c),by simp,?_⟩
    simp [Int.max_def,hc,originAt]
  · refine ⟨p,by simp [hp],?_⟩
    rw [Int.max_def,if_neg hc,he,originShift]

theorem clipUpperPreservesOrigins (M t u c old : Int) (P : List (Int×Int))
    (ho : ∃ p ∈ P, old=originAt M t p) :
    ∃ p ∈ (u,c)::P, min (old+M*(u-t)) c = originAt M u p := by
  rcases ho with ⟨p,hp,he⟩
  by_cases hc : old+M*(u-t)≤c
  · refine ⟨p,by simp [hp],?_⟩
    rw [Int.min_def,if_pos hc,he,originShift]
  · refine ⟨(u,c),by simp,?_⟩
    simp [Int.min_def,hc,originAt]

theorem connectedUnionIsInterval (a b c d x : Int)
    (hbc : c≤b) (hda : a≤d) :
    (inside a b x ∨ inside c d x) ↔ inside (min a c) (max b d) x := by
  unfold inside
  by_cases ha : a ≤ c <;> by_cases hb : b ≤ d <;>
    simp [Int.min_def,Int.max_def,ha,hb] <;> omega

theorem intervalHullInventsState (a b c d x : Int)
    (ha : a≤b) (hb : b<x) (hc : x<c) (hd : c≤d) :
    inside (min a c) (max b d) x ∧ ¬(inside a b x ∨ inside c d x) := by
  have h1 : a≤c := by omega
  have h2 : b≤d := by omega
  simp [inside,Int.min_def,Int.max_def,h1,h2]
  omega

theorem closeOrderedEventsCannotBothFit (x1 x2 y1 y2 : Int)
    (h1 : inside 0 10 x1) (h2 : inside 100 110 x2)
    (h3 : y1=25 ∧ y2=85)
    (hm : 9*(x2-x1)≤10*(y2-y1)) : False := by
  unfold inside at *
  omega

theorem eachEventAloneHasWitness :
    (∃ x : Int, inside 0 10 x ∧ x+20=25 ∧ inside 30 70 (50+20)) ∧
    (∃ x : Int, inside 100 110 x ∧ x-20=85 ∧ inside 30 70 (50-20)) := by
  refine ⟨⟨5,?_⟩,⟨105,?_⟩⟩ <;> simp [inside]

theorem bandComposes (x1 x2 x3 y1 y2 y3 m M : Int)
    (h1 : inside (m*(x2-x1)) (M*(x2-x1)) (y2-y1))
    (h2 : inside (m*(x3-x2)) (M*(x3-x2)) (y3-y2)) :
    inside (m*(x3-x1)) (M*(x3-x1)) (y3-y1) := by
  simp [inside,Int.mul_sub] at *
  omega

#print axioms exactKnotReachability
#print axioms originShift
#print axioms clipLowerPreservesOrigins
#print axioms clipUpperPreservesOrigins
#print axioms connectedUnionIsInterval
#print axioms intervalHullInventsState
#print axioms closeOrderedEventsCannotBothFit
#print axioms eachEventAloneHasWitness
#print axioms bandComposes
end JointTimeJoin
