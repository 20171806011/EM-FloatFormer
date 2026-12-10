import Mathlib.Data.Fintype.Card

namespace EditedCut

def Legal (B T x y z : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ B ∧ 0 ≤ y ∧ y ≤ 127*B ∧ 0 ≤ z ∧ z ≤ 128*B ∧ x+y+z = T

def Possible (B T e : ℤ) : Prop :=
  ∃ x y z, Legal B T x y z ∧ e = 127*x-y

theorem bounded (B T e : ℤ) (h : Possible B T e) :
    -(127*B) ≤ e ∧ e ≤ 127*B := by
  obtain ⟨x,y,z,h,e⟩ := h
  unfold Legal at h
  omega

theorem boxSumFull (B n t : ℕ) (ht : t ≤ n*B) :
    ∃ xs : List ℕ, xs.length = n ∧ xs.sum = t ∧ ∀ x ∈ xs, x ≤ B := by
  induction n generalizing t with
  | zero => exact ⟨[],rfl,by simp at ht; simp [ht],by simp⟩
  | succ n ih =>
    have hn : t-min t B ≤ n*B := by rw [Nat.succ_mul] at ht; omega
    obtain ⟨xs,hl,hs,hv⟩ := ih _ hn
    refine ⟨min t B::xs,by simp [hl],?_,?_⟩
    · simp only [List.sum_cons,hs]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x; omega
      · exact hv _ hx

theorem editedAnswer (x y z T mode : ℤ) (ht : x+y+z = T) :
    256*(x-32768)+32768*mode-(x+y-z) =
      T+2*(127*x-y)-8388608+32768*mode := by
  omega

theorem mirror (B T e : ℤ) : Possible B T e ↔ Possible B (256*B-T) (-e) := by
  constructor
  · rintro ⟨x,y,z,h,e⟩
    unfold Legal at h
    refine ⟨B-x,127*B-y,128*B-z,?_,by omega⟩
    unfold Legal
    omega
  · rintro ⟨x,y,z,h,e⟩
    unfold Legal at h
    refine ⟨B-x,127*B-y,128*B-z,?_,by omega⟩
    unfold Legal
    omega

theorem lowIntervals (B T e : ℤ) (ht : T ≤ 128*B) :
    Possible B T e ↔ ∃ x : ℤ,
      0 ≤ x ∧ x ≤ min B T ∧ 127*x-min (127*B) (T-x) ≤ e ∧ e ≤ 127*x := by
  constructor
  · rintro ⟨x,y,z,h,e⟩
    unfold Legal at h
    exact ⟨x,by omega,by omega,by omega,by omega⟩
  · rintro ⟨x,hx,hu,hl,hr⟩
    refine ⟨x,127*x-e,T-x-(127*x-e),?_,by omega⟩
    unfold Legal
    omega

theorem lowNested (B T U e : ℤ) (h : T ≤ U) (hu : U ≤ 128*B) :
    Possible B T e → Possible B U e := by
  intro hT
  obtain ⟨x,y,z,hx,he⟩ := hT
  unfold Legal at hx
  refine ⟨x,y,z+(U-T),?_,he⟩
  unfold Legal
  omega

theorem everyCentral (B e : ℤ) (hB : 1 ≤ B) (hl : -(127*B) ≤ e) (hu : e ≤ 127*B) :
    Possible B (128*B) e := by
  by_cases h : e ≤ 0
  · refine ⟨0,-e,128*B+e,?_,by omega⟩
    unfold Legal
    omega
  · let x : ℤ := (e+126)/127
    have hx : 0 ≤ 127*x-e ∧ 127*x-e ≤ 126 ∧ x ≤ B ∧ 0 ≤ x := by
      dsimp [x]
      omega
    refine ⟨x,127*x-e,128*B-x-(127*x-e),?_,by omega⟩
    unfold Legal
    omega

theorem centerRange (B e : ℤ) (hB : 1 ≤ B) :
    Possible B (128*B) e ↔ -(127*B) ≤ e ∧ e ≤ 127*B :=
  ⟨bounded B (128*B) e,fun ⟨h₁,h₂⟩ => everyCentral B e hB h₁ h₂⟩

def Answer (T : ℤ) := { e : ℤ // Possible 65535 T e }

def enc {T : ℤ} (u : Answer T) : Fin 16645891 :=
  ⟨(u.val+8322945).toNat,by
    have h := bounded 65535 T _ u.property
    omega⟩

theorem encInjective (T : ℤ) : Function.Injective (@enc T) := by
  intro u v h
  have hu := bounded 65535 T _ u.property
  have hv := bounded 65535 T _ v.property
  have hval := congrArg Fin.val h
  change (u.val+8322945).toNat = (v.val+8322945).toNat at hval
  apply Subtype.ext
  omega

def centralAnswer (j : Fin 16645891) : Answer (128*65535) :=
  ⟨(j.val:ℤ)-8322945, by
    apply everyCentral
    · decide
    · omega
    · have hi := j.isLt; omega⟩

theorem centralInjective : Function.Injective centralAnswer := by
  intro x y h
  have he := congrArg Subtype.val h
  change (x.val : ℤ)-8322945 = (y.val : ℤ)-8322945 at he
  apply Fin.ext
  omega

theorem exactAlphabet (K : ℕ) :
    (∀ T, ∃ f : Answer T → Fin K, Function.Injective f) ↔ 16645891 ≤ K := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h (128*65535)
    simpa using Fintype.card_le_of_injective (f ∘ centralAnswer) (hf.comp centralInjective)
  · intro h T
    exact ⟨Fin.castLE h ∘ enc,(Fin.castLE_injective h).comp (encInjective T)⟩

theorem exactWidth : 2^23 < (16645891:ℕ) ∧ (16645891:ℕ) ≤ 2^24 := by decide
theorem rawWidth : (65535:ℕ)+1 = 2^16 := by decide

def sgn (k i : ℕ) : ℤ := if i/k % 2 = 0 then 1 else -1
def pairs (u v : ℤ) := (List.range 256).filter (fun i => sgn 4 i == u && sgn 8 i == v)

set_option maxRecDepth 4096 in
theorem templateTable :
    (pairs 1 1).length = 64 ∧
    (pairs 1 (-1)).length = 64 ∧
    (pairs (-1) 1).length = 64 ∧
    (pairs (-1) (-1)).length = 64 ∧
    sgn 4 0 = 1 ∧ sgn 8 0 = 1 := by decide

def signedLower (i : ℕ) : ℤ := if sgn 8 i = 1 then -32768 else -32767

set_option maxRecDepth 4096 in
theorem equalLowOffsets :
    (((List.range 256).filter (fun i => sgn 4 i * sgn 8 i == 1)).map signedLower).sum = -4194240 ∧
    (((List.range 256).filter (fun i => sgn 4 i * sgn 8 i == -1)).map signedLower).sum = -4194240 := by decide

theorem signedDigitBox (s raw : ℤ) (hs : s = 1 ∨ s = -1) :
    (-32768 ≤ raw ∧ raw ≤ 32767) ↔
    0 ≤ s*raw-(if s=1 then -32768 else -32767) ∧
      s*raw-(if s=1 then -32768 else -32767) ≤ 65535 := by
  rcases hs with h | h <;> subst s <;> simp <;> omega

theorem editedDyadicBound (raw remainder mode : ℤ)
    (hr : -32768 ≤ raw ∧ raw ≤ 32767)
    (hs : -255*32768 ≤ remainder ∧ remainder ≤ 255*32768)
    (hm : mode = 1 ∨ mode = -1) :
    -(2^24) < 255*raw-remainder+32768*mode ∧
      255*raw-remainder+32768*mode < 2^24 := by
  omega

theorem positiveGap (T x a c : ℤ) (hc : a-1 ≤ c) :
    max 0 ((a*x-min c (T-x))-a*(x-1)-1) = max 0 (a-1-T+x) := by
  have h : a*x-a*(x-1) = a := by rw [Int.mul_sub,Int.mul_one]; omega
  omega

end EditedCut

#print axioms EditedCut.bounded
#print axioms EditedCut.boxSumFull
#print axioms EditedCut.editedAnswer
#print axioms EditedCut.mirror
#print axioms EditedCut.lowIntervals
#print axioms EditedCut.lowNested
#print axioms EditedCut.everyCentral
#print axioms EditedCut.centerRange
#print axioms EditedCut.encInjective
#print axioms EditedCut.centralInjective
#print axioms EditedCut.exactAlphabet
#print axioms EditedCut.exactWidth
#print axioms EditedCut.rawWidth
#print axioms EditedCut.templateTable

#print axioms EditedCut.equalLowOffsets
#print axioms EditedCut.signedDigitBox
#print axioms EditedCut.editedDyadicBound
#print axioms EditedCut.positiveGap
