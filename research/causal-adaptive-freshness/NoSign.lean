import Guard
noncomputable section
namespace Transcript

-- Forget the first raw sign on both sides after the first report.
def forgets (P : Controller) :=
  ∀ (q b z j : Bool), P.next q b z j = P.next q b false j

def noSign (r c x : ℝ) := ∃ P : Controller, forgets P ∧
  ∀ (q : Bool) (h : World) (w : Bool → Bool),
    x ≤ score r c P q h (fun a _ => w a)

def plain (u : Bool) : Controller where
  first := fun _ b => b
  next := fun _ b _ _ => standard u b

variable (r c : ℝ) (P : Controller) {x : ℝ}

theorem no_sign_constant (k : 0 ≤ c) (a : P.first false false=P.first false true)
    (e : ∀ (h : World) (w : Bool → Bool), x ≤ score r c P false h (fun b _ => w b)) :
    x ≤ 1/2 := by
  let i := !(P.first false true)
  have t (j : Bool) : x ≤ endScore r c P false (pair i j) (upFront true) := by
    have v := e (pair i j) (fun _ => true)
    have y : beginScore P false (pair i j)=0 := by
      simp [beginScore,i,av,pair,a,matchPay]
    rw [score,y,zero_add] at v
    exact v
  linarith only [t false,t true,paired r c P k i]

theorem no_sign_split (k : 0 ≤ c) (a : P.first false false≠P.first false true)
    (s : forgets P)
    (e : ∀ (h : World) (w : Bool → Bool), x ≤ score r c P false h (fun b _ => w b)) :
    x ≤ 1/2+guard r c := by
  let h : World := fun b => !(guess (P.next false b false b))
  have v := e h (inverse P)
  have t (b z : Bool) :
      cash r c (P.next false b z (inverse P (P.first false b)))
        (h (inverse P (P.first false b))) ≤ guard r c := by
    rw [public_inverse P a, s false b z b]
    exact missed r c k _
  have y := four_mono t
  rw [four_const] at y
  rw [score,begins_fair P false a] at v
  exact v.trans (add_le_add_right y _)

theorem no_sign_reach (q : r ≤ 1/2) (j : Bool) (h : World) (w : Watch) :
    1/2+guard r c ≤ score r c (plain (localBuy r c)) j h w := by
  have y := four_mono (fun b z => guaranteed r c q b (h (w b z)))
  rw [four_const] at y
  rw [score,begins_fair _ _ (by simp [plain])]
  exact add_le_add_right y _

theorem no_sign_iff (q : r ≤ 1/2) (k : 0 ≤ c) (x : ℝ) :
    noSign r c x ↔ x ≤ 1/2+guard r c := by
  constructor
  · rintro ⟨Q,s,e⟩
    by_cases a : Q.first false false=Q.first false true
    · have h := no_sign_constant r c Q k a (e false)
      have g : 0 ≤ guard r c := le_max_left _ _
      linarith
    exact no_sign_split r c Q k a s (e false)
  intro h
  exact ⟨plain (localBuy r c),fun _ _ _ _ => rfl,
    fun j w v => h.trans (no_sign_reach r c q j w (fun b _ => v b))⟩

end Transcript
end

#print axioms Transcript.no_sign_constant
#print axioms Transcript.no_sign_split
#print axioms Transcript.no_sign_reach
#print axioms Transcript.no_sign_iff
