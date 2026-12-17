import Cert
import Order

namespace RF4
open Width

theorem fromEval {D : Book} {mode : Option Cut} {t2 t4 : V} {i j k : Cut} {u v w z : Tail}
    (hu : allowed D mode u) (hv : allowed D mode v) (hw : allowed D mode w)
    (hz : allowed D mode z) (h : eval3 D mode t2 t4 i j k = true) :
    (holds w2 u v w z = true → le t2 (score ⟨i,j,k,u,v,w,z⟩)) ∧
    le t4 (score ⟨i,j,k,u,v,w,z⟩) := by
   simp only [eval3, Bool.and_eq_true] at h
   exact ⟨fun hb => chain (ofTest h.1) (binaryLower _ _ _ _ hu hv hw hz hb),
          chain (ofTest h.2) (freeLower _ _ _ _ hu hv hw hz)⟩

theorem regularLower {keep active : Bool} {D : Book} {K L : Width} {T : Tree}
    (h : fits keep K L active D T) :
    le (regular keep K L) (score T) := by
   rcases T with ⟨i,j,k,u,v,w,z⟩
   rcases h with ⟨hD, hL, hu,hv,hw,hz,hK,hk,_⟩
   dsimp only at hu hv hw hz hK hk
   subst L
   have hc := checkBooks hD
   simp only [verifyBook, Bool.and_eq_true] at hc
   have ha : allowed D none u := ⟨hu,Or.inl rfl⟩
   have hb : allowed D none v := ⟨hv,Or.inl rfl⟩
   have hd : allowed D none w := ⟨hw,Or.inl rfl⟩
   have he : allowed D none z := ⟨hz,Or.inl rfl⟩
   have h1 : holds w1 u v w z = true → le (alone D.width) (score ⟨i,j,k,u,v,w,z⟩) :=
      fun h' => mergedOneLower i j k hu h' (cutsTrue (cutsTrue (cutsTrue hc.2 i) j) k)
   cases keep with
   | false =>
     have hh := hk rfl
     rw [←hh.2.2,←hh.2.1] at hK
     rw [←hh.2.2,←hh.2.1,←hh.1] at h1 ⊢
     have h2 := mergedTwoLower i j ha hb (cutsTrue (cutsTrue hc.1.2 i) j)
     cases K
     · exact h1 hK
     · exact h2
     · exact h2
     · exact h2
   | true =>
     have h3 := fromEval ha hb hd he (cutsTrue (cutsTrue (cutsTrue hc.1.1 i) j) k)
     cases K
     · exact h1 hK
     · exact h3.1 hK
     · exact h3.2
     · exact h3.2

theorem specialLower {keep : Bool} {D : Book} {K : Width} {T : Tree}
    (h : fits keep K w4 false D T) :
    le (special keep K) (score T) := by
   have h1 := regularLower h
   rcases T with ⟨i,j,k,u,v,w,z⟩
   rcases h with ⟨_, hL, hu,hv,hw,hz,hK,hk,hact⟩
   dsimp only at hu hv hw hz hK hk hact
   have hd : D = .all := by cases D <;> simp_all only [Book.width, reduceCtorEq]
   subst D
   have hc := checkSpecial
   simp only [verifySpecial, Bool.and_eq_true] at hc
   obtain ⟨rfl,hp,hq,hr⟩ := hact rfl
   have ha : allowed .all (some u.cut) u := ⟨hu,Or.inr rfl⟩
   have hb : allowed .all (some u.cut) v := ⟨hv,Or.inr (congrArg some hp)⟩
   have hf : allowed .all (some u.cut) w := ⟨hw,Or.inr (congrArg some (hp.trans hq))⟩
   have he : allowed .all (some u.cut) z := ⟨hz,Or.inr (congrArg some ((hp.trans hq).trans hr))⟩
   cases keep with
   | false =>
     have hh := hk rfl
     rw [←hh.2.2,←hh.2.1] at h1 ⊢
     have h2 := mergedTwoLower i j ha hb (cutsTrue (cutsTrue (cutsTrue hc.2 i) j) u.cut)
     cases K
     · exact h1
     · exact h2
     · exact h2
     · exact h2
   | true =>
     have h3 := fromEval ha hb hf he (cutsTrue (cutsTrue (cutsTrue hc.1 i) j) u.cut)
     cases K
     · exact h1
     · exact h3.1 hK
     · exact h3.2
     · exact h3.2

theorem lowerVector {keep active : Bool} {D : Book} {K L : Width} {T : Tree}
    (h : fits keep K L active D T) :
    le (bound keep K L active) (score T) := by
   unfold bound
   split
   · rename_i hf
     rcases hf with ⟨rfl,rfl⟩
     exact specialLower h
   · exact regularLower h

end RF4
