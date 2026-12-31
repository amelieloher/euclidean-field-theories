module

public import SigmaModel.Statements.Reflection.Periods

/-! `RectangleLegalPeriods` and `LegalPeriodBonds` (L199–L208). -/

public section

namespace SigmaModel

theorem RectangleLegalPeriods.proof : RectangleLegalPeriods.Stmt := by
  intro t w ht hw x hx hx0
  change Bg.reduceSite t w x = 0 at hx
  have htcast : (x 0 : ZMod t) = 0 := congrArg Prod.fst hx
  have hwcast : (x 1 : ZMod w) = 0 := congrArg Prod.snd hx
  have htd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp htcast
  have hwd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hwcast
  have htd' : t ∣ (x 0).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr htd
  have hwd' : w ∣ (x 1).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hwd
  by_cases ha : x 0 = 0
  · have hb : x 1 ≠ 0 := by
      intro hb
      apply hx0
      funext i
      fin_cases i
      · exact ha
      · exact hb
    have hb' : 0 < (x 1).natAbs := Int.natAbs_pos.mpr hb
    exact hw.trans ((Nat.le_of_dvd hb' hwd').trans (Nat.le_add_left _ _))
  · have ha' : 0 < (x 0).natAbs := Int.natAbs_pos.mpr ha
    exact ht.trans ((Nat.le_of_dvd ha' htd').trans (Nat.le_add_right _ _))

theorem LegalPeriodBonds.proof : LegalPeriodBonds.Stmt := by
  intro G _ π hlegal
  have hstep (i : Fin 2) : π (Bg.latticeStep i) ≠ 0 := by
    intro h1
    have := hlegal _ (AddMonoidHom.mem_ker.2 h1) (by fin_cases i <;> simp [Bg.latticeStep])
    fin_cases i <;> simp [Bg.latticeStep] at this
  have hsum (i j : Fin 2) : π (Bg.latticeStep i) + π (Bg.latticeStep j) ≠ 0 := by
    intro h1
    have := hlegal (Bg.latticeStep i + Bg.latticeStep j)
      (by rw [AddMonoidHom.mem_ker, map_add, h1])
      (by
        intro h2
        have h3 := congrFun h2 i
        fin_cases i <;> fin_cases j <;> simp [Bg.latticeStep] at h3)
    fin_cases i <;> fin_cases j <;> simp [Bg.latticeStep] at this
  have hdirections (i j : Fin 2) (hij : π (Bg.latticeStep i) = π (Bg.latticeStep j)) : i = j := by
    by_contra hne
    have := hlegal (Bg.latticeStep i - Bg.latticeStep j)
      (by rw [AddMonoidHom.mem_ker, map_sub, hij, sub_self])
      (by
        intro h2
        have h3 := congrFun h2 i
        fin_cases i <;> fin_cases j <;> simp [Bg.latticeStep] at h3 hne)
    fin_cases i <;> fin_cases j <;> simp [Bg.latticeStep] at this hne
  refine ⟨?_, fun x i hx => hstep i (by simpa using hx)⟩
  rintro ⟨x, i⟩ ⟨y, j⟩ hxy
  dsimp only at hxy
  rcases Sym2.eq_iff.1 hxy with ⟨rfl, h3⟩ | ⟨h3, h4⟩
  · rw [hdirections i j (add_left_cancel h3)]
  · exfalso
    apply hsum j i
    rw [h3, add_assoc] at h4
    simpa using h4

end SigmaModel
