module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Proofs.Halving.Final
import YMFlow.Lib.Torus.Torus08

/-!
# x.halving (Steps 1-4 of the proof of l.thirdorder, 10:309-341)

The constants (`Halving/Setup.lean`), Step 1 (`Halving/Step1.lean`), one pair at level `m - j`
(`Halving/Level.lean`, `Halving/Case.lean`) and the three cases (`Halving/Final.lean`).
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

/-- **x.halving**. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.ThirdGauge.Stmt N ε K) → (_root_.YMFlow.M2.LiftAll.Stmt N ε K) →
    (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.GaugeStep.Stmt N ε K) →
    (_root_.YMFlow.M2.Localisation.Stmt N ε K) → (_root_.YMFlow.Covariance.Stmt N ε K) →
    _root_.YMFlow.M2.Halving.Stmt N ε K := by
  intro N ε K hTG hLA _ hGS hLoc hCov u cdec Cdec C2 C3 D hD ε₁ hε₁
  rcases lt_or_ge u 0 with hu | hu
  · exact ⟨0, fun Dt => absurd Dt.hyp.u_nonneg (not_le.2 hu)⟩
  obtain ⟨S⟩ := setup_exists K hTG hLA hGS hLoc hCov hu cdec Cdec C2 C3 hD hε₁
  set x := -(u + 1 / 2) + ε₁
  obtain ⟨K1, hK1, hQ1⟩ := IsPoly.absorb (IsPoly.mul isPoly_N (isPoly_P1 S)) (Lib.Torus.rA_pos hε₁)
  obtain ⟨K2, hK2, hQ2⟩ := IsPoly.quartic (IsPoly.mul isPoly_N (isPoly_P2 S))
    (c := S.c / 2) (w := max (S.CB - x) 0) (by have := S.c_pos; positivity) (le_max_right _ _)
  obtain ⟨K3, hK3, hQ3⟩ := IsPoly.absorb isPoly_N (Lib.Torus.rA_pos hε₁)
  set Ls := max (12 * max S.C 1) (2 * 324 ^ 2 * Kc (cB K) S.C)
  set CS := S.CB * Real.exp (max (S.CB - x) 0 * Ls)
  have := S.Cloc_nonneg; have := S.CF_nonneg; have := S.CT_nonneg
  have hCS : 0 ≤ CS := by have := S.one_le_CB; positivity
  refine ⟨S.Cloc + S.CF + K1 + K2 + CS + K3 * S.CT, fun Dt m hm j hj => ?_⟩
  have hβ := Dt.hyp.three_le m hm
  have hx : 0 ≤ Dt.βs m ^ x := Real.rpow_nonneg (by linarith) _
  have hK3T : 0 ≤ K3 * S.CT := by positivity
  have hC : ∀ C' : ℝ, C' ≤ S.Cloc + S.CF + K1 + K2 + CS + K3 * S.CT →
      ENNReal.ofReal (C' * Dt.βs m ^ x) ≤
        ENNReal.ofReal ((S.Cloc + S.CF + K1 + K2 + CS + K3 * S.CT) * Dt.βs m ^ x) :=
    fun C' h => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hx)
  refine ⟨fun hjm => ?_, fun hmj => ?_⟩
  · refine iSup_le fun e => iSup_le fun A => iSup_le fun hA => ?_
    rcases le_or_gt Ls (Real.log (Dt.βs m)) with hL | hL
    · exact (caseA S hu hK1 hQ1 hQ2 Dt hm hj hjm ((le_max_left _ _).trans hL)
        ((le_max_right _ _).trans hL) A hA e).trans (add_le_add le_rfl (hC _ (by linarith)))
    · exact le_add_left ((caseS S Dt hm hL.le A e).trans (hC _ (by linarith)))
  · refine iSup_le fun e => iSup_le fun A => iSup_le fun hA => ?_
    exact (caseB S hK3 hQ3 Dt hm hj hmj A hA e).trans (hC _ (by linarith))

end YMFlow.M2.Proofs.Halving
