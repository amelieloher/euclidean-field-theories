module

public import Phi44.Statements.P1.WassersteinFreeField
public import Phi44.Statements.P1.GaussianCouplingBound
public import Phi44.Statements.Foundations.P1.ContinuumGFF

/-! Domain assertions for the laws in Corollary 1.2, paper lines 182–194. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

/-- Domain and law-existence assertions for each cube and each positive spatial scale. -/
theorem readoutDomains (hGFF : ContinuumGFFSobolevExists.Stmt)
    (hRescale : RescaledFieldSobolevDual.Stmt) (hContinuum : ContinuumObjectsWellDefinedOnCubes.Stmt)
    {g s : ℝ} (hg : CriticalObjectsWellDefined g) (hs : 1 < s)
    (a : Fin 4 → ℝ) (side : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ) (hside : 1 ≤ side) :
    let Q := cube a side O
    ContinuumObjectsWellDefined (stiffness g) Q ∧
      (∀ R : ℝ, 0 < R →
        (∀ (φ : Field) (u : TestFn Q), Integrable fun x => rescaledField R φ x * u x) ∧
        (∀ φ : Field, IsSobolevDualElement s (rescaledPairing R Q φ)) ∧
        AEMeasurable (rescaledDual s R Q) (criticalLaw g)) ∧
      ∃ P : Measure (SobolevDual s Q), IsContinuumGFFLaw (stiffness g) P ∧
        ∫⁻ U, sobolevDualDistSq U 0 ∂P < ⊤ := by
  dsimp only
  refine ⟨hContinuum (stiffness g) hg.stiffness_pos a side O, ?_, ?_⟩
  · intro R hR
    obtain ⟨hi, hDual, hm⟩ := hRescale s (zero_le_one.trans hs.le) R hR a side O
    exact ⟨hi, hDual, hm.aemeasurable⟩
  · exact hGFF (stiffness g) hg.stiffness_pos s hs a side O hside

end Phi44.Proofs.W2
