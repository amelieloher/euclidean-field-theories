module

public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S9.Infrared.Gibbs
import Phi44.Proofs.S9.Infrared.Moments

/-! The finite-torus infrared bound e.infrared, paper lines 2712–2716. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

/-- Gaussian domination gives the infrared bound for every mass on the even torus. -/
theorem infraredBound_of (h : DataGibbsIsProbability.Stmt) : InfraredBound.Stmt := by
  intro g hg N _ hN mass v w _hv hw
  have hGibbs := ((h g hg).2.2 N mass 0).2
  have : IsProbabilityMeasure (torusGibbs N mass g) :=
    isProbabilityMeasure_tilted hGibbs.1
  have hm : Measurable (fun φ : TorusField N => v ⬝ᵥ φ) := by
    unfold dotProduct
    fun_prop
  obtain ⟨hi, hle⟩ := Infrared.secondMoment_le_of_expIntegral_le _ hm _
    (Infrared.torus_exp_moment_le hN mass hg hGibbs v w hw)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

end Phi44.Proofs
