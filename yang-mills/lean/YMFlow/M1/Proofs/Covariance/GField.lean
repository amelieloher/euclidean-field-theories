module

public import YMFlow.M1.Proofs.Covariance.Real
public import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: first and second moments of the coordinates of a centred Gaussian field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem yc_integral [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) (e : Link ℤ) (a : LieIdx N) : ∫ ω, Lib.Misc.yc Y e a ω ∂P = 0 := by
  have h := integral_id_gaussianReal (μ := (0 : ℝ)) (v := (Γ (e, a) (e, a)).toNNReal)
  rw [← Lib.Misc.yc_law hY e a, integral_map (f := fun x : ℝ => x) (Lib.Misc.measurable_yc hY.1 e a).aemeasurable
    measurable_id.aestronglyMeasurable] at h
  simpa using h

end YMFlow.M1.Covariance
