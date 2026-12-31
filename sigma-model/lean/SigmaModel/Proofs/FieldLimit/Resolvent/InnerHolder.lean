module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Hölder bound for pointwise inner products (L8165–L8168) -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldResolvent

/-- Pointwise inner products obey Hölder's inequality with constant one. -/
theorem eLpNorm_inner_le {Ω E 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f g : Ω → E}
    {p q r : ℝ≥0∞} [p.HolderTriple q r]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => inner 𝕜 (f x) (g x)) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (inner 𝕜) 1
    (by fun_prop : Continuous (Function.uncurry (inner 𝕜 : E → E → 𝕜))) hf hg
    (Filter.Eventually.of_forall fun x => by
      simpa using norm_inner_le_norm (𝕜 := 𝕜) (f x) (g x))

end SigmaModel.FieldResolvent
