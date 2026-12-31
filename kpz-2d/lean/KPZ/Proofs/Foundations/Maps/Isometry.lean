module

public import KPZ.Defs.Noise
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# White noise composed with a linear isometry

If `ξ` is a (regular) white noise on `H` and `U : H' →ₗᵢ H` is a linear isometry, then
`h ↦ ξ (U h)` is a (regular) white noise on `H'`: the finite families are linear images of the
Gaussian families of `ξ`, the covariance is ⟨U h, U h'⟩ = ⟨h, h'⟩, the map `U` is continuous, and
`U ∘ g` is smooth when `g` is (`RegularStability`, part (a)).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Maps

variable {l l' : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The composition of a white noise with a linear isometry is a white noise. -/
public theorem isWhiteNoise_comp_isometry (hξ : IsWhiteNoise l ξ P)
    (U : NoiseSpace l' →ₗᵢ[ℝ] NoiseSpace l) : IsWhiteNoise l' (fun h => ξ (U h)) P := by
  have h1 : Measurable (Function.uncurry fun (h : NoiseSpace l') => ξ (U h)) := by
    have hU : Measurable (fun h : NoiseSpace l' => U h) := U.continuous.measurable
    have hp : Measurable (fun p : NoiseSpace l' × Ω => (U p.1, p.2)) :=
      (hU.comp measurable_fst).prodMk measurable_snd
    exact hξ.measurable_uncurry.comp hp
  have h2 : IsGaussianProcess (fun (h : NoiseSpace l') => ξ (U h)) P :=
    hξ.isGaussianProcess.comp_right U
  have h3 : ∀ h h' : NoiseSpace l', ∫ ω, ξ (U h) ω * ξ (U h') ω ∂P = ⟪h, h'⟫_ℝ := fun h h' => by
    rw [hξ.integral_mul, LinearIsometry.inner_map_map]
  exact ⟨h1, h2, fun h => hξ.integral_eq_zero (U h), h3⟩

/-- The composition of a regular white noise with a linear isometry is a regular white noise. -/
public theorem isRegularWhiteNoise_comp_isometry (hξ : IsRegularWhiteNoise l ξ P)
    (U : NoiseSpace l' →ₗᵢ[ℝ] NoiseSpace l) : IsRegularWhiteNoise l' (fun h => ξ (U h)) P where
  toIsWhiteNoise := isWhiteNoise_comp_isometry hξ.toIsWhiteNoise U
  continuous_smooth n g hg :=
    hξ.continuous_smooth n (fun a => U (g a)) (U.toContinuousLinearMap.contDiff.comp hg)

end KPZ.Maps
