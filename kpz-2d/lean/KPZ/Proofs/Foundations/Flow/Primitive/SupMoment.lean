module

public import KPZ.Statements.Foundations.NoiseCalculus
import KPZ.Proofs.Foundations.Flow.RegularDeriv
import KPZ.Proofs.Foundations.Flow.RegularDeriv.Profile
import KPZ.Proofs.Foundations.Flow.SmoothVersion
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Profile.Smoothness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supremum moment on a segment

The constant-path profile is the affine bridge with equal endpoints and zero
centred path. The noise moment on a segment follows from the one-dimensional
smooth version estimate.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Interval

namespace KPZ.Foundations

public theorem primitive_eval_moment_le {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {p B : ℝ} (hp : 0 < p)
    (h : NoiseSpace l) (hh : ‖h‖ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (|ξ h ω| ^ p) ∂P ≤
      ENNReal.ofReal (B ^ p) * ∫⁻ x : ℝ, ‖x‖ₑ ^ p ∂gaussianReal 0 1 := by
  let f (x : ℝ) := ENNReal.ofReal (|x| ^ p)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have law : HasLaw (fun x : ℝ => ‖h‖ * x)
      (gaussianReal 0 (‖h‖ ^ 2).toNNReal) (gaussianReal 0 1) := by
    refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  change (∫⁻ ω, f (ξ h ω) ∂P) ≤ _
  rw [← lintegral_map' hf.aemeasurable (hξ.hasLaw_eval h).aemeasurable,
    (hξ.hasLaw_eval h).map_eq, ← law.map_eq, lintegral_map' hf.aemeasurable law.aemeasurable,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono
  intro x
  change f (‖h‖ * x) ≤ ENNReal.ofReal (B ^ p) * ‖x‖ₑ ^ p
  rw [show f (‖h‖ * x) = ENNReal.ofReal (‖h‖ ^ p * |x| ^ p) by
    simp only [f, abs_mul, abs_norm, Real.mul_rpow (norm_nonneg h) (abs_nonneg x)],
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg h) _),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hp.le, ← Real.enorm_eq_ofReal_abs]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg h) hh hp.le)) _

end KPZ.Foundations
