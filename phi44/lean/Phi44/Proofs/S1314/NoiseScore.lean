module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.NoiseScore.Complex
import Phi44.Proofs.S1314.NoiseScore.Covariance
import Phi44.Proofs.S1314.NoiseScore.Geometry

/-! The squared noise score bound in paper lines 5211–5216. The estimate
tests the derivative against arbitrary real directions before choosing
the real and imaginary parts of the gradient as test directions. -/

open MeasureTheory ProbabilityTheory Matrix

namespace Phi44.Proofs

/-- Gaussian score estimate for the explicit forward chain, uniformly in the torus and depth. -/
public theorem noiseScore_of (h1 : Phi44.LiftLaw.Stmt) (_h2 : Phi44.ForwardDomination.Stmt) :
    Phi44.NoiseScore.Stmt := by
  intro b _
  refine ⟨128, by norm_num, ?_⟩
  intro Q M _ mass g C j hj Θ hΘ hbounded
  obtain ⟨B, hB⟩ := hbounded
  have hB0 : 0 ≤ B := (norm_nonneg (Θ 0)).trans (hB 0)
  obtain ⟨S, hS, hlower, hLaw⟩ := NoiseScore.forward_covariance_lower h1 C j hj
  let A := (C.meanMap 0 (j + 1) hj).mulVecLin.toContinuousLinearMap
  let ν := multivariateGaussian 0 S
  let F (φ : TorusField (C.extSide 0)) := ∫ z, Θ (A φ + WithLp.ofLp z) ∂ν
  have hF : C.condExpDown 0 (j + 1) hj Θ = F := by
    funext φ
    rw [ObservationChain.condExpDown, hLaw, integral_map (by fun_prop) hΘ.aestronglyMeasurable]
    rfl
  have hpoint (φ : TorusField (C.extSide 0)) :
      DifferentiableAt ℝ F φ ∧
        ∑ x, ‖partialAt F x φ‖ ^ 2 ≤
          128 / C.extEll (j + 1) ^ 2 * ∫ z, ‖Θ (A φ + WithLp.ofLp z)‖ ^ 2 ∂ν := by
    simpa only [partialAt, div_eq_mul_inv] using
      NoiseScore.complex_shift_bound S hS hlower Θ hΘ hB0 hB A
        (a := (C.extEll (j + 1) ^ 2)⁻¹) (by positivity)
        (NoiseScore.mean_contraction C (j + 1) hj) φ
  rw [hF]
  refine ⟨fun φ => (hpoint φ).1, fun φ => ?_⟩
  have hmoment :
      (C.condExpDown 0 (j + 1) hj (fun u => ((‖Θ u‖ ^ 2 : ℝ) : ℂ)) φ).re =
        ∫ z, ‖Θ (A φ + WithLp.ofLp z)‖ ^ 2 ∂ν := by
    rw [ObservationChain.condExpDown, hLaw, integral_map (by fun_prop)
      (((hΘ.norm.pow_const _).complex_ofReal).aestronglyMeasurable), integral_complex_ofReal, Complex.ofReal_re]
    rfl
  rw [hmoment]
  exact (hpoint φ).2

end Phi44.Proofs
