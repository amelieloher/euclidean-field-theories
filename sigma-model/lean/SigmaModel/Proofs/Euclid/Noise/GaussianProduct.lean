module

public import SigmaModel.Statements.Euclid.Flow
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Product Gaussian coordinates for Euclidean noise
P2:L2570, L2635.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace SigmaModel.EuclidNoiseProof

noncomputable section

theorem gaussianCoords_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Bg.gaussianCoords 0 (Matrix.diagonal v) =
      Measure.pi (fun i => gaussianReal 0 (v i).toNNReal) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) (Matrix.diagonal v)
  have hS : (Matrix.diagonal v).PosSemidef := Matrix.PosSemidef.diagonal hv
  have hG : HasGaussianLaw (fun x : EuclideanSpace ℝ I => WithLp.ofLp x) μ := by
    exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map_equiv
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ))
  have hi := hG.iIndepFun_of_covariance_eq_zero (fun i j hij => by
    simpa [μ, Matrix.diagonal_apply, hij] using
      covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I)) hS i j)
  have hm (i : I) : AEMeasurable (fun x : EuclideanSpace ℝ I => x i) μ :=
    (by fun_prop : Measurable (fun x : EuclideanSpace ℝ I => x i)).aemeasurable
  change μ.map (fun x => fun i => x i) = _
  rw [hi.map_fun_eq_pi_map hm]
  congr 1
  funext i
  simpa [μ] using (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
    hS (i := i)).map_eq

end
end SigmaModel.EuclidNoiseProof
