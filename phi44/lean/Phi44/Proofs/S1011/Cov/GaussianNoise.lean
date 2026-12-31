module

public import Phi44.Defs.S7.FirstEnergy
public import Phi44.Defs.Fnd.Defs
public import Phi44.Proofs.S1011.Cov.Transition
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Gaussian first and second moments of the two kinds of noise in paper line 3065. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped ENNReal

private theorem multivariateNoise_moments {X : Type*} [Fintype X] [DecidableEq X]
    (S : Matrix X X ℝ) (hS : S.PosSemidef) :
    let μ := (multivariateGaussian 0 S).map WithLp.ofLp
    (∀ i : X, MemLp (fun φ => φ i) 2 μ) ∧
    (∀ i : X, ∫ φ, φ i ∂μ = 0) ∧ covariance_secondMoments μ = S := by
  let ν := multivariateGaussian 0 S
  let L (i : X) : EuclideanSpace ℝ X →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  have hmap : Measurable (@WithLp.ofLp 2 (X → ℝ)) := (PiLp.continuous_ofLp 2 _).measurable
  have hp (i : X) : MemLp (fun φ : EuclideanSpace ℝ X => φ i) 2 ν :=
    (L i).comp_memLp' IsGaussian.memLp_two_id
  have hm (i : X) : ∫ φ : EuclideanSpace ℝ X, φ i ∂ν = 0 := by
    change (∫ φ, L i φ ∂ν) = 0
    calc
      _ = L i (∫ φ, id φ ∂ν) := (L i).integral_comp_comm IsGaussian.integrable_id
      _ = 0 := by
        simp only [id_eq, ν, integral_id_multivariateGaussian, map_zero]
  dsimp only
  refine ⟨fun i => (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    hmap.aemeasurable).mpr (hp i), fun i => ?_, ?_⟩
  · rw [integral_map hmap.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    exact hm i
  · ext i j
    have hc := covariance_eval_multivariateGaussian (μ := 0) hS i j
    rw [covariance_eq_sub (hp i) (hp j), hm i, hm j, zero_mul, sub_zero] at hc
    have hf : Measurable (fun φ : X → ℝ => φ i * φ j) :=
      (measurable_pi_apply i).mul (measurable_pi_apply j)
    change (∫ φ, φ i * φ j ∂(ν.map WithLp.ofLp)) = _
    rw [integral_map hmap.aemeasurable hf.aestronglyMeasurable]
    exact hc

/-- The later noises are centered and have identity second-moment matrix. -/
public theorem covariance_standard_noise {X : Type*} [Fintype X] [DecidableEq X] :
    (∀ i : X, MemLp (fun φ => φ i) 2 (stdGaussianField X)) ∧
    (∀ i : X, ∫ φ, φ i ∂stdGaussianField X = 0) ∧
    covariance_secondMoments (stdGaussianField X) = 1 := by
  classical
  have h := multivariateNoise_moments (1 : Matrix X X ℝ) PosSemidef.one
  have he : (multivariateGaussian 0 (1 : Matrix X X ℝ)).map WithLp.ofLp = stdGaussianField X := by
    rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map]
    · change (stdGaussianField X).map id = _
      rw [Measure.map_id]
    · exact (PiLp.continuous_ofLp 2 _).measurable
    · exact (PiLp.continuous_toLp 2 _).measurable
  simpa only [he] using h

/-- The first noise is centered and has second-moment matrix `B/64`. -/
public theorem covariance_first_noise (N : ℕ) [NeZero N] :
    (∀ i : TorusSite N, MemLp (fun φ => φ i) 2 (noiseLaw N)) ∧
    (∀ i : TorusSite N, ∫ φ, φ i ∂noiseLaw N = 0) ∧
    covariance_secondMoments (noiseLaw N) = (64 : ℝ)⁻¹ • smoothing N :=
  multivariateNoise_moments _ ((referenceMatricesPosDef N).1.posSemidef.smul (by positivity))

end Phi44.Proofs
