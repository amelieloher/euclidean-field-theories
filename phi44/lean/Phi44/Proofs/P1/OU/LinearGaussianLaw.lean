module

public import Phi44.Proofs.P1.OU.LinearHeatMild
import Phi44.Proofs.P1.OU.WhiteNoiseIsometry
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance

/-!
# Gaussian law of the continuum mild formula

The initial distribution and the space-time noise tests are
independent. The centred law of their sum has variance equal to
the initial covariance plus the actual noise-test energy.
-/

open Filter MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}

/-- The two terms in a mild linear test have the centred Gaussian law
with the stated initial and white-noise covariance. -/
public theorem ou_linear_mild_gaussian_law (h : IsLinearSolution η ν ξ D P)
    (a : SchwartzTestFn) (w : ℝ × Space → ℝ) (hw : MemLp w 2 continuumNoiseIntensity) :
    HasLaw (fun ω => D 0 ω a + √(2 * η) * ξ w ω)
      (gaussianReal 0 (freeFieldCovariance ν a a +
        2 * η * ∫ z, w z ^ 2 ∂continuumNoiseIntensity).toNNReal) P := by
  let X := fun ω => D 0 ω a
  let Z := ξ w
  let c := √(2 * η)
  let Y := fun ω => c * Z ω
  have hX : HasGaussianLaw X P := h.initial_gaussian.hasGaussianLaw_eval a
  have hZ := h.noise.hasLaw w hw
  have hZg : HasGaussianLaw Z P := ⟨hZ.aemeasurable, by
    change IsGaussian (P.map (ξ w))
    rw [hZ.map_eq]
    infer_instance⟩
  have hY : HasGaussianLaw Y P := hZg.map (c • ContinuousLinearMap.id ℝ ℝ)
  let q : NoiseTest continuumNoiseIntensity := ⟨w, hw⟩
  have hInd : IndepFun X Y P := by
    have hh := h.indep.comp (measurable_pi_apply a) ((measurable_pi_apply q).const_mul c)
    exact hh
  have hGauss := iIndepFun.hasGaussianLaw_add hX hY hInd
  have hE := ou_white_noise_energy h.noise hw
  have hMeanX : ∫ ω, X ω ∂P = 0 := h.initial_mean a
  have hMeanZ : ∫ ω, Z ω ∂P = 0 := by
    change (∫ ω, id (ξ w ω) ∂P) = 0
    rw [← integral_map hZ.aemeasurable (f := id) measurable_id.aestronglyMeasurable, hZ.map_eq]
    exact integral_id_gaussianReal
  have hVarX : Var[X; P] = freeFieldCovariance ν a a := by
    rw [variance_eq_integral hX.aemeasurable, hMeanX]
    simpa only [sub_zero, pow_two] using h.initial_covariance a a
  have hVarZ : Var[Z; P] = ∫ z, w z ^ 2 ∂continuumNoiseIntensity := by
    rw [variance_eq_integral hZ.aemeasurable, hMeanZ]
    simpa only [sub_zero] using hE.2
  have hVarY : Var[Y; P] = 2 * η * ∫ z, w z ^ 2 ∂continuumNoiseIntensity := by
    rw [show Y = c • Z from rfl, variance_smul, hVarZ]
    rw [show c ^ 2 = 2 * η from Real.sq_sqrt (by positivity [h.mobility_pos])]
  have hMean : ∫ ω, (X + Y) ω ∂P = 0 := by
    change (∫ ω, X ω + Y ω ∂P) = 0
    rw [integral_add hX.integrable hY.integrable, hMeanX]
    change 0 + (∫ ω, c * Z ω ∂P) = 0
    rw [integral_const_mul, hMeanZ, mul_zero, add_zero]
  have hMap := hGauss.map_eq_gaussianReal
  rw [hMean, hInd.variance_add hX.memLp_two hY.memLp_two, hVarX, hVarY] at hMap
  exact ⟨hGauss.aemeasurable, hMap⟩

/-- Finite sums of tested observation times are Gaussian with the
variance of the summed deterministic mild tests. -/
public theorem ou_linear_heat_gaussian_sum (h : IsLinearSolution η ν ξ D P)
    {ι : Type*} (J : Finset ι) (t : ι → ℝ) (f : ι → SchwartzTestFn)
    (v : ι → ℝ → SchwartzTestFn) (ht : ∀ j ∈ J, 0 ≤ t j)
    (hv : ∀ j ∈ J, Continuous (v j))
    (hvF : ∀ j ∈ J, ∀ u q,
      ouAngularFourier (v j u) q = (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier (f j) q) :
    let a := ∑ j ∈ J, v j ((η * ν) * t j)
    let w := ∑ j ∈ J, ouMovingNoise 0 (t j) (fun s => v j ((η * ν) * (t j - s)))
    HasLaw (fun ω => ∑ j ∈ J, D (t j) ω (f j))
      (gaussianReal 0 (freeFieldCovariance ν a a +
        2 * η * ∫ z, w z ^ 2 ∂continuumNoiseIntensity).toNNReal) P := by
  intro a w
  obtain ⟨hw, he⟩ := ou_linear_heat_mild_sum h J t f v ht hv hvF
  exact (ou_linear_mild_gaussian_law h a w hw).congr he

end Phi44.Proofs
