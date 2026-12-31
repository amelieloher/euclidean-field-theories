module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Weighted Fourier density and Gaussian limits

The density and Gaussianity arguments used to extend the isometry of
Step 5 of Theorem C, paper line 3356.
-/

open Filter MeasureTheory ProbabilityTheory UnitAddTorus
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

/-- Trigonometric polynomials are dense in (L^2) for any finite regular
spectral measure on the momentum torus. -/
public theorem coupling_weighted_fourier_dense {d : Type*} [Fintype d]
    (μ : Measure (UnitAddTorus d)) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    (Submodule.span ℂ
      (Set.range fun n : d → ℤ =>
        ContinuousMap.toLp (E := ℂ) 2 μ ℂ (mFourier n))).topologicalClosure = ⊤ := by
  change (Submodule.span ℂ
    (Set.range ((ContinuousMap.toLp (E := ℂ) 2 μ ℂ) ∘ mFourier))).topologicalClosure = ⊤
  rw [Set.range_comp, ← ContinuousLinearMap.coe_coe, ← Submodule.map_span]
  exact (ContinuousMap.toLp_denseRange ℂ μ ℂ (show (2 : ℝ≥0∞) ≠ ⊤ by simp))
    |>.topologicalClosure_map_submodule span_mFourier_closure_eq_top

/-- An (L^2) limit of centred Gaussian variables of convergent variance is
a centred Gaussian variable of that limiting variance. -/
public theorem coupling_gaussian_of_L2_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} {variance : ℕ → ℝ≥0} {v : ℝ≥0}
    (hf : Tendsto f atTop (𝓝 u)) (hv : Tendsto variance atTop (𝓝 v))
    (hGaussian : ∀ n, μ.map (f n) = gaussianReal 0 (variance n)) :
    μ.map u = gaussianReal 0 v := by
  have hd := (tendstoInMeasure_of_tendsto_Lp hf).tendstoInDistribution
    (fun n => (Lp.aestronglyMeasurable (f n)).aemeasurable)
  apply Measure.ext_of_charFun
  funext t
  have hchar := hd.tendsto_charFun t
  simp_rw [hGaussian, charFun_gaussianReal] at hchar
  apply tendsto_nhds_unique hchar
  rw [charFun_gaussianReal]
  have hvar : Tendsto (fun n => ((variance n : ℝ) : ℂ)) atTop (𝓝 ((v : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp NNReal.continuous_coe).continuousAt.tendsto.comp hv
  simpa only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Function.comp_def] using
    (Complex.continuous_exp.continuousAt.tendsto.comp
      (((hvar.mul_const ((t : ℂ) ^ 2)).div_const (2 : ℂ)).neg))

end Phi44.Proofs
