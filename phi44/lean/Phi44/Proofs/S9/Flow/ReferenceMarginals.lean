module

public import Phi44.Defs.S7.ReferenceLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp

/-!
# Gaussian marginal convergence in Proposition 9.5

The finite-dimensional weak convergence on paper line 2934 follows
from entrywise convergence of the covariance matrices.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Phi44.Proofs

/-- The marginal at one site of the reference measure is a real Gaussian
with the diagonal entry of the reference covariance as its variance. -/
public theorem criticalFlow_refLaw_eval {b m N : ℕ} [NeZero b] [NeZero N]
    {ν t : ℝ} (h : (refCov b m N ν t).PosSemidef) (i : TorusSite N) :
    (refLaw b m N ν t).map (fun φ => φ i) = gaussianReal 0 (refCov b m N ν t i i).toNNReal := by
  unfold refLaw
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  exact (measurePreserving_eval_multivariateGaussian h (i := i)).map_eq

/-- The limit of the single-site average in Step 1, for a continuous test in
the bare mass and observation and a uniform bound along the tuned sequence. -/
public theorem criticalFlow_scalarGaussianAverage {mass σ₂ : ℕ → ℝ} {a s : ℝ}
    (hmass : Tendsto mass atTop (𝓝 a)) (hσ : Tendsto σ₂ atTop (𝓝 s))
    {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x, |F (mass n) x| ≤ C) :
    Tendsto (fun n => ∫ x, F (mass n) x ∂gaussianReal 0 (σ₂ n).toNNReal) atTop
      (𝓝 (∫ x, F a x ∂gaussianReal 0 s.toNNReal)) := by
  let μ := gaussianReal 0 1
  have he (v : ℝ) : μ.map (fun x => Real.sqrt v * x) = gaussianReal 0 v.toNNReal := by
    rw [show μ = gaussianReal 0 1 from rfl, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    change (Real.sqrt v) ^ 2 = (v.toNNReal : ℝ)
    rw [Real.sq_sqrt', Real.coe_toNNReal']
  have hi (l v : ℝ) : (∫ x, F l x ∂gaussianReal 0 v.toNNReal) =
      ∫ x, F l (Real.sqrt v * x) ∂μ := by
    rw [← he v]
    have hcont : Continuous (F l) := hF.comp (continuous_const.prodMk continuous_id)
    exact integral_map (by fun_prop) hcont.aestronglyMeasurable
  simp_rw [hi]
  apply tendsto_integral_filter_of_norm_le_const
  · exact .of_forall fun n => (hF.comp (continuous_const.prodMk (continuous_const.mul
      continuous_id))).aestronglyMeasurable
  · obtain ⟨C, hC⟩ := hbound
    exact ⟨C, hC.mono fun n hn => .of_forall fun x => (Real.norm_eq_abs _).trans_le (hn _)⟩
  · exact .of_forall fun x => hF.continuousAt.tendsto.comp
      (hmass.prodMk_nhds ((Real.continuous_sqrt.continuousAt.tendsto.comp hσ).mul_const x))

end Phi44.Proofs
