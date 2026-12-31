module

public import SigmaModel.Proofs.Exp.HolomorphicJets.BoundedLimit
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Parameter integrals of holomorphic functions (L6974–L6977)

On a finite measure space a uniform bound on a complex disk gives a uniform
Cauchy estimate on smaller disks. This permits differentiation under the integral.
-/

public section

namespace SigmaModel.HolomorphicJets

open Filter Set Metric MeasureTheory
open scoped Topology

theorem holomorphic_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Set ℂ} {f : ℂ → Ω → ℂ}
    (hU : IsOpen U) (hf : ∀ q, DifferentiableOn ℂ (fun z => f z q) U)
    (hm : ∀ z ∈ U, Measurable (f z)) {B : ℝ}
    (hb : ∀ z ∈ U, ∀ q, ‖f z q‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ∫ q, f z q ∂μ) U := by
  classical
  intro z hz
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have hsmall : ball z (R / 3) ⊆ U := (ball_subset_ball (by linarith)).trans hball
  have hdisc (w : ℂ) (hw : w ∈ ball z (R / 3)) :
      closedBall w (R / 3) ⊆ U := by
    intro v hv
    apply hball
    rw [mem_ball]
    have := mem_closedBall.mp hv
    have := mem_ball.mp hw
    linarith [dist_triangle v w z]
  have hdm : Measurable (fun q => deriv (fun w => f w q) z) := by
    let g (t : ℂ) (q : Ω) := if z + t ∈ U then
      t⁻¹ • (f (z + t) q - f z q) else 0
    refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℂ)) (f := g) ?_ ?_
    · intro t
      by_cases ht : z + t ∈ U
      · simp only [g, ht, ite_true, smul_eq_mul]
        exact measurable_const.mul ((hm _ ht).sub (hm z hz))
      · simpa only [g, ht, ite_false] using (measurable_const (a := (0 : ℂ)))
    · apply tendsto_pi_nhds.mpr
      intro q
      have h := ((hf q).differentiableAt (hU.mem_nhds hz)).hasDerivAt.tendsto_slope_zero
      apply h.congr'
      have he : Tendsto (fun t : ℂ => z + t) (𝓝 0) (𝓝 z) := by
        have hc : Continuous (fun t : ℂ => z + t) := continuous_const.add continuous_id
        simpa only [add_zero] using (hc.continuousAt (x := 0)).tendsto
      have hn : ∀ᶠ t : ℂ in 𝓝 0, z + t ∈ U := he (hU.mem_nhds hz)
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
      simp only [g, ht, ite_true]
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (f w) μ :=
    Filter.Eventually.mono (hU.mem_nhds hz : ∀ᶠ w in 𝓝 z, w ∈ U)
      fun w hw => (hm w hw).aestronglyMeasurable
  have hi : Integrable (f z) μ :=
    Integrable.of_bound (hm z hz).aestronglyMeasurable B (ae_of_all _ (hb z hz))
  have hd : ∀ᵐ q ∂μ, ∀ w ∈ ball z (R / 3),
      HasDerivAt (fun t => f t q) (deriv (fun t => f t q) w) w :=
    ae_of_all _ fun q w hw => ((hf q).differentiableAt (hU.mem_nhds (hsmall hw))).hasDerivAt
  have hbd : ∀ᵐ q ∂μ, ∀ w ∈ ball z (R / 3),
      ‖deriv (fun t => f t q) w‖ ≤ B / (R / 3) := ae_of_all _ fun q w hw => by
    rw [norm_deriv_eq_norm_fderiv]
    exact cauchy_bound (by positivity) (hdisc w hw) (hf q) fun t ht => hb t ht q
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z (by positivity))
    hmeas hi hdm.aestronglyMeasurable hbd (integrable_const _) hd).2.differentiableAt
      |>.differentiableWithinAt

end SigmaModel.HolomorphicJets
