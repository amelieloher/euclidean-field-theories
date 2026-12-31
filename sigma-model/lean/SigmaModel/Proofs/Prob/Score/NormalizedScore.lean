module

public import SigmaModel.Statements.Prob.Calculus
public import SigmaModel.Proofs.Prob.Score.Density
public import SigmaModel.Proofs.Prob.Score.Covariance
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# ProbNormalizedScore
Differentiation of normalized densities, P2:L3141–3145, L3529–3534.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SigmaModel
namespace ProbScore

private theorem score_mul_weight {w : ℝ → ℝ} {t d : ℝ}
    (hd : HasDerivAt w d t) (hn : ∀ᶠ u in 𝓝 t, 0 ≤ w u) :
    (d / w t) * w t = d := by
  by_cases hz : w t = 0
  · have hmin : IsLocalMin w t := by
      show ∀ᶠ u in 𝓝 t, w t ≤ w u
      simpa only [hz] using hn
    rw [hmin.hasDerivAt_eq_zero hd, zero_div, zero_mul]
  · exact div_mul_cancel₀ d hz

private theorem differentiate_integral {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F D : ℝ → X → ℝ} {t r : ℝ} {g : X → ℝ}
    (hr : 0 < r) (hF : ∀ u, Measurable (F u)) (hD : Measurable (D t))
    (hi : Integrable (F t) ν) (hg : Integrable g ν)
    (hd : ∀ u, |u - t| < r → ∀ x,
      HasDerivAt (fun v => F v x) (D u x) u ∧ |D u x| ≤ g x) :
    Integrable (D t) ν ∧
      HasDerivAt (fun u => ∫ x, F u x ∂ν) (∫ x, D t x ∂ν) t := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hr)
    (Eventually.of_forall fun u => (hF u).aestronglyMeasurable) hi
    hD.aestronglyMeasurable ?_ hg ?_
  · exact ae_of_all ν fun x u hu =>
      (hd u (by simpa only [Metric.mem_ball, Real.dist_eq] using hu) x).2
  · exact ae_of_all ν fun x u hu =>
      (hd u (by simpa only [Metric.mem_ball, Real.dist_eq] using hu) x).1

end ProbScore

open ProbScore in
theorem ProbNormalizedScore.proof : ProbNormalizedScore.Stmt := by
  intro X _ ν _ w f dw df t r B g h hr _hB hm hb hwt hpos hg hh hd μ score
  have ht : |t - t| < r := by simpa using hr
  have hwn (u : ℝ) (hu : |u - t| < r) (x : X) : 0 ≤ w u x := (hb u hu x).1
  have hfb (x : X) : ‖f t x‖ ≤ B := (hb t ht x).2
  have hfw : Integrable (fun x => f t x * w t x) ν :=
    hwt.bdd_mul (hm t).2.1.aestronglyMeasurable (ae_of_all ν hfb)
  obtain ⟨hdw, hZ⟩ := differentiate_integral hr (fun u => (hm u).1) (hm t).2.2.1
    hwt hg (fun u hu x => ⟨(hd u hu x).1, (hd u hu x).2.2.1⟩)
  obtain ⟨hprod, hN⟩ := differentiate_integral
    (F := fun u x => f u x * w u x)
    (D := fun u x => df u x * w u x + f u x * dw u x) hr
    (fun u => (hm u).2.1.mul (hm u).1)
    (((hm t).2.2.2.mul (hm t).1).add ((hm t).2.1.mul (hm t).2.2.1))
    hfw hh (fun u hu x => ⟨((hd u hu x).2.1).mul (hd u hu x).1, (hd u hu x).2.2.2⟩)
  have hmass : (ν.withDensity fun x => ENNReal.ofReal (w t x)) Set.univ =
      ENNReal.ofReal (∫ x, w t x ∂ν) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwt (ae_of_all ν (hwn t ht))]
  have hprob : IsProbabilityMeasure (μ t) := by
    dsimp only [μ]
    apply isProbabilityMeasure_normalize
    · rw [hmass]
      exact ENNReal.ofReal_ne_zero_iff.mpr hpos
    · rw [hmass]
      exact ENNReal.ofReal_ne_top
  let : IsProbabilityMeasure (μ t) := hprob
  have hsw (x : X) : score x * w t x = dw t x := by
    apply score_mul_weight (hd t ht x).1
    filter_upwards [Metric.ball_mem_nhds t hr] with u hu
    exact hwn u (by simpa only [Metric.mem_ball, Real.dist_eq] using hu) x
  have hs : Integrable score (μ t) := by
    apply integrable_normalize_real_density (hm t).1 (hwn t ht)
    simpa only [hsw] using hdw
  have hfdw : Integrable (fun x => f t x * dw t x) ν :=
    hdw.bdd_mul (hm t).2.1.aestronglyMeasurable (ae_of_all ν hfb)
  have hdfw : Integrable (fun x => df t x * w t x) ν := by
    have he : (fun x => df t x * w t x) =
        (fun x => df t x * w t x + f t x * dw t x) - (fun x => f t x * dw t x) := by
      funext x
      simp only [Pi.sub_apply, add_sub_cancel_right]
    rw [he]
    exact hprod.sub hfdw
  have hdf : Integrable (df t) (μ t) :=
    integrable_normalize_real_density (hm t).1 (hwn t ht) hdfw
  have hf : Integrable (f t) (μ t) :=
    Integrable.of_bound (hm t).2.1.aestronglyMeasurable B (ae_of_all _ hfb)
  have hsf : Integrable (fun x => score x * f t x) (μ t) := by
    simpa only [mul_comm] using
      hs.bdd_mul (hm t).2.1.aestronglyMeasurable (ae_of_all _ hfb)
  refine ⟨hprob, hs, hdf, ?_⟩
  have heq (u : ℝ) (hu : |u - t| < r) (F : X → ℝ) :
      (∫ x, F x ∂μ u) = (∫ x, F x * w u x ∂ν) / (∫ x, w u x ∂ν) := by
    dsimp only [μ]
    rw [integral_normalize_real_density ν (hm u).1 (hwn u hu)]
    simp only [smul_eq_mul, mul_comm, div_eq_inv_mul]
  have hquot := hN.div hZ hpos.ne'
  have hder := hquot.congr_of_eventuallyEq (f₁ := fun u => ∫ x, f u x ∂μ u) (by
    filter_upwards [Metric.ball_mem_nhds t hr] with u hu
    exact heq u (by simpa only [Metric.mem_ball, Real.dist_eq] using hu) (f u))
  have hscoreInt : (∫ x, score x ∂μ t) = (∫ x, dw t x ∂ν) / (∫ x, w t x ∂ν) := by
    rw [heq t ht score]
    simp only [hsw]
  have hcrossInt : (∫ x, score x * f t x ∂μ t) =
      (∫ x, f t x * dw t x ∂ν) / (∫ x, w t x ∂ν) := by
    rw [heq t ht]
    simp only [mul_right_comm (score _), hsw, mul_comm (dw t _)]
  convert hder using 1
  rw [covariance_eq_sub_of_integrable hs hf hsf, hscoreInt, hcrossInt,
    heq t ht (df t), heq t ht (f t), integral_add hdfw hfdw]
  field_simp [hpos.ne']
  ring

end SigmaModel
