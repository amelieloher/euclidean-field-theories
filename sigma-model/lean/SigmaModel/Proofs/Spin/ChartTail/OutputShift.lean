module

public import SigmaModel.Statements.Spin.Chart
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# SpinOutputShift

Paper 1, L5212–L5218. At a fixed pole the derivative falls on the density.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

private theorem measurable_score {X : Type} [MeasurableSpace X] (S : ℝ → X → ℝ)
    (hS : ∀ t, Measurable (S t)) (hd : ∀ x, DifferentiableAt ℝ (fun t => S t x) 0) :
    Measurable fun x => deriv (fun t => S t x) 0 := by
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
    (f := fun t x => t⁻¹ • (S t x - S 0 x))
  · exact fun t => (hS t |>.sub (hS 0)).const_mul t⁻¹
  · rw [tendsto_pi_nhds]
    intro x
    simpa only [zero_add] using (hd x).hasDerivAt.tendsto_slope_zero

theorem SpinOutputShift.proof : SpinOutputShift.Stmt := by
  intro X E _ _ _ _ μ S F hS hF hA hC henv Z N f S' hZ₀
  obtain ⟨A, _, hFbound⟩ := hA
  obtain ⟨δ, hδ, h, hh, hbound⟩ := henv
  let ρ (t : ℝ) (x : X) := Real.exp (-S t x)
  let D (t : ℝ) (x : X) := -(ρ t x * deriv (fun s => S s x) t)
  have hslice (t : ℝ) : Measurable (S t) :=
    hS.comp (measurable_const.prodMk measurable_id)
  have hmρ (t : ℝ) : Measurable (ρ t) := (hslice t).neg.exp
  have hdS (t : ℝ) (x : X) : HasDerivAt (fun s => S s x) (deriv (fun s => S s x) t) t :=
    ((hC x).differentiable (by norm_num) t).hasDerivAt
  have hdρ (t : ℝ) (x : X) : HasDerivAt (fun s => ρ s x) (D t x) t := by
    simpa only [ρ, D, Pi.neg_apply, mul_neg] using (hdS t x).neg.exp
  have hmD : Measurable (D 0) :=
    ((hmρ 0).mul (measurable_score S hslice fun x => (hdS 0 x).differentiableAt)).neg
  have hρD (t : ℝ) (ht : |t| < δ) (x : X) : ‖ρ t x‖ ≤ h x ∧ ‖D t x‖ ≤ h x := by
    have he := hbound t x ht
    rw [← show ρ t x = Real.exp (-S t x) from rfl, mul_add, mul_one] at he
    have hpos : 0 ≤ ρ t x := (Real.exp_pos _).le
    constructor
    · rw [Real.norm_of_nonneg hpos]
      linarith only [he, mul_nonneg hpos (abs_nonneg (deriv (fun s => S s x) t))]
    · change ‖-(ρ t x * deriv (fun s => S s x) t)‖ ≤ h x
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hpos]
      linarith only [he, hpos]
  have hnhds : {t : ℝ | |t| < δ} ∈ 𝓝 (0 : ℝ) := by
    simpa only [Metric.ball, Real.dist_eq, sub_zero] using Metric.ball_mem_nhds (0 : ℝ) hδ
  have h0 : |(0 : ℝ)| < δ := by simpa using hδ
  have hρI : Integrable (ρ 0) μ :=
    hh.mono' (hmρ 0).aestronglyMeasurable (ae_of_all _ fun x => (hρD 0 h0 x).1)
  obtain ⟨hiZ, hdZ⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := ρ) (F' := D) hnhds
    (Eventually.of_forall fun t => (hmρ t).aestronglyMeasurable) hρI
    hmD.aestronglyMeasurable (ae_of_all _ fun x t ht => (hρD t ht x).2) hh
    (ae_of_all _ fun x t _ => hdρ t x)
  have hnorm (r : ℝ) (x : X) (hr : ‖r‖ ≤ h x) : ‖r • F x‖ ≤ h x * A := by
    rw [norm_smul]
    exact mul_le_mul hr (hFbound x) (norm_nonneg _) ((norm_nonneg _).trans hr)
  have hmN (t : ℝ) : StronglyMeasurable (fun x => ρ t x • F x) :=
    (hmρ t).stronglyMeasurable.smul hF
  have hNI : Integrable (fun x => ρ 0 x • F x) μ :=
    (hh.mul_const A).mono' (hmN 0).aestronglyMeasurable
      (ae_of_all _ fun x => hnorm _ x (hρD 0 h0 x).1)
  obtain ⟨hiN, hdN⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => ρ t x • F x) (F' := fun t x => D t x • F x) hnhds
    (Eventually.of_forall fun t => (hmN t).aestronglyMeasurable) hNI
    (hmD.stronglyMeasurable.smul hF).aestronglyMeasurable
    (ae_of_all _ fun x t ht => hnorm _ x (hρD t ht x).2) (hh.mul_const A)
    (ae_of_all _ fun x t _ => (hdρ t x).smul_const (F x))
  have hresult : HasDerivAt f
      ((Z 0)⁻¹ • (∫ x, D 0 x • F x ∂μ) +
        (-(∫ x, D 0 x ∂μ) / Z 0 ^ 2) • N 0) 0 :=
    (hdZ.inv hZ₀.ne').smul hdN
  have hscore : (fun x => (Real.exp (-S 0 x) * S' x) • (F x - f 0)) =
      fun x => D 0 x • f 0 - D 0 x • F x := by
    funext x
    change (ρ 0 x * S' x) • (F x - f 0) =
      (-(ρ 0 x * S' x)) • f 0 - (-(ρ 0 x * S' x)) • F x
    simp only [smul_sub, neg_smul, sub_neg_eq_add]
    abel
  rw [hscore, integral_sub (hiZ.smul_const _) hiN, integral_smul_const, smul_sub, neg_sub]
  convert hresult using 1
  have hc : (-(Z 0)⁻¹) * (∫ x, D 0 x ∂μ) * (Z 0)⁻¹ =
      -(∫ x, D 0 x ∂μ) / Z 0 ^ 2 := by field_simp
  rw [sub_eq_add_neg, ← neg_smul]
  dsimp only [f]
  rw [smul_smul, smul_smul, hc]

end SigmaModel
