module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The function `κ ↦ ∫ u/(u+κ) σ(du)`

Paper `paper/phi44eps.tex`, lines 5901, 5908 and 5922–5927: for a finite measure `σ` on `[0,∞)` the function is nonincreasing, and strictly decreasing if `σ((0,∞)) > 0`; it is continuous on `(0,∞)`, at most `σ([0,∞))`, and tends to zero at
infinity; `κ ∫ u/(u+κ) σ(du)` is nondecreasing. If `∫ u σ(du) = 1`, then the function `B` satisfies `B(κ')⁻¹ ≥ B(κ)⁻¹ + κ' - κ` for `κ ≤ κ'`, here without quotients (`quotient_gap`).
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.RateDependence

variable {σ : Measure ℝ}

private theorem ae_nonneg (h0 : σ (Set.Iio 0) = 0) : ∀ᵐ u ∂σ, 0 ≤ u := by
  rw [ae_iff]
  simp only [not_le]
  exact h0

private theorem measurable_quotient (κ : ℝ) : Measurable fun u : ℝ => u / (u + κ) := by fun_prop

private theorem quotient_mem {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 < κ) : 0 ≤ u / (u + κ) ∧ u / (u + κ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

variable [IsFiniteMeasure σ]

private theorem integrable_quotient (h0 : σ (Set.Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) : Integrable (fun u : ℝ => u / (u + κ)) σ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_quotient κ).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg h0] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (quotient_mem hu hκ).1]
  exact (quotient_mem hu hκ).2

omit [IsFiniteMeasure σ] in
theorem quotient_nonneg (h0 : σ (Set.Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) : 0 ≤ ∫ u, u / (u + κ) ∂σ :=
  integral_nonneg_of_ae ((ae_nonneg h0).mono fun _ hu => (quotient_mem hu hκ).1)

theorem quotient_le (h0 : σ (Set.Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) : ∫ u, u / (u + κ) ∂σ ≤ σ.real Set.univ := by
  refine (integral_mono_ae (integrable_quotient h0 hκ) (integrable_const (1 : ℝ)) ((ae_nonneg h0).mono fun _ hu => (quotient_mem hu hκ).2)).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_one]

theorem quotient_antitone (h0 : σ (Set.Iio 0) = 0) : AntitoneOn (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) (Set.Ioi 0) := fun κ hκ κ' hκ' h => by
  refine integral_mono_ae (integrable_quotient h0 hκ') (integrable_quotient h0 hκ) ((ae_nonneg h0).mono fun u hu => ?_)
  have h1 : 0 < κ := hκ
  exact div_le_div_of_nonneg_left hu (by positivity) (by linarith)

theorem mul_quotient_monotone (h0 : σ (Set.Iio 0) = 0) : MonotoneOn (fun κ : ℝ => κ * ∫ u, u / (u + κ) ∂σ) (Set.Ioi 0) := fun κ hκ κ' hκ' h => by
  simp only [← integral_const_mul]
  refine integral_mono_ae ((integrable_quotient h0 hκ).const_mul κ) ((integrable_quotient h0 hκ').const_mul κ') ((ae_nonneg h0).mono fun u hu => ?_)
  have h1 : 0 < κ := hκ
  have h2 : 0 < κ' := hκ'
  dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hu hu) (sub_nonneg.2 h)]

theorem quotient_strictAnti (h0 : σ (Set.Iio 0) = 0) (hpos : σ (Set.Ioi 0) ≠ 0) : StrictAntiOn (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) (Set.Ioi 0) := fun κ hκ κ' hκ' h => by
  have h1 : 0 < κ := hκ
  have h2 : 0 < κ' := hκ'
  have hi := (integrable_quotient h0 hκ).sub (integrable_quotient h0 hκ')
  have h3 : 0 < ∫ u, (u / (u + κ) - u / (u + κ')) ∂σ := by
    refine (integral_pos_iff_support_of_nonneg_ae ((ae_nonneg h0).mono fun u hu => ?_) hi).2 ?_
    · exact sub_nonneg.2 (div_le_div_of_nonneg_left hu (by positivity) (by linarith))
    · refine (pos_iff_ne_zero.2 hpos).trans_le (measure_mono fun u hu => ?_)
      have hu' : 0 < u := hu
      exact (sub_pos.2 (div_lt_div_of_pos_left hu' (by positivity) (by linarith))).ne'
  rw [integral_sub (integrable_quotient h0 hκ) (integrable_quotient h0 hκ')] at h3
  exact sub_pos.1 h3

theorem quotient_continuousOn (h0 : σ (Set.Iio 0) = 0) : ContinuousOn (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) (Set.Ioi 0) := fun κ hκ => by
  have h1 : 0 < κ := hκ
  refine ContinuousAt.continuousWithinAt (tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun κ' => (measurable_quotient κ').aestronglyMeasurable) ?_ (integrable_const _) ?_)
  · filter_upwards [Ioi_mem_nhds h1] with κ' hκ'
    filter_upwards [ae_nonneg h0] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (quotient_mem hu hκ').1]
    exact (quotient_mem hu hκ').2
  · filter_upwards [ae_nonneg h0] with u hu
    exact tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by positivity)

theorem quotient_tendsto_atTop (h0 : σ (Set.Iio 0) = 0) : Tendsto (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) atTop (𝓝 0) := by
  have h : Tendsto (fun κ : ℝ => ∫ u, u / (u + κ) ∂σ) atTop (𝓝 (∫ _u, (0 : ℝ) ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun κ' => (measurable_quotient κ').aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop 0] with κ' hκ'
      filter_upwards [ae_nonneg h0] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (quotient_mem hu hκ').1]
      exact (quotient_mem hu hκ').2
    · exact .of_forall fun u => tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  rwa [integral_zero] at h

/-- The tangent of the concave function `x ↦ x/(1+δx)` at `F`, for `x = 1/(u+κ)`. -/
private theorem tangent_le {u κ δ F : ℝ} (hu : 0 ≤ u) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hF : 0 ≤ F) :
    u / (u + (κ + δ)) ≤ u * (F / (1 + δ * F) - F / (1 + δ * F) ^ 2) + u / (u + κ) * (1 / (1 + δ * F) ^ 2) := by
  have h1 : 0 < u + κ := by positivity
  have h2 : 0 < u + (κ + δ) := by positivity
  have h3 : 0 < 1 + δ * F := by positivity
  have e : u * (F / (1 + δ * F) - F / (1 + δ * F) ^ 2) + u / (u + κ) * (1 / (1 + δ * F) ^ 2) - u / (u + (κ + δ)) = u * δ * (1 - F * (u + κ)) ^ 2 / ((u + κ) * (u + (κ + δ)) * (1 + δ * F) ^ 2) := by
    field_simp
    ring
  have h4 : 0 ≤ u * δ * (1 - F * (u + κ)) ^ 2 / ((u + κ) * (u + (κ + δ)) * (1 + δ * F) ^ 2) := by positivity
  linarith only [e, h4]

/-- If `∫ u σ(du) = 1` and `B(κ) = ∫ u/(u+κ) σ(du)`, then `B(κ')⁻¹ ≥ B(κ)⁻¹ + κ' - κ` for `κ ≤ κ'` (paper, line 5922). -/
theorem quotient_gap (h0 : σ (Set.Iio 0) = 0) (hi : Integrable (fun u : ℝ => u) σ) (h1 : ∫ u, u ∂σ = 1) {κ κ' : ℝ} (hκ : 0 < κ) (h : κ ≤ κ') :
    (∫ u, u / (u + κ') ∂σ) * (1 + (κ' - κ) * ∫ u, u / (u + κ) ∂σ) ≤ ∫ u, u / (u + κ) ∂σ := by
  obtain ⟨δ, rfl⟩ : ∃ δ, κ' = κ + δ := ⟨κ' - κ, by ring⟩
  have hδ : 0 ≤ δ := by linarith
  rw [add_sub_cancel_left]
  set F := ∫ u, u / (u + κ) ∂σ with hFdef
  have hF : 0 ≤ F := quotient_nonneg h0 hκ
  have h3 : 0 < 1 + δ * F := by positivity
  have h4 : ∫ u, u / (u + (κ + δ)) ∂σ ≤ F / (1 + δ * F) := by
    have i1 := hi.mul_const (F / (1 + δ * F) - F / (1 + δ * F) ^ 2)
    have i2 := (integrable_quotient h0 hκ).mul_const (1 / (1 + δ * F) ^ 2)
    refine (integral_mono_ae (integrable_quotient h0 (by positivity)) (i1.add i2) ((ae_nonneg h0).mono fun u hu => tangent_le hu hκ hδ hF)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 i2, integral_mul_const, integral_mul_const, h1, ← hFdef]
    ring
  exact (le_div_iff₀ h3).1 h4

end Phi44Eps.Proofs.RateDependence
