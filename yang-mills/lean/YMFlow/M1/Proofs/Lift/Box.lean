module

public import YMFlow.M1.Proofs.Lift.BoundT
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11

/-!
# Lift: the integrals of the weights over `[-π,π]⁴` (helper of Lift)

`∫_{-π}^{π} (1+ℓ|u|)⁻² du ≤ 2/ℓ`, and the integral over the cube of a product of such weights is the
product of the one dimensional integrals.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow MeasureTheory

theorem continuous_wt {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (m : ℕ) : Continuous (wt ℓ m) := by
  unfold wt
  refine Continuous.pow (Continuous.inv₀ (by fun_prop) fun u => ?_) m
  have : 0 ≤ ℓ * |u| := mul_nonneg hℓ (abs_nonneg _)
  linarith

/-- The half line integral `∫_0^π (1+ℓu)⁻² du ≤ 1/ℓ`. -/
theorem integral_half {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ u in (0 : ℝ)..Real.pi, wt ℓ 2 u ≤ 1 / ℓ := by
  have hpi := Real.pi_pos
  have h1 : ∫ u in (0 : ℝ)..Real.pi, wt ℓ 2 u = ∫ u in (0 : ℝ)..Real.pi, ((1 + ℓ * u)⁻¹) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hpi.le] at hu
    simp only [wt, abs_of_nonneg hu.1]
  rw [h1]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun u => -(ℓ⁻¹) * (1 + ℓ * u)⁻¹)
      (((1 + ℓ * u)⁻¹) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hpi.le] at hu
    have hne : 1 + ℓ * u ≠ 0 := by have := mul_nonneg hℓ.le hu.1; linarith
    have h2 : HasDerivAt (fun u => 1 + ℓ * u) ℓ u := by
      simpa using ((hasDerivAt_id u).const_mul ℓ).const_add 1
    have h3 := (h2.inv hne).const_mul (-(ℓ⁻¹))
    refine h3.congr_deriv ?_
    field_simp
  have hc : ContinuousOn (fun u : ℝ => ((1 + ℓ * u)⁻¹) ^ 2) (Set.uIcc 0 Real.pi) := by
    refine ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_) 2
    rw [Set.uIcc_of_le hpi.le] at hu
    have := mul_nonneg hℓ.le hu.1
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  have : 0 < (1 + ℓ * Real.pi)⁻¹ := by positivity
  simp only [mul_zero, add_zero, inv_one, mul_one]
  have h4 : 0 ≤ ℓ⁻¹ * (1 + ℓ * Real.pi)⁻¹ := by positivity
  rw [one_div]
  linarith

theorem integral_wt2_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    ∫ u in Set.Icc (-Real.pi) Real.pi, wt ℓ 2 u ≤ 2 / ℓ := by
  have hpi := Real.pi_pos
  have hℓ0 : 0 < ℓ := by linarith
  have hcont := continuous_wt hℓ0.le 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hneg : ∫ u in (-Real.pi)..0, wt ℓ 2 u = ∫ u in (0 : ℝ)..Real.pi, wt ℓ 2 u := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (fun u => wt ℓ 2 u)
    simp only [wt, abs_neg] at this ⊢
    simpa using this.symm
  rw [hneg]
  have := integral_half hℓ0
  have e : 2 / ℓ = 1 / ℓ + 1 / ℓ := by ring
  rw [e]
  linarith

theorem integral_kbox_prod (g : Dir → ℝ → ℝ) :
    ∫ k in kbox, ∏ α, g α (k α) = ∏ α, ∫ u in Set.Icc (-Real.pi) Real.pi, g α u := by
  rw [Lib.Misc.kbox_eq, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Dir => volume.restrict (Set.Icc (-Real.pi) Real.pi))
    g

theorem integrableOn_box_prod {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : Dir → ℝ) :
    IntegrableOn (fun k : Dir → ℝ => ∏ α, (a α * wt ℓ 2 (k α))) kbox := by
  refine ContinuousOn.integrableOn_compact Lib.Misc.isCompact_kbox (Continuous.continuousOn ?_)
  exact continuous_finsetProd _ fun α _ =>
    continuous_const.mul ((continuous_wt hℓ 2).comp (continuous_apply α))

theorem box_bound {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (a : Dir → ℝ) (ha : ∀ α, 0 ≤ a α) :
    ∫ k in kbox, ∏ α, (a α * wt ℓ 2 (k α)) ≤ ∏ α, (a α * (2 / ℓ)) := by
  rw [integral_kbox_prod (fun α u => a α * wt ℓ 2 u)]
  refine Finset.prod_le_prod (fun α _ => ?_) fun α _ => ?_
  · exact setIntegral_nonneg measurableSet_Icc fun u _ => mul_nonneg (ha α) (wt_nonneg (by linarith) _ _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_wt2_le hℓ) (ha α)

end YMFlow.M1.Lift

end
