module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Limits of the integrals of the rates

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 5 (line 5410). The bounds of the integrand at a fixed length hold on the tori whose side is larger than a side that depends on the length. With a common bound of the integrands and dominated
convergence for the positive part of the excess, the integrals satisfy the same bounds up to an error that tends to zero.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.SpecificHeat

variable {s : Set ℝ} {f h : ℕ → ℝ → ℝ} {F : ℝ → ℝ}

/-- If for almost every point `f_n ≤ h_n` holds for large `n`, and `f_n - h_n ≤ F`, then `∫ f_n ≤ ∫ h_n + η` for large `n`. -/
theorem eventually_integral_le {μ : Measure ℝ} (hf : ∀ᶠ n in atTop, Integrable (f n) μ) (hh : ∀ᶠ n in atTop, Integrable (h n) μ) (hF : Integrable F μ)
    (hF0 : ∀ᵐ x ∂μ, 0 ≤ F x) (hle : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, f n x - h n x ≤ F x) (hev : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x ≤ h n x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ (∫ x, h n x ∂μ) + η := by
  have h1 : Tendsto (fun n => ∫ x, max (f n x - h n x) 0 ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence F ?_ ?_ hF ?_
    · filter_upwards [hf, hh] with n h2 h3
      exact ((h2.sub h3).sup (integrable_zero _ _ _)).aestronglyMeasurable
    · filter_upwards [hle] with n h2
      filter_upwards [h2, hF0] with x h3 h4
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le h3 h4
    · filter_upwards [hev] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      rw [max_eq_right (by linarith)]
  rw [integral_zero] at h1
  filter_upwards [h1.eventually_le_const hη, hf, hh] with n h2 h3 h4
  have h5 : ∫ x, (f n x - h n x) ∂μ ≤ ∫ x, max (f n x - h n x) 0 ∂μ := integral_mono (h3.sub h4) ((h3.sub h4).sup (integrable_zero _ _ _)) fun x => le_max_left _ _
  rw [integral_sub h3 h4] at h5
  linarith

/-- The upper bound of the integrals of the rates. -/
theorem eventually_rate_le {u : ℕ → ℝ → ℝ} {w : ℝ → ℝ} {r₀ r₁ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : ∀ᶠ n in atTop, IntegrableOn (u n) (Ioo r₀ r₁)) (hw : IntegrableOn w (Ioo r₀ r₁)) (hw0 : ∀ x ∈ Ioo r₀ r₁, 0 ≤ w x)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ Ioo r₀ r₁, u n x ≤ B) (h : ∀ x ∈ Ioo r₀ r₁, ∀ᶠ n in atTop, u n x ≤ A * w x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∫ x in Ioo r₀ r₁, u n x ≤ A * (∫ x in Ioo r₀ r₁, w x) + η := by
  have h1 := eventually_integral_le (μ := volume.restrict (Ioo r₀ r₁)) (f := u) (h := fun _ x => A * w x) (F := fun _ => B) hu (Eventually.of_forall fun _ => hw.const_mul A)
    (integrableOn_const (by simp)) (ae_of_all _ fun _ => hB) ?_ ?_ hη
  · simpa only [integral_const_mul] using h1
  · filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := mul_nonneg hA (hw0 x hx)
    linarith [hn x hx]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact h x hx

/-- The lower bound of the integrals of the rates. -/
theorem eventually_le_rate {u : ℕ → ℝ → ℝ} {w : ℝ → ℝ} {r₀ r₁ a : ℝ} (ha : 0 ≤ a) (hu : ∀ᶠ n in atTop, IntegrableOn (u n) (Ioo r₀ r₁)) (hw : IntegrableOn w (Ioo r₀ r₁)) (hw0 : ∀ x ∈ Ioo r₀ r₁, 0 ≤ w x)
    (hu0 : ∀ n, ∀ x ∈ Ioo r₀ r₁, 0 ≤ u n x) (h : ∀ x ∈ Ioo r₀ r₁, ∀ᶠ n in atTop, a * w x ≤ u n x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, a * ∫ x in Ioo r₀ r₁, w x ≤ (∫ x in Ioo r₀ r₁, u n x) + η := by
  have h1 := eventually_integral_le (μ := volume.restrict (Ioo r₀ r₁)) (f := fun _ x => a * w x) (h := u) (F := fun x => a * w x) (Eventually.of_forall fun _ => hw.const_mul a) hu
    (hw.const_mul a) ?_ ?_ ?_ hη
  · simpa only [integral_const_mul] using h1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg ha (hw0 x hx)
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    linarith [hu0 n x hx]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact h x hx

end Phi44Eps.Proofs.SpecificHeat
