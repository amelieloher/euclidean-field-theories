module

public import Phi44Eps.Defs.S1112.SignedMeasures
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Series of convolution powers

Paper `paper/phi44eps.tex`, lines 4320–4325 and 4411–4415. For an even finite measure `μ` on `ℝ³` with total mass `m` and Fourier transform `μ̂`, and for coefficients `c_j ≥ 0`, the measure `∑_j c_j μ^{*n_j}` has the total mass
`∑_j c_j m^{n_j}` and the Fourier transform `∑_j c_j μ̂^{n_j}`.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Shifted

variable {μ : Measure Space}

theorem isFiniteMeasure_convPow (μ : Measure Space) [IsFiniteMeasure μ] (j : ℕ) : IsFiniteMeasure (convPow μ j) := by
  induction j with
  | zero => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac 0))
  | succ j ih => exact inferInstanceAs (IsFiniteMeasure ((convPow μ j).conv μ))

theorem convPow_univ (μ : Measure Space) [IsFiniteMeasure μ] (j : ℕ) : convPow μ j Set.univ = μ Set.univ ^ j := by
  induction j with
  | zero => simp [convPow]
  | succ j ih => rw [convPow, ← lintegral_one, Measure.lintegral_conv measurable_const, lintegral_const, lintegral_one, ih, pow_succ, mul_comm]

private theorem integral_sin (h : IsEvenMeasure μ) (q : Space) : ∫ x, Real.sin ⟪q, x⟫ ∂μ = 0 := by
  have h1 : ∫ x, Real.sin ⟪q, x⟫ ∂μ.map (fun x => -x) = ∫ x, Real.sin ⟪q, -x⟫ ∂μ := integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))
  rw [show μ.map (fun x => -x) = μ from h] at h1
  simp only [inner_neg_right, Real.sin_neg, integral_neg] at h1
  linarith

theorem integrable_cos (ν : Measure Space) [IsFiniteMeasure ν] (q : Space) : Integrable (fun x => Real.cos ⟪q, x⟫) ν :=
  .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_cos_le_one _)

theorem abs_measureFourier_le (ν : Measure Space) [IsFiniteMeasure ν] (q : Space) : |measureFourier ν q| ≤ ν.real Set.univ := by
  simpa [measureFourier] using norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => Real.cos ⟪q, x⟫) (.of_forall fun x => Real.abs_cos_le_one _)

private theorem measureFourier_conv (ρ μ : Measure Space) [IsFiniteMeasure ρ] [IsFiniteMeasure μ] (h : IsEvenMeasure μ) (q : Space) :
    measureFourier (ρ.conv μ) q = measureFourier ρ q * measureFourier μ q := by
  have hs : Integrable (fun x => Real.sin ⟪q, x⟫) μ := .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_sin_le_one _)
  rw [measureFourier, integral_conv (integrable_cos _ q), measureFourier, measureFourier, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inner_add_right, Real.cos_add]
  rw [integral_sub ((integrable_cos μ q).const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul, integral_sin h, mul_zero, sub_zero]

theorem measureFourier_convPow (μ : Measure Space) [IsFiniteMeasure μ] (h : IsEvenMeasure μ) (q : Space) (j : ℕ) : measureFourier (convPow μ j) q = measureFourier μ q ^ j := by
  induction j with
  | zero => simp [convPow, measureFourier]
  | succ j ih =>
    have := isFiniteMeasure_convPow μ j
    rw [convPow, measureFourier_conv _ _ h, ih, pow_succ]

/-- The total mass of a series of convolution powers. -/
theorem series_univ (μ : Measure Space) [IsFiniteMeasure μ] {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (n : ℕ → ℕ) {S : ℝ} (hS : HasSum (fun j => c j * μ.real Set.univ ^ n j) S) :
    (Measure.sum fun j => ENNReal.ofReal (c j) • convPow μ (n j)) Set.univ = ENNReal.ofReal S := by
  rw [Measure.sum_apply _ MeasurableSet.univ, ← hS.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hc j) (by positivity)) hS.summable]
  refine tsum_congr fun j => ?_
  rw [Measure.smul_apply, convPow_univ, smul_eq_mul, ENNReal.ofReal_mul (hc j), ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]

/-- The Fourier transform of a series of convolution powers. -/
theorem hasSum_series_fourier (μ : Measure Space) [IsFiniteMeasure μ] (h : IsEvenMeasure μ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (n : ℕ → ℕ)
    (hf : IsFiniteMeasure (Measure.sum fun j => ENNReal.ofReal (c j) • convPow μ (n j))) (q : Space) :
    HasSum (fun j => c j * measureFourier μ q ^ n j) (measureFourier (Measure.sum fun j => ENNReal.ofReal (c j) • convPow μ (n j)) q) := by
  refine (hasSum_integral_measure (integrable_cos _ q)).congr_fun fun j => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hc j), smul_eq_mul, ← measureFourier_convPow μ h q (n j), measureFourier]

end Phi44Eps.Proofs.Shifted
