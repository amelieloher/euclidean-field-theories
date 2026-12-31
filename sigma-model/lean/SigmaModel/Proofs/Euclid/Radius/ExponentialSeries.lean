module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Exponential moment from factorial bounds
P2:L2550, the factorial recursion gives a geometric majorant for the exponential series.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem exponential_moment_of_factorial {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ z, 0 ≤ X z)
    (hInt : ∀ k : ℕ, Integrable (fun z => X z ^ k) μ)
    (hMom : ∀ k : ℕ, (∫ z, X z ^ k ∂μ) ≤ (k.factorial : ℝ) * (1 / 2 : ℝ)^k) :
    Integrable (fun z => Real.exp (X z)) μ ∧
    (∫ z, Real.exp (X z) ∂μ) ≤ 2 := by
  let f (k : ℕ) (z : Ω) := X z ^ k / (k.factorial : ℝ)
  have hf0 (k : ℕ) (z : Ω) : 0 ≤ f k z := by dsimp [f]; positivity [hX0 z]
  have hfI (k : ℕ) : Integrable (f k) μ := (hInt k).div_const _
  have hSeries (z : Ω) : ENNReal.ofReal (Real.exp (X z)) =
      ∑' k, ENNReal.ofReal (f k z) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 k z)
      (Real.summable_pow_div_factorial _)
  have hBound : (∫⁻ z, ENNReal.ofReal (Real.exp (X z)) ∂μ) ≤ ENNReal.ofReal 2 := by
    simp only [hSeries]
    rw [lintegral_tsum (fun k => ((hX.pow_const k).div_const _).ennreal_ofReal.aemeasurable)]
    calc
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ)^k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [← ofReal_integral_eq_lintegral_ofReal (hfI k) (ae_of_all _ (hf0 k))]
        apply ENNReal.ofReal_le_ofReal
        dsimp [f]
        rw [integral_div, div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))]
        exact (hMom k).trans_eq (mul_comm _ _)
      _ = ENNReal.ofReal 2 := by
        have h : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (hasSum_geometric_of_norm_lt_one h).summable, tsum_geometric_of_norm_lt_one h]
        norm_num
  have hMeas : AEStronglyMeasurable (fun z => Real.exp (X z)) μ :=
    (Real.continuous_exp.measurable.comp hX).aestronglyMeasurable (μ := μ)
  have hPos : 0 ≤ᵐ[μ] fun z => Real.exp (X z) := ae_of_all _ (fun z => (Real.exp_pos _).le)
  have hExp := (lintegral_ofReal_ne_top_iff_integrable hMeas hPos).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  refine ⟨hExp, (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hExp hPos]

end SigmaModel
