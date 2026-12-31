module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Uniform integrability on small submeasures, P2:L5424. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace SigmaModel.EntropyMoments

/-- A uniform square-integral bound makes the integral of a nonnegative test
uniformly small on submeasures of sufficiently small mass. -/
theorem small_submeasure_integral {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (C : ℝ)
    {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (μ ρ : Measure X) [IsFiniteMeasure μ],
      ρ ≤ μ → ρ univ ≤ δ → Integrable (fun x => f x ^ 2) μ →
      (∫ x, f x ^ 2 ∂μ) ≤ C → (∫⁻ x, ENNReal.ofReal (f x) ∂ρ) ≤ ENNReal.ofReal e := by
  let R := 2 * (|C| + 1) / e
  have hR : 0 < R := by dsimp [R]; positivity
  let δ := e / (2 * R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : C / R ≤ e / 2 := by
    rw [div_le_iff₀ hR]
    have hRe : R * e = 2 * (|C| + 1) := div_mul_cancel₀ _ he.ne'
    nlinarith [le_abs_self C]
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, ?_⟩
  intro μ ρ _ hρ hm hi hb
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le μ hρ
  have hpoint (x : X) : f x ≤ R + f x ^ 2 / R := by
    have hh' : f x - R ≤ f x ^ 2 / R := by
      rw [le_div_iff₀ hR]
      nlinarith [sq_nonneg (f x - R)]
    linarith
  have hfi : Integrable f ρ := by
    refine ((integrable_const R).add ((hi.mono_measure hρ).div_const R)).mono'
      hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact hpoint x
  have hmass : ρ.real univ ≤ δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hsq := (integral_mono_measure hρ (Eventually.of_forall fun x => sq_nonneg (f x))
    hi).trans hb
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hn)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ x, R + f x ^ 2 / R ∂ρ := by
      apply integral_mono hfi ((integrable_const R).add ((hi.mono_measure hρ).div_const R))
      exact hpoint
    _ = ρ.real univ * R + (∫ x, f x ^ 2 ∂ρ) / R := by
      rw [integral_add (integrable_const R) ((hi.mono_measure hρ).div_const R),
        integral_const, smul_eq_mul, integral_div]
    _ ≤ δ * R + C / R := add_le_add (mul_le_mul_of_nonneg_right hmass hR.le)
      (div_le_div_of_nonneg_right hsq hR.le)
    _ ≤ e := by
      have hh : δ * R = e / 2 := by dsimp [δ]; field_simp
      linarith

end SigmaModel.EntropyMoments
