module

public import SigmaModel.Proofs.FormCalc.NormDual.BoundedDual

/-! Extended Hölder bounds for the weighted exterior square integral (L4923–L4926). -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.FormCalc.NormDualTools

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The square of the extended norm at exponent twice the given exponent. -/
theorem eLpNorm_square {a : X → ℝ} (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (m : ℝ) :
    eLpNorm (fun x => a x ^ 2) (ENNReal.ofReal m) μ =
      eLpNorm a (ENNReal.ofReal (2 * m)) μ ^ (2 : ℕ) := by
  have he := eLpNorm_norm_rpow (p := ENNReal.ofReal m) (μ := μ) a
    ha.aestronglyMeasurable (q := 2) (by norm_num)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (ha₀ _), Real.rpow_two,
    mul_comm (ENNReal.ofReal m), ENNReal.rpow_two,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using he

/-- Extended Hölder for nonnegative real functions, also when a moment is infinite. -/
theorem lintegral_mul_le_norm {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le]
  simp_rw [Real.enorm_eq_ofReal (hf₀ _), Real.enorm_eq_ofReal (hg₀ _),
    ENNReal.ofReal_mul (hf₀ _)]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable

/-- Weighted square estimate for an exterior weight of conjugate norm at most one. -/
theorem weighted_square_le {a v : X → ℝ}
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (hv : Measurable v) (hv₀ : ∀ x, 0 ≤ v x)
    {m : ℝ} (hm : 1 < m) (hvnorm : eLpNorm v (ENNReal.ofReal (m / (m - 1))) μ ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (v x * a x ^ 2) ∂μ) ≤
      eLpNorm a (ENNReal.ofReal (2 * m)) μ ^ (2 : ℕ) := by
  have hm₀ : 0 < m := by linarith
  have hpq : m.HolderConjugate (m / (m - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hm, ?_⟩
    rw [inv_div, ← one_div m, ← add_div, show 1 + (m - 1) = m by ring,
      div_self hm₀.ne']
  refine (lintegral_mul_le_norm hv (ha.pow_const 2) hv₀ (fun x => sq_nonneg _)
    hpq.symm).trans ?_
  rw [eLpNorm_square ha ha₀ m]
  exact mul_le_of_le_one_left' hvnorm

end SigmaModel.FormCalc.NormDualTools
