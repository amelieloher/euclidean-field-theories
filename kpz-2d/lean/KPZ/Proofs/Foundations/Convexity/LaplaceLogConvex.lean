module

public import KPZ.Statements.Foundations.GeneralAnalysis
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Laplace transforms are log-convex

If `g(·, y)` is convex for every `y`, then `x ↦ ∫ e^{g(x,y)} dμ(y)` is log-convex, with values
in `[0, ∞]`. The proof is Mathlib's weighted Hölder inequality
`ENNReal.lintegral_mul_norm_pow_le` with exponents `1 - t` and `t`, applied to the pointwise bound
`e^{g(x_t, y)} ≤ (e^{g(x₀, y)})^{1-t} (e^{g(x₁, y)})^t`, which is convexity of `g(·, y)`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations

private theorem exp_convex_pointwise {a b c t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : c ≤ (1 - t) * a + t * b) :
    ENNReal.ofReal (Real.exp c) ≤
      ENNReal.ofReal (Real.exp a) ^ (1 - t) * ENNReal.ofReal (Real.exp b) ^ t := by
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (sub_nonneg.2 ht1),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith

public theorem laplaceLogConvex : LaplaceLogConvex.Stmt := by
  intro E Y _ _ _ μ g hg hconv x₀ x₁ t ht0 ht1
  have hm : ∀ x, Measurable fun y => ENNReal.ofReal (Real.exp (g x y)) := fun x =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hg x))
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (g x₀ y)) ^ (1 - t) *
        ENNReal.ofReal (Real.exp (g x₁ y)) ^ t ∂μ := by
        refine lintegral_mono fun y => exp_convex_pointwise ht0 ht1 ?_
        have := (hconv y).2 (Set.mem_univ x₀) (Set.mem_univ x₁) (sub_nonneg.2 ht1) ht0
          (by ring)
        simpa using this
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le (hm x₀).aemeasurable (hm x₁).aemeasurable
        (sub_nonneg.2 ht1) ht0 (by ring)

end KPZ.Foundations
