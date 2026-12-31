module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted square integrals on products, P2:L6119–6125
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ProbSchur

/-- A uniform bound on the inner integrals of a nonnegative weight controls the
weighted second moment of a function of the outer coordinate. -/
theorem weighted_square_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {w : A × B → ℝ} {u : A → ℝ} {ε : ℝ}
    (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z) (hu : Measurable u) (hu₂ : MemLp u 2 μ)
    (hrow : ∀ a, Integrable (fun b => w (a, b)) ν ∧ (∫ b, w (a, b) ∂ν) ≤ ε) :
    Integrable (fun z : A × B => u z.1 ^ 2 * w z) (μ.prod ν) ∧
      (∫ z : A × B, u z.1 ^ 2 * w z ∂μ.prod ν) ≤ ε * ∫ a, u a ^ 2 ∂μ := by
  let f : A × B → ℝ := fun z => u z.1 ^ 2 * w z
  have hf : Measurable f := (hu.comp measurable_fst).pow_const 2 |>.mul hw
  have hf₀ (z : A × B) : 0 ≤ f z := mul_nonneg (sq_nonneg _) (hw₀ z)
  have hi (a : A) : (∫ b, f (a, b) ∂ν) ≤ ε * u a ^ 2 := by
    simp only [f, integral_const_mul]
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hrow a).2 (sq_nonneg _)
  have hi₀ (a : A) : 0 ≤ ∫ b, f (a, b) ∂ν := integral_nonneg fun b => hf₀ (a, b)
  have hj := hu₂.integrable_sq.const_mul ε
  have hint : Integrable (fun a => ∫ b, f (a, b) ∂ν) μ :=
    hj.mono' (hf.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (.of_forall fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (hi₀ a)]; exact hi a)
  have hp : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).2
    refine ⟨.of_forall fun a => (hrow a).1.const_mul (u a ^ 2), ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)] using hint
  refine ⟨hp, ?_⟩
  rw [integral_prod f hp, ← integral_const_mul]
  exact integral_mono hint hj hi

end SigmaModel.ProbSchur
