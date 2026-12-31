module

public import SigmaModel.Statements.Entropy.Relative
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Conditional relative entropy

EntropyConditionalKL, P2:L5348–5351. The integral identity adapts
the formalization of the four-dimensional model, archive/v1/Phi44/Transport/Entropy.lean.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace SigmaModel
namespace EntropyConditionalKL

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (κ η : Kernel W X) [IsFiniteKernel κ] [IsFiniteKernel η]

omit [IsFiniteKernel κ] [IsFiniteKernel η] in
private theorem measurable_integrand :
    Measurable (fun p : W × X => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal)) :=
  (continuous_klFun.measurable.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal

private theorem fibre_formula (w : W) (h : κ w ≪ η w) :
    klDiv (κ w) (η w) =
      ∫⁻ x, ENNReal.ofReal (klFun (κ.rnDeriv η w x).toReal) ∂η w := by
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  refine lintegral_congr_ae ?_
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := w)]
    with x hx using by rw [hx]

/-- Fibre relative entropy is measurable, including at singular fibres. -/
theorem measurable_fibre_klDiv : Measurable (fun w => klDiv (κ w) (η w)) := by
  classical
  have hs := Kernel.measurableSet_absolutelyContinuous κ η
  have hm := Measurable.lintegral_kernel_prod_right (κ := η)
    (f := fun w x => ENNReal.ofReal (klFun (κ.rnDeriv η w x).toReal))
    (measurable_integrand κ η)
  have heq : (fun w => klDiv (κ w) (η w)) =
      {w | κ w ≪ η w}.piecewise
        (fun w => ∫⁻ x, ENNReal.ofReal (klFun (κ.rnDeriv η w x).toReal) ∂η w)
        (fun _ => ∞) := by
    funext w
    by_cases hw : κ w ≪ η w
    · simp [Set.piecewise, hw, fibre_formula κ η w hw]
    · simp [Set.piecewise, hw]
  rw [heq]
  exact hm.piecewise hs measurable_const

end EntropyConditionalKL

open EntropyConditionalKL in
theorem EntropyConditionalKL.proof : EntropyConditionalKL.Stmt := by
  intro W X _ _ _ μ _ κ η _ _
  refine ⟨measurable_fibre_klDiv κ η, ?_⟩
  by_cases h : ∀ᵐ w ∂μ, κ w ≪ η w
  · rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.mpr h)]
    calc
      _ = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp using by rw [hp]
      _ = ∫⁻ w, klDiv (κ w) (η w) ∂μ := by
        rw [Measure.lintegral_compProd (measurable_integrand κ η)]
        refine lintegral_congr_ae ?_
        filter_upwards [h] with w hw using (fibre_formula κ η w hw).symm
  · rw [klDiv_of_not_ac (fun ha => h (Measure.absolutelyContinuous_compProd_right_iff.mp ha))]
    have hs : MeasurableSet {w | ¬ κ w ≪ η w} :=
      (Kernel.measurableSet_absolutelyContinuous κ η).compl
    have hn : μ {w | ¬ κ w ≪ η w} ≠ 0 := fun hz => h (ae_iff.mpr hz)
    refine le_antisymm ?_ le_top
    calc
      (∞ : ℝ≥0∞) = ∫⁻ w, {w | ¬ κ w ≪ η w}.indicator (fun _ => ∞) w ∂μ := by
        rw [lintegral_indicator_const hs]
        simp [hn]
      _ ≤ ∫⁻ w, klDiv (κ w) (η w) ∂μ := by
        refine lintegral_mono fun w => ?_
        by_cases hw : κ w ≪ η w <;> simp [hw]


end SigmaModel
