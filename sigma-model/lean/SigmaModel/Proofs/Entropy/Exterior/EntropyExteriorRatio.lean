module

public import SigmaModel.Statements.Entropy.Exterior
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Proof of EntropyExteriorRatio, P2:L5314–5324.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem EntropyExteriorRatio.proof : EntropyExteriorRatio.Stmt := by
  intro W X _ _ base _ E κ _ hE hint hκ w a ha ν _ hosc
  -- pointwise comparison of two exteriors
  have key : ∀ w1 w2 : W,
      (∀ x y, |(E (w1, x) - E (w2, x)) - (E (w1, y) - E (w2, y))| ≤ a) →
      κ w1 ≤ ENNReal.ofReal (Real.exp a) • κ w2 := by
    intro w1 w2 h
    have hpos : ∀ w, 0 < ∫ y, Real.exp (-E (w, y)) ∂base := fun w =>
      integral_exp_pos (hint w)
    rw [hκ w1, hκ w2, ← withDensity_smul _ (by fun_prop)]
    refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos a).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (hpos w1) (hpos w2), ← integral_const_mul,
      ← integral_const_mul]
    refine integral_mono ((hint w2).const_mul _) ((hint w1).const_mul _) fun y => ?_
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (h x y)).1; linarith
  constructor
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, Measure.bind_apply hs κ.aemeasurable, smul_eq_mul,
      ← lintegral_const_mul _ (κ.measurable_coe hs)]
    calc κ w s = ∫⁻ _, κ w s ∂ν := by simp
      _ ≤ _ := lintegral_mono fun w' => key w w' (hosc w') s
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, Measure.bind_apply hs κ.aemeasurable]
    calc _ ≤ ∫⁻ _, (ENNReal.ofReal (Real.exp a) • κ w) s ∂ν := lintegral_mono fun w' =>
          key w' w (fun x y => by
            have := hosc w' x y
            rw [← abs_neg]; convert this using 2; ring) s
      _ = _ := by simp

end SigmaModel
