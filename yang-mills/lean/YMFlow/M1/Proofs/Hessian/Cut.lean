module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import YMFlow.Lib.Misc.Misc04

/-!
# Hessian, helper: the cut-off estimate

`|E[Ψ] - E[χ Ψ]| ≤ sup|Ψ| E[1 - χ] ≤ sup|Ψ| E[bad]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Hessian

theorem cut_est {Ω' : Type*} [MeasurableSpace Ω'] (E : Measure Ω') [IsProbabilityMeasure E]
    (χ Ψ : Ω' → ℝ) (hχm : Measurable χ) (hΨm : Measurable Ψ) (hχ0 : ∀ p, 0 ≤ χ p)
    (hχ1 : ∀ p, χ p ≤ 1) {M : ℝ} (hΨ : ∀ p, |Ψ p| ≤ M) (bad : Ω' → ℝ≥0∞)
    (hbad : ∀ p, ENNReal.ofReal (1 - χ p) ≤ bad p) (hb : ∫⁻ p, bad p ∂E ≠ ⊤) :
    |∫ p, Ψ p ∂E - ∫ p, χ p * Ψ p ∂E| ≤ M * (∫⁻ p, bad p ∂E).toReal := by
  haveI : Nonempty Ω' := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := E)
    rw [Set.univ_eq_empty_iff.2 h] at h1
    simp at h1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΨ (Classical.arbitrary _))
  have hint1 : Integrable Ψ E := (@Lib.Misc.integrable_of_bdd _ _ E _ _ hΨm _ hΨ)
  have hint2 : Integrable (fun p => χ p * Ψ p) E := by
    refine Lib.Misc.integrable_of_bdd (μ := E) (hχm.mul hΨm) (B := M) fun p => ?_
    rw [abs_mul, abs_of_nonneg (hχ0 p)]
    calc χ p * |Ψ p| ≤ 1 * M := mul_le_mul (hχ1 p) (hΨ p) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hc : MeasurableSet (Set.univ : Set Ω') := MeasurableSet.univ
  rw [← integral_sub hint1 hint2]
  have e1 : ∀ p, Ψ p - χ p * Ψ p = (1 - χ p) * Ψ p := fun p => by ring
  simp_rw [e1]
  have hm1 : Measurable fun p => 1 - χ p := measurable_const.sub hχm
  have hnn : ∀ p, 0 ≤ 1 - χ p := fun p => by linarith [hχ1 p]
  have hi3 : Integrable (fun p => 1 - χ p) E :=
    Lib.Misc.integrable_of_bdd (μ := E) hm1 (B := 1) fun p => by
      rw [abs_of_nonneg (hnn p)]; linarith [hχ0 p]
  have hi4 : Integrable (fun p => (1 - χ p) * Ψ p) E := by
    refine Lib.Misc.integrable_of_bdd (μ := E) (hm1.mul hΨm) (B := M) fun p => ?_
    rw [abs_mul, abs_of_nonneg (hnn p)]
    calc (1 - χ p) * |Ψ p| ≤ 1 * M :=
          mul_le_mul (by linarith [hχ0 p]) (hΨ p) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  calc |∫ p, (1 - χ p) * Ψ p ∂E| ≤ ∫ p, |(1 - χ p) * Ψ p| ∂E := abs_integral_le_integral_abs
    _ ≤ ∫ p, M * (1 - χ p) ∂E := by
        refine integral_mono hi4.abs (hi3.const_mul M) fun p => ?_
        show |(1 - χ p) * Ψ p| ≤ M * (1 - χ p)
        rw [abs_mul, abs_of_nonneg (hnn p), mul_comm]
        exact mul_le_mul_of_nonneg_right (hΨ p) (hnn p)
    _ = M * ∫ p, (1 - χ p) ∂E := integral_const_mul _ _
    _ ≤ M * (∫⁻ p, bad p ∂E).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm1.aestronglyMeasurable]
        exact ENNReal.toReal_mono hb (lintegral_mono hbad)

end YMFlow.M1.Hessian
