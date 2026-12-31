module

public import SigmaModel.Statements.Drift.Microscopic
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
import Mathlib.Tactic.Ring

/-! # Gaussian moments for DriftMicroscopicDensity, L2513–L2525 -/

public section

open MeasureTheory MvPolynomial

namespace SigmaModel.DriftMicroDensity

noncomputable section

variable {s d : ℕ} [NeZero s]

private def radPoly (x : Site s s) : MvPolynomial (Site s s × Fin d) ℝ :=
  ∑ a, X (x, a) ^ 2

private def firstPoly : MvPolynomial (Site s s × Fin d) ℝ :=
  let R := radPoly (d := d)
  let v := (s : ℝ) ^ 2
  C ((1 - d / v) / 2) * (∑ x, R x) -
    C (1 / 8) * (∑ x, ∑ i : Fin 2, (R x - R (x + step s s i)) ^ 2)

private def secondPoly : MvPolynomial (Site s s × Fin d) ℝ :=
  let R := radPoly (d := d)
  let v := (s : ℝ) ^ 2
  C (1 / 4 - d / (8 * v)) * (∑ x, R x ^ 2) - C (d / (8 * v ^ 2)) * (∑ x, R x) ^ 2 -
    C (1 / 16) * (∑ x, ∑ i : Fin 2,
      (R x - R (x + step s s i)) ^ 2 * (R x + R (x + step s s i)))

private theorem first_eval (z : Site s s × Fin d → ℝ) :
    firstPoly.eval z = driftMicroL₁ z := by
  simp only [firstPoly, radPoly, driftRadiusSq, driftMicroL₁, eval_sub, eval_mul,
    eval_C, eval_sum, eval_pow, eval_X]
  ring

private theorem second_eval (z : Site s s × Fin d → ℝ) :
    secondPoly.eval z = driftMicroL₂ z := by
  simp only [secondPoly, radPoly, driftRadiusSq, driftMicroL₂, eval_sub, eval_mul,
    eval_C, eval_sum, eval_pow, eval_X, eval_add]
  ring

theorem first_integrable :
    Integrable (driftMicroL₁ (d := d) (s := s)) (driftMicroscopicGaussian d s) := by
  rw [driftMicroscopicGaussian]
  simpa only [first_eval] using
    Bg.WickStep.integrableEval (driftMicroscopicCov d s) firstPoly

theorem second_integrable :
    Integrable (driftMicroL₂ (d := d) (s := s)) (driftMicroscopicGaussian d s) := by
  rw [driftMicroscopicGaussian]
  simpa only [second_eval] using
    Bg.WickStep.integrableEval (driftMicroscopicCov d s) secondPoly

theorem first_squared_integrable :
    Integrable (fun z => (driftMicroL₁ z) ^ 2) (driftMicroscopicGaussian d s) := by
  rw [driftMicroscopicGaussian]
  exact (Bg.WickStep.integrableEval (driftMicroscopicCov d s) (firstPoly ^ 2)).congr
    (ae_of_all _ fun z => by simp only [eval_pow, first_eval])

theorem first_centered_integrable :
    Integrable (fun z => (driftMicroL₁ z - driftMicroA d s) ^ 2)
      (driftMicroscopicGaussian d s) := by
  rw [driftMicroscopicGaussian]
  exact (Bg.WickStep.integrableEval (driftMicroscopicCov d s)
    ((firstPoly - C (driftMicroA d s)) ^ 2)).congr
    (ae_of_all _ fun z => by simp only [eval_pow, eval_sub, eval_C, first_eval])

theorem microscopic_variance :
    driftMicroB d s = (∫ z, (driftMicroL₂ z + (driftMicroL₁ z) ^ 2 / 2)
      ∂driftMicroscopicGaussian d s) - (driftMicroA d s) ^ 2 / 2 := by
  let μ := driftMicroscopicGaussian d s
  let a := driftMicroA d s
  have : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [driftMicroscopicGaussian]
    infer_instance
  have he (z : Site s s × Fin d → ℝ) :
      (driftMicroL₁ z - a) ^ 2 = ((driftMicroL₁ z) ^ 2 - (2 * a) * driftMicroL₁ z) + a ^ 2 := by
    ring
  have hi : Integrable (fun z => (driftMicroL₁ z) ^ 2) μ := first_squared_integrable
  have hj : Integrable (fun z => 2 * a * driftMicroL₁ z) μ := first_integrable.const_mul _
  change (∫ z, driftMicroL₂ z ∂μ) + (∫ z, (driftMicroL₁ z - a) ^ 2 ∂μ) / 2 =
    (∫ z, (driftMicroL₂ z + (driftMicroL₁ z) ^ 2 / 2) ∂μ) - a ^ 2 / 2
  simp_rw [he]
  rw [integral_add (f := fun z => driftMicroL₁ z ^ 2 - 2 * a * driftMicroL₁ z)
    (hi.sub hj) (integrable_const (a ^ 2)), integral_sub hi hj,
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_add (g := fun z => driftMicroL₁ z ^ 2 / 2)
      (show Integrable driftMicroL₂ μ from second_integrable) (hi.div_const 2), integral_div]
  change _ + (_ - 2 * a * a + a ^ 2) / 2 = _ + _ / 2 - a ^ 2 / 2
  ring

end

end SigmaModel.DriftMicroDensity
