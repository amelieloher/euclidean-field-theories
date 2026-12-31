module

public import SigmaModel.Statements.Prob.Entropy
public import SigmaModel.Proofs.Entropy.KL.Variational

/-!
# Entropy bound on rare events (P2:L6028–6031)
Apply the Gibbs variational bound to the scaled indicator.

-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

private theorem rareEvent.{u} : ProbEntropyRareEvent.Stmt.{u} := by
  intro Y _ μ ν _ _ B s hB hs hν
  by_cases hk : klDiv μ ν = ∞
  · simp [hk]
  let f : Y → ℝ := B.indicator fun _ => s
  have hfm : Measurable f := measurable_const.indicator hB
  have h1 := EntropyVariational.proof Y μ ν hk f s hfm (fun x => by
    by_cases hx : x ∈ B <;> simp [f, hx, abs_of_nonneg hs, hs])
  have h2 : (∫ x, f x ∂μ) = s * μ.real B := by
    simp [f, integral_indicator hB, mul_comm]
  have h3 : (∫ x, Real.exp (f x) ∂ν) ≤ 2 := by
    have e : ∀ x, Real.exp (f x) =
        1 + B.indicator (fun _ => Real.exp s - 1) x := fun x => by
      by_cases hx : x ∈ B <;> simp [f, hx]
    simp_rw [e]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
      integral_indicator hB]
    have h4 : ν.real B ≤ Real.exp (-s) := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hν
    have h5 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h6 : 0 ≤ ν.real B := measureReal_nonneg
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, MeasurableSet.univ,
      measureReal_restrict_apply, Set.univ_inter]
    nlinarith [Real.exp_pos s, mul_le_mul_of_nonneg_left h4 (Real.exp_pos s).le]
  have h7 : Real.log (∫ x, Real.exp (f x) ∂ν) ≤ Real.log 2 := by
    refine Real.log_le_log ?_ h3
    exact integral_exp_pos (Integrable.of_bound (hfm.exp.aestronglyMeasurable) (Real.exp s)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        by_cases hx : x ∈ B <;> simp [f, hx, hs]))
  rw [h2] at h1
  have h8 : s * μ.real B ≤ (klDiv μ ν).toReal + Real.log 2 := h1.trans (by linarith)
  calc ENNReal.ofReal s * μ B = ENNReal.ofReal (s * μ.real B) := by
        rw [ENNReal.ofReal_mul hs, ofReal_measureReal]
    _ ≤ ENNReal.ofReal ((klDiv μ ν).toReal + Real.log 2) := ENNReal.ofReal_le_ofReal h8
    _ = _ := by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num)),
          ENNReal.ofReal_toReal hk]

theorem ProbEntropyRareEvent.proof : ProbEntropyRareEvent.Stmt := rareEvent

end SigmaModel
