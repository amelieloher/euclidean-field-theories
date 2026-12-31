module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepC.Average

/-! # Envelope comparisons for the remainder and admissibility estimates -/

open Finset MeasureTheory Real
open scoped ContDiff

namespace Phi44.Proofs

variable {N k : ℕ} [NeZero N]
variable {s r : ℝ} (xs : Fin k → TorusSite N)

public theorem stepCCont_env_nonneg : 0 ≤ env r 1 xs :=
  sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul, exp_nonneg]

public theorem stepCCont_env_mono (h : r ≤ s) : env s 1 xs ≤ env r 1 xs := by
  apply sum_le_sum
  intro x _
  simp only [Pi.one_apply, one_mul]
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sum_nonneg fun _ _ => sqrt_nonneg _)

public theorem stepCCont_envGrowth_mono (h : r ≤ s) (z : TorusField N) :
    envGrowth s 1 xs z ≤ envGrowth r 1 xs z := by
  apply sum_le_sum
  intro x _
  simp only [Pi.one_apply, one_mul]
  apply mul_le_mul
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h)
      (sum_nonneg fun _ _ => sqrt_nonneg _))
  · exact sum_le_sum fun y _ => exp_le_exp.mpr <|
      add_le_add_left (mul_le_mul_of_nonneg_right (neg_le_neg h) (sqrt_nonneg _)) _
  · exact sum_nonneg fun _ _ => exp_nonneg _
  · exact exp_nonneg _

/-- At the zero field the extra growth sum is a uniformly bounded
exponential row sum. -/
public theorem stepCCont_growth_zero (hr : 0 < r) :
    envGrowth r 1 xs (0 : TorusField N) ≤ convexExpMass r * env r 1 xs := by
  unfold envGrowth env
  simp only [Pi.one_apply, one_mul, Pi.zero_apply, abs_zero, add_zero]
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr x) (exp_nonneg _)

/-- A differentiable tensor entry with a growing envelope has an actual
integrable Gaussian average and the corresponding static envelope bound. -/
public theorem stepCCont_avg_bound {b m : ℕ} [NeZero b] {ν t B D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D)
    (hC : (refCov b m N ν t).PosDef) (hB : ∀ x, refCov b m N ν t x x ≤ B)
    {F : TorusField N → ℝ} (hF : ContDiff ℝ k F) (h : DerivBound r k F D) :
    Integrable (fun z => derivEntry k F z xs) (refLaw b m N ν t) ∧
      |∫ z, derivEntry k F z xs ∂refLaw b m N ν t| ≤
        (2 * exp (B / 2) * convexExpMass r) * D * env r 1 xs := by
  have hc : Continuous (fun z => derivEntry k F z xs) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ
      (fun i => Pi.single (xs i) 1)).continuous.comp
      (hF.continuous_iteratedFDeriv le_rfl)
  obtain ⟨hi, hb⟩ := stepC_average_envelope hr hC hB xs
  have hpt z : ‖derivEntry k F z xs‖ ≤ D * envGrowth r 1 xs z := by
    rw [Real.norm_eq_abs]
    exact h z xs
  have hij := (hi.const_mul D).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  refine ⟨hij, ?_⟩
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖derivEntry k F z xs‖ ∂refLaw b m N ν t := norm_integral_le_integral_norm _
    _ ≤ ∫ z, D * envGrowth r 1 xs z ∂refLaw b m N ν t :=
      integral_mono hij.norm (hi.const_mul D) hpt
    _ ≤ _ := by
      rw [integral_const_mul, mul_comm (2 * exp (B / 2) * convexExpMass r) D, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hD

end Phi44.Proofs
